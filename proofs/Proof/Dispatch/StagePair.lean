import Proof.Dispatch.StageStarts

/-! # The end of a queue pair, for the stages that wait for it

The feedback that acknowledges the last byte of a pair ends the stage of its flow. The stages
of the same host that wait for this flow count it, and those that have all their inputs start.
`PairEnds` is this step on the tables of the host. `pair_ended` proves that the shipped
`complete_pair` takes it, and `stages_started` what `activate_causes` does then. The step is the same for each transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What the end of a pair does to the tables.** `ack` is the last feedback, `number` its
    acknowledgment, `origin` the time at which the acknowledged packet was sent, and `bytes` its size.
    A flow without a stage changes nothing. -/
def PairEnds (net : image.SimulationImage) (ack : image.PacketDescriptor) (number origin bytes : U64) (b c : Board) : Prop :=
  ∃ position, stage_index.HostStageIndex.first_generator b.index ack.flow = ok (position, b.index) ∧
    match position.bind fun p => b.stages.val[p.val]?.join with
    | none => c = b
    | some _ => ∃ delay stages index causes, scalar.unloaded_round_trip_ns net ack.flow bytes ack.size_bytes = ok (.Ok delay) ∧
        scalar.complete_local_successors (lentSenders b.senders) (lentStages b.stages) b.index ack.flow
          ⟨number, origin, delay⟩ b.causes = ok (lentSenders b.senders, stages, index, causes) ∧
        c = { b with stages := keptStages stages, index := index, causes := causes }

theorem PairEnds.once {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c c' : Board}
    (one : PairEnds net ack number origin bytes b c) (two : PairEnds net ack number origin bytes b c') : c' = c := by
  obtain ⟨p, first, one⟩ := one
  obtain ⟨p', first', two⟩ := two
  obtain rfl := (Prod.mk.inj (same (first.symm.trans first'))).1
  split at one <;> rename_i eq <;> rw [eq] at two <;> dsimp only at two
  · rw [one, two]
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    obtain ⟨delay', stages', index', causes', way', counts', rfl⟩ := two
    have eq := same (way.symm.trans way')
    cases eq
    have eq := same (counts.symm.trans counts')
    cases eq
    rfl

/-- The step does not read the sending side of the host. -/
theorem PairEnds.port {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c : Board}
    (one : PairEnds net ack number origin bytes b c) (p : TcpBurst.Port) :
    PairEnds net ack number origin bytes { b with port := p } { c with port := p } := by
  obtain ⟨position, first, one⟩ := one
  refine ⟨position, first, ?_⟩
  split at one <;> rename_i eq <;> dsimp only <;> rw [eq]
  · rw [one]
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    exact ⟨delay, stages, index, causes, way, counts, rfl⟩

/-- The step writes no sender and makes no packet. -/
theorem PairEnds.senders {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c : Board}
    (one : PairEnds net ack number origin bytes b c) : c.senders = b.senders ∧ c.next = b.next := by
  obtain ⟨position, first, one⟩ := one
  split at one
  · rw [one]; exact ⟨rfl, rfl⟩
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    exact ⟨rfl, rfl⟩

/-- A finished predecessor keeps what the run says of the host. -/
theorem counted_keeps {sel : Option roce_selective.HostSelectiveRoceState} {b : Board}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex} {causes : scalar.PendingCauses}
    {flow : event.FlowId} {signal : scalar.CompletionSignal} {gens}
    (run : scalar.complete_local_successors (lentSenders b.senders) (lentStages b.stages) b.index flow signal b.causes =
      ok (gens, stages, index, causes)) :
    gens = lentSenders b.senders ∧ (Keyed b.causes → Keyed causes) ∧
      Keeps' sel b { b with stages := keptStages stages, index := index, causes := causes } := by
  obtain ⟨rfl, C, table, keys⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) run
  exact ⟨rfl, keys, fun _ g at' idle => ⟨g, at', rfl, idle⟩, id, rfl, C.same, fun old j g r t there stage off tcp => by
    obtain ⟨r0, was, live⟩ := C.live j r stage
    exact old j g r0 t there was (live.trans off) tcp, table, fun _ old => (completed_indexed run old).1, completed_heard run⟩

/-- **The shipped `complete_pair`** takes the step `PairEnds`. -/
theorem pair_ended {x y : Rust} {node : image.NodeDescriptor} {ack : image.PacketDescriptor} {number origin bytes : U64}
    {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.complete_pair x node ack number origin bytes causes = ok (.Ok (), y, causes')) :
    ∃ s i b, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      PairEnds x.image ack number origin bytes (boardOf x s i causes) b ∧ causes' = b.causes ∧
      (Keyed causes → Keyed causes') ∧ Keeps' s.roce_selective (boardOf x s i causes) b ∧
      b.senders = s.generators ∧ b.next = s.next_payload_seq ∧
      Rewritten x y node.state_slot.val { s with stages := b.stages } { i with index := b.index } ∧ ∃ hs, y = { x with hosts := hs } := by
  unfold scalar.host.TransitionState.complete_pair at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  clear run
  cases r with
  | Err e => simp at run1
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, first, run2⟩ := bound run1
  clear run1
  obtain rfl : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note; cases same first; rfl
  -- The host is written back unchanged if the flow has no stage.
  have plain : ∃ hs, back (.Ok (v, i.index)) = { x with hosts := hs } ∧
      Rewritten x (back (.Ok (v, i.index))) node.state_slot.val s i := by
    obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i.index
    have eq' : back (.Ok (v, i.index)) = { x with hosts := hs } := eq
    refine ⟨hs, eq', ?_⟩
    rw [eq']
    rw [gens, vstages, payload, seq] at own
    exact ⟨own, slots, form, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases o with
  | none =>
    cases same run2
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf x s i causes, host, slot, ⟨none, first, rfl⟩, rfl, id, .refl _, rfl, rfl, R, ⟨hs, eq⟩⟩
  | some position =>
  obtain ⟨o1, look, run3⟩ := bound run2
  clear run2
  have here : s.stages.val[position.val]?.join = o1 := by rw [vstages] at look; exact stage_looked look
  cases o1 with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true] at run3
    cases same run3
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf x s i causes, host, slot, ⟨some position, first, by
      simp only [Option.bind_some, boardOf, here]⟩, rfl, id, .refl _, rfl, rfl, R, ⟨hs, eq⟩⟩
  | some stage =>
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at run3
  obtain ⟨r1, way, run4⟩ := bound run3
  clear run3
  cases r1 with
  | Err e => simp at run4
  | Ok delay =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run4
  obtain ⟨⟨pt, stages, index2, causes1⟩, counts, run5⟩ := bound run4
  clear run4
  simp only [uncurry] at run5
  cases same run5
  rw [gens, vstages] at counts
  obtain ⟨rfl, keys, K⟩ := counted_keeps (sel := s.roce_selective) (b := boardOf x s i causes) counts
  obtain ⟨hs, eq, own, slots, form⟩ := put (lentSenders s.generators) stages v.next_payload_seq v.next_origin_seq index2
  have eq' : back (.Ok ({ v with generators := lentSenders (boardOf x s i causes).senders, stages := stages }, index2)) =
      { x with hosts := hs } := eq
  rw [payload, seq] at own
  refine ⟨s, i, { boardOf x s i causes with stages := keptStages stages, index := index2, causes := causes' }, host, slot,
    ⟨some position, first, ?_⟩, rfl, keys, K, rfl, rfl, ?_, ⟨hs, eq'⟩⟩
  · simp only [Option.bind_some, boardOf, here]
    exact ⟨delay, stages, index2, causes', way, counts, rfl⟩
  · rw [eq']
    exact ⟨own, slots, form, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DispatchProof.HostArm
