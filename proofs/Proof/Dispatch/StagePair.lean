import Proof.Dispatch.StageAnswer
import Proof.Dispatch.StageTurn

/-! # The end of a queue pair, for the stages that wait for it

The feedback that acknowledges the last byte of a pair ends the stage of its flow. The stages
of the same host that wait for this flow count it, and those that have all their inputs start.
`PairFollows` is this step on the tables of the host. `paired` proves that the shipped
`complete_pair` and `activate_causes` take it. The step is the same for each transport. -/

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

/-- **The step after the reaction of a pair**: if the pair has `ended`, the stages that wait for
    it count it, and those that are ready start. -/
def PairFollows (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (ended : Option (U64 × U64 × U64)) (ack : image.PacketDescriptor)
    (b : Board) (ms : List Begun) (c : Board) : Prop :=
  match ended with
  | none => ms = [] ∧ c = b
  | some (number, origin, bytes) => ∃ b1, PairEnds net ack number origin bytes b b1 ∧ Ensues net node now sel b1 ms c

theorem PairFollows.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {ended : Option (U64 × U64 × U64)}
    {ack : image.PacketDescriptor} {b c c' : Board} {ms ms' : List Begun}
    (one : PairFollows net node now sel ended ack b ms c)
    (two : PairFollows net node now sel ended ack b ms' c') : c' = c ∧ ms' = ms := by
  cases ended with
  | none => obtain ⟨rfl, rfl⟩ := one; obtain ⟨rfl, rfl⟩ := two; exact ⟨rfl, rfl⟩
  | some t =>
    obtain ⟨b1, ends, follows⟩ := one
    obtain ⟨b2, ends', follows'⟩ := two
    obtain rfl := ends.once ends'
    exact follows.once follows'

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
    exact old j g r0 t there was (live.trans off) tcp, table, fun _ old => (completed_indexed run old).1, rfl, completed_heard run⟩

/-- **The shipped `complete_pair`** takes the step `PairEnds`. -/
theorem pair_ended {x y : Rust} {node : image.NodeDescriptor} {ack : image.PacketDescriptor} {number origin bytes : U64}
    {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.complete_pair x node ack number origin bytes causes = ok (.Ok (), y, causes')) :
    ∃ s i b, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      PairEnds x.image ack number origin bytes (boardOf s i causes) b ∧ causes' = b.causes ∧
      (Keyed causes → Keyed causes') ∧ Keeps' s.roce_selective (boardOf s i causes) b ∧
      b.senders = s.generators ∧ b.next = s.next_payload_seq ∧
      Rewritten x y node.state_slot.val (b.host s s.next_origin_seq) { i with index := b.index } ∧ y.packets = x.packets := by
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
      Rewritten x (back (.Ok (v, i.index))) node.state_slot.val ((boardOf s i causes).host s s.next_origin_seq) i := by
    obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i.index
    have eq' : back (.Ok (v, i.index)) = { x with hosts := hs } := eq
    refine ⟨hs, eq', ?_⟩
    rw [eq']
    rw [gens, vstages, payload, seq] at own
    exact ⟨own, slots, form, hs, _, _, _, rfl⟩
  cases o with
  | none =>
    cases same run2
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf s i causes, host, slot, ⟨none, first, rfl⟩, rfl, id, .refl _, rfl, rfl, R, by rw [eq]⟩
  | some position =>
  obtain ⟨o1, look, run3⟩ := bound run2
  clear run2
  have here : s.stages.val[position.val]?.join = o1 := by rw [vstages] at look; exact stage_looked look
  cases o1 with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true] at run3
    cases same run3
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf s i causes, host, slot, ⟨some position, first, by
      simp only [Option.bind_some, boardOf, here]⟩, rfl, id, .refl _, rfl, rfl, R, by rw [eq]⟩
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
  obtain ⟨rfl, keys, K⟩ := counted_keeps (sel := s.roce_selective) (b := boardOf s i causes) counts
  obtain ⟨hs, eq, own, slots, form⟩ := put (lentSenders s.generators) stages v.next_payload_seq v.next_origin_seq index2
  have eq' : back (.Ok ({ v with generators := lentSenders (boardOf s i causes).senders, stages := stages }, index2)) =
      { x with hosts := hs } := eq
  rw [payload, seq] at own
  refine ⟨s, i, { boardOf s i causes with stages := keptStages stages, index := index2, causes := causes' }, host, slot,
    ⟨some position, first, ?_⟩, rfl, keys, K, rfl, rfl, ?_, by rw [eq']⟩
  · simp only [Option.bind_some, boardOf, here]
    exact ⟨delay, stages, index2, causes', way, counts, rfl⟩
  · rw [eq']
    exact ⟨own, slots, form, hs, _, _, _, rfl⟩

/-- **The last part of a feedback arrival whose pair has ended**, on the shipped code. -/
private theorem paired {SPRAY : Bool} {x x1 y : Rust} {node : image.NodeDescriptor} {a : Raw} {ack : image.PacketDescriptor}
    {number origin bytes : U64} {causes : scalar.PendingCauses} {mid out : Children} {s : image.HostState}
    {i : stage_index.HostStageSlot} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (sound : Sound (boardOf s i noCauses))
    (ends : scalar.host.TransitionState.complete_pair x node ack number origin bytes noCauses = ok (.Ok (), x1, causes))
    (act : scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, out)) :
    ∃ c ms last, PairFollows x.image node.id a.key.time_ns s.roce_selective (some (number, origin, bytes)) ack (boardOf s i noCauses) ms c ∧
      Starts x y node a s i c ms last mid out := by
  obtain ⟨s', i', b, host', index', step, rfl, keys, K, senders, next, R, same'⟩ := pair_ended whole ends
  obtain rfl := Option.some.inj (host.symm.trans host')
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain ⟨host1, slot1⟩ := R.here host index
  have board : boardOf (b.host s s.next_origin_seq) { i with index := b.index } b.causes = b := rfl
  obtain ⟨c, ms, last, follows, K2, begins, R2, H, W⟩ := stage_followed (s := b.host s s.next_origin_seq)
    (i := { i with index := b.index }) (causes := b.causes) (R.whole whole) (by rw [same']; exact store) owner host1 slot1
    (by rw [board]; exact sound.kept K (keys keyed_none)) (stage_releases act)
  rw [board] at follows K2
  have eq : packets x1 = packets x := by rw [packets, packets, same']
  refine ⟨c, ms, last, ⟨b, step, R.image ▸ follows⟩, K.trans K2, ?_, R.trans R2, ?_, fun p inside => ?_, W⟩
  · have := R.image ▸ begins
    change AllBegin x.image node.id b.senders.val b.next ms c.next at this
    rwa [senders, next] at this
  · exact ⟨H.store, fun p mem => by rw [← eq]; exact H.fresh p mem, fun id other => by rw [← eq]; exact H.kept id other, H.distinct⟩
  · have := follows.begets (sound.kept K (keys keyed_none)) p inside
    rw [senders] at this
    exact this.earlier (fun i g at' idle => ⟨g, at', rfl, idle⟩) rfl K.planned

/-- **The last part of the shipped feedback arrivals.** -/
theorem followed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {ack : image.PacketDescriptor}
    {ended : Option (U64 × U64 × U64)} {mid out : Children} {s : image.HostState} {i : stage_index.HostStageSlot}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (sound : Sound (boardOf s i noCauses)) (run : AfterPair SPRAY x y node a ack ended mid out) :
    ∃ c ms last, PairFollows x.image node.id a.key.time_ns s.roce_selective ended ack (boardOf s i noCauses) ms c ∧
      Starts x y node a s i c ms last mid out := by
  cases ended with
  | none =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨boardOf s i noCauses, [], s.next_origin_seq, ⟨rfl, rfl⟩,
      .refl _, .nil, .refl host index, ⟨store, by simp, fun _ _ => rfl, by simp⟩, by simp, [], .nil _ _, by simp [emits], rfl⟩
  | some t =>
    obtain ⟨number, origin, bytes⟩ := t
    obtain ⟨causes0, x1, causes, blank, ends, act⟩ := run
    obtain rfl := no_causes blank
    exact paired whole store owner host index sound ends act

end DispatchProof.HostArm
