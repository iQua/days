import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.LabelStep
import Proof.Dispatch.StageProgress
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.SwiftStore

/-! # Swift feedback at its sender, on the shipped code

An ACK, a NACK or a resource NACK of Swift goes to the first sender of its flow. `swiftHears` is Swift's part of the shared
step `pairReplies`: the two windows move, the timer restarts if something is still on its way, and the pair looks at its next
turn. `swift_heard` proves that `host_swift_feedback_arrival` takes this step, and `swift_spared` what it keeps of the pair.
The pair refuses an acknowledgment that is not at a packet boundary, so no fact about the packet is needed. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The delay table -/

/-- **The host store has the right table for each Swift pair.** The store computes the tables
    at the start, and no call changes them. -/
def Scaled (x : Rust) : Prop :=
  ∀ {slot p : Usize} {s : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {t : swift.SwiftScaleTable},
    (states x.hosts)[slot.val]? = some s → s.generators.val[p.val]? = some g → g.kind = .Swift q →
      scalar.HostStore.swift_table x.hosts slot p = ok (some t) → scaleOf q = ok t

theorem scale_read {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} {p : Usize}
    {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {t : swift.SwiftScaleTable} (whole : x.local_node = none)
    (scaled : Scaled x) (host : (states x.hosts)[node.state_slot.val]? = some s) (at' : s.generators.val[p.val]? = some g)
    (kind : g.kind = .Swift q) (run : scalar.TransitionState.swift_scale_table x node p q = ok (.Ok t)) : scaleOf q = ok t := by
  unfold scalar.TransitionState.swift_scale_table at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, read, run⟩ := bound run
  cases o with
  | none =>
    obtain ⟨most, one, run⟩ := bound run
    obtain ⟨table, two, run⟩ := bound run
    cases same run
    simp only [scaleOf, one, bind_ok, two]
  | some table =>
    cases same run
    exact scaled (by simpa using host) at' kind read

/-- **The delay tables are right in each state of the run.** -/
theorem Still.scaled {net : image.SimulationImage} {x : Rust} (still : Still net x) : Scaled x := by
  intro slot p s g q t host at' kind read
  obtain ⟨h, first, gens, _⟩ := still.host_at host
  have here := congrArg (·[p.val]?) gens
  simp only [List.getElem?_map, at', Option.map_some] at here
  obtain ⟨g0, there, eq⟩ := Option.map_eq_some_iff.mp here
  have eq := congrArg Prod.snd eq.symm
  cases kind0 : g0.kind with
  | Swift q0 =>
    simp only [fixedOf, kind, kind0, Transport.swift.injEq] at eq
    obtain ⟨_, _, _, one, two, three⟩ := eq
    simpa only [scaleOf, one, two, three] using still.lists.scales first there kind0 read
  | _ => simp [fixedOf, kind, kind0] at eq

/-! ## The step of the protocol -/

/-- The kind of the packet gives the word and the header. -/
theorem swift_says_once {kind : image.PacketKind} {said said' : swift.SwiftFeedbackKind} {header header' : image.SwiftAckHeader}
    (one : Into.SwiftSays kind said header) (two : Into.SwiftSays kind said' header') : said = said' ∧ header = header' := by
  cases kind <;> cases said <;> first
    | exact one.elim
    | (cases said' <;> first
        | exact two.elim
        | (obtain rfl : _ = header := one
           obtain rfl : _ = header' := two
           exact ⟨rfl, rfl⟩))

/-- **The reaction of one Swift pair to its feedback.** The timers name the token that the pair has before. -/
def swiftHears : Hears := fun net packet _ sel link _ g a out =>
  ∃ said header q table res g1 q1, Into.SwiftSays packet.kind said header ∧ g.kind = .Swift q ∧ scaleOf q = ok table ∧
    scalar.swift.feedback a.target a packet said header net.stop_time_ns false table g q = ok (.Ok res, g1, q1) ∧
    out = ⟨⟨g1, sel, res.tick_ns, res.new_rto_ns⟩, link, q.pacing_timer_payload, res.superseded_rto_ns, none⟩

theorem swiftHears_once {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : Reaction} (one : swiftHears net packet hops sel link position g a out)
    (two : swiftHears net packet hops sel link position g a out') : out = out' := by
  obtain ⟨said, header, q, table, res, g1, q1, word, kind, scale, step, rfl⟩ := one
  obtain ⟨said', header', q', table', res', g1', q1', word', kind', scale', step', rfl⟩ := two
  obtain ⟨rfl, rfl⟩ := swift_says_once word word'
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  cases same (scale.symm.trans scale')
  cases same (step.symm.trans step')
  rfl

/-! ## The parts of the reaction -/

/-- **The first part of the reaction**: the sequence numbers and the timer. -/
private theorem frontier {q : image.SwiftGenerator} {ack now : U64} {said : swift.SwiftFeedbackKind}
    {sample : swift.SwiftFeedbackSample} :
    Holds (swift.apply_feedback_frontier q said ack sample now) fun v => ∀ o, v.1 = .Ok o →
      (v.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.total_bytes = q.total_bytes ∧ v.2.rto_ns = q.rto_ns) ∧
      q.snd_una.val ≤ v.2.snd_una.val ∧ (v.2.snd_una < v.2.next_psn → q.snd_una < q.next_psn) ∧
      Clock now q.rto_ns (q.snd_una < q.next_psn) (v.2.snd_una < v.2.next_psn) q.rto_deadline_ns v.2.rto_deadline_ns
        o.superseded_rto_ns o.new_rto_ns := by
  unfold swift.apply_feedback_frontier
  simp only [swift.on_its_way, bind_ok, decide_eq_true_eq]
  refine Holds.bind fun _ _ => Holds.pair (Holds.pair (Holds.bind fun _ _ => Holds.bind fun una picked => ?_))
  have grows : q.snd_una.val ≤ una.val := by
    split at picked <;> cases same picked
    · rename_i more; exact more
    · exact Nat.le_refl _
  refine Holds.bind fun _ _ => Holds.bind fun fresh _ => Holds.bind fun both moved => Holds.pair ?_
  have up : q.snd_una.val ≤ both.2.val ∧ (both.2 < both.1 → q.snd_una < q.next_psn) ∧
      (fresh = false → both = (q.next_psn, q.snd_una)) := by
    split at moved
    · rename_i yes
      obtain ⟨next, choice, moved⟩ := bound moved
      cases same moved
      refine ⟨grows, fun less => ?_, fun no => by rw [no] at yes; cases yes⟩
      have less : una.val < next.val := less
      show q.snd_una.val < q.next_psn.val
      split at choice
      · cases same choice; omega
      · split at choice <;> cases same choice <;> omega
    · cases same moved; exact ⟨Nat.le_refl _, id, fun _ => rfl⟩
  have old : ∀ {o : Option U64}, (if q.snd_una < q.next_psn then ok (some q.rto_deadline_ns) else ok none) = ok o →
      o = if q.snd_una < q.next_psn then some q.rto_deadline_ns else none := branched
  unwind
  all_goals intro o eq
  all_goals first
    | (cases eq; done)
    | (cases eq
       refine ⟨⟨rfl, rfl, rfl⟩, up.1, up.2.1, ?_⟩
       first
         | (rename_i no _
            have stay := up.2.2 (by simpa using no)
            exact .inl ⟨rfl, rfl, by rw [stay], rfl⟩)
         | (have zero : q.rto_ns = 0#u64 := by
              have := ‹¬q.rto_ns > 0#u64›
              exact UScalar.eq_of_val_eq (by scalar_tac)
            exact .inr (.inl ⟨zero, rfl, rfl⟩))
         | (have on : ¬q.rto_ns = 0#u64 := by
              have := ‹q.rto_ns > 0#u64›
              intro zero; rw [zero] at this; scalar_tac
            have gone := old ‹(if q.snd_una < q.next_psn then ok _ else ok none) = ok _›
            first
              | exact .inr (.inr ⟨on, gone, .inr ⟨‹¬both.2 < both.1›, rfl⟩⟩)
              | exact .inr (.inr ⟨on, gone, .inl ⟨‹both.2 < both.1›, rfl,
                  timer_sum ‹lift (U64.checked_add now q.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› ‹_›⟩⟩)))

/-- The second part changes only the windows and the gap between two frames. -/
private theorem windows {q : image.SwiftGenerator} {table : swift.SwiftScaleTable} {said : swift.SwiftFeedbackKind}
    {sample : swift.SwiftFeedbackSample} {now acked : U64} :
    Holds (swift.apply_feedback_windows q table said sample now acked) fun v =>
      (v.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.total_bytes = q.total_bytes ∧ v.2.rto_ns = q.rto_ns) ∧
        v.2.snd_una = q.snd_una ∧ v.2.next_psn = q.next_psn ∧ v.2.rto_deadline_ns = q.rto_deadline_ns := by
  unfold swift.apply_feedback_windows
  unwind
  all_goals exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **What Swift's feedback does to the pair**, before `settle`. -/
private theorem reacted {q : image.SwiftGenerator} {sent now : U64} {table : swift.SwiftScaleTable}
    {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} :
    Holds (swift.on_feedback q sent table said header now) fun v => ∀ o, v.1 = .Ok o →
      (v.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.total_bytes = q.total_bytes ∧ v.2.rto_ns = q.rto_ns) ∧
      q.snd_una.val ≤ v.2.snd_una.val ∧ (v.2.snd_una < v.2.next_psn → q.snd_una < q.next_psn) ∧
      Clock now q.rto_ns (q.snd_una < q.next_psn) (v.2.snd_una < v.2.next_psn) q.rto_deadline_ns v.2.rto_deadline_ns
        o.superseded_rto_ns o.new_rto_ns := by
  have still : (q.pacing_timer_payload = q.pacing_timer_payload ∧ q.total_bytes = q.total_bytes ∧ q.rto_ns = q.rto_ns) ∧
      q.snd_una.val ≤ q.snd_una.val ∧ (q.snd_una < q.next_psn → q.snd_una < q.next_psn) ∧
      Clock now q.rto_ns (q.snd_una < q.next_psn) (q.snd_una < q.next_psn) q.rto_deadline_ns q.rto_deadline_ns none none :=
    ⟨⟨rfl, rfl, rfl⟩, Nat.le_refl _, id, .inl ⟨rfl, rfl, .rfl, rfl⟩⟩
  intro v run o fine
  unfold swift.on_feedback at run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run; rw [← run] at fine; cases fine
  | Ok sample =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · cases same run; cases fine; exact still
  split at run
  · cases same run; cases fine; exact still
  obtain ⟨⟨r, q1⟩, front, run⟩ := bound run
  cases r with
  | Err e => simp [uncurry] at run; rw [← run] at fine; cases fine
  | Ok first =>
  have F := frontier _ front _ rfl
  simp only [uncurry, bind_ok] at run
  split at run
  · cases same run; cases fine; exact F
  obtain ⟨⟨r, q2⟩, window, run⟩ := bound run
  cases r with
  | Err e => simp at run; rw [← run] at fine; cases fine
  | Ok _ =>
  obtain ⟨⟨token, total, rto⟩, una, next, due⟩ := windows _ window
  simp only [uncurry, bind_ok] at run
  cases same run
  cases fine
  dsimp only at token total rto una next due F ⊢
  rw [token, total, rto, una, next, due]
  exact F

/-- **What the feedback step keeps of the pair**, and what it does to the sequence numbers and the timer. -/
private theorem swift_parts {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {said : swift.SwiftFeedbackKind}
    {header : image.SwiftAckHeader} {stop : U64} {full : Bool} {table : swift.SwiftScaleTable}
    {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {res : scalar.swift.FeedbackOut}
    (run : scalar.swift.feedback node a packet said header stop full table g q = ok (.Ok res, g', q')) :
    (scalar.swift.feedback node a packet said header stop false table g q = ok (.Ok { res with record := none }, g', q') ∧
      g'.kind = .Swift q' ∧ Settles (q.total_bytes.val ≤ q'.snd_una.val) (q'.next_psn.val < q.total_bytes.val) g g') ∧
    (q'.pacing_timer_payload = q.pacing_timer_payload ∧ q'.rto_ns = q.rto_ns) ∧ q.snd_una.val ≤ q'.snd_una.val ∧
      (q'.snd_una < q'.next_psn → q.snd_una < q.next_psn) ∧
      Clock a.key.time_ns q.rto_ns (q.snd_una < q.next_psn) (q'.snd_una < q'.next_psn) q.rto_deadline_ns q'.rto_deadline_ns
        res.superseded_rto_ns res.new_rto_ns := by
  unfold scalar.swift.feedback at run ⊢
  obtain ⟨o, add, run⟩ := bound run
  rw [add, bind_ok]
  obtain ⟨r, count, run⟩ := bound run
  rw [count, bind_ok]
  cases r with
  | Err e => simp at run
  | Ok n =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  obtain ⟨⟨r, q1⟩, step, run⟩ := bound run
  rw [step, bind_ok]
  cases r with
  | Err e =>
    simp only [uncurry, core.result.Result.map_err] at run
    obtain ⟨r1, again, run⟩ := bound run
    obtain ⟨e', _, again⟩ := bound again
    cases same again
    simp at run
  | Ok timers =>
  obtain ⟨⟨token, total, rto⟩, grows, on, clock⟩ := reacted _ step _ rfl
  simp only [uncurry, core.result.Result.map_err, bind_ok] at run ⊢
  obtain ⟨⟨r, g2, q2⟩, settle, run⟩ := bound run
  rw [settle, bind_ok]
  cases r with
  | Err e => simp at run
  | Ok tick =>
  obtain ⟨armed, rfl, kind, S⟩ := swift_settles settle
  simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run ⊢
  obtain ⟨rfl, rfl, one, two, three⟩ : g' = g2 ∧ q' = { q1 with pacer_armed := armed } ∧
      res.superseded_rto_ns = timers.superseded_rto_ns ∧ res.new_rto_ns = timers.new_rto_ns ∧ res.tick_ns = tick := by
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at token total rto grows on clock S ⊢
  refine ⟨⟨by rw [one, two, three], kind, S.flow, S.bytes, fun done => S.done ?_, fun idle => (S.just idle).imp_left fun all => ?_, fun waits => ?_⟩,
    ⟨token, rto⟩, grows, on, ?_⟩
  · rw [total]; exact done
  · rw [total] at all; exact all
  · have more := S.ready waits; rw [total] at more; exact more
  · rw [one, two]; exact clock

/-! ## What the reaction keeps -/

/-- **What Swift's reaction keeps.** -/
theorem swift_spared {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : Reaction} (reacts : swiftHears net packet hops sel link position g a out)
    (_ : g.flow = packet.flow) (counted : Counted sel g)
    (_ : ∀ n size total, (factsOf packet).edge = some n → grid g = some (size, total) → Edge size total n) : Spared sel g a out := by
  obtain ⟨said, header, q, table, res, g1, q1, _, kind, _, step, rfl⟩ := reacts
  obtain ⟨counts, whole⟩ := Edges.swift_whole counted kind
  have keeps : Edges.Keeps (Edges.swift q) (Edges.swift q1) := Edges.swift_feedback whole _ step
  obtain ⟨⟨_, kind1, S⟩, ⟨token, rto⟩, grows, on, clock⟩ := swift_parts step
  have flow : g1.flow = g.flow := S.flow
  have bytes : g1.bytes_emitted = g.bytes_emitted := S.bytes
  have total : q1.total_bytes = q.total_bytes := keeps.total
  exact
    { fixed := by
        have fixed := keeps.fixed
        unfold fixedOf
        dsimp only
        rw [kind, kind1, flow]
        exact congrArg _ fixed
      over := fun idle => S.done ((counts.all idle).trans grows)
      pair := fun t tcp => by rw [kind] at tcp; cases tcp
      ordinary := by simp [fixedOf, kind, Transport.isFalcon]
      token := by unfold fixedOf; rw [kind]; rfl
      records := rfl
      kept := fun _ _ => rfl
      others := fun _ => id
      counted := Edges.swift_counted ⟨by rw [bytes, total]; exact counts.within, fun idle => by
        rw [total]; exact (S.just idle).elim id fun old => (counts.all old).trans grows⟩ keeps.whole kind1 (fun waits => by rw [total]; exact S.ready waits)
      swap := fun seq => by
        have rule := clock.swap (seq := seq) (token := q.pacing_timer_payload) (tick := res.tick_ns) on
        unfold armedOf
        dsimp only
        rw [kind, kind1]
        dsimp only
        rw [rto, token]
        exact rule
      quits := fun ends => absurd rfl ends }

/-! ## The shipped handler -/

/-- What an unchanged entry leaves of the store. -/
private theorem unwritten {store : scalar.HostStore} {slot : Usize} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (run : scalar.HostStore.entry_mut store slot = ok (some (s, i), back)) : back (some (s, i)) = store := by
  have still : ∀ {T : Type} {v w : alloc.vec.Vec T} {t : T}, v.val[slot.val]? = some t → w.val = v.val.set slot.val t → w = v := by
    intro T v w t at' eq
    obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
    exact (alloc.vec.Vec.eq_iff ..).mpr (eq.trans (here ▸ List.set_getElem_self inside))
  cases store with
  | Empty => simp [scalar.HostStore.entry_mut] at run
  | Local e =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · cases same run; rfl
    · simp at run
  | Table t =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        dsimp only
        rw [still atA (writeA _), still atB (writeB _)]
      · simp at run
    · simp at run
  | LocalSwift e =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · cases same run; rfl
    · simp at run
  | TableSwift t =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        dsimp only
        rw [still atA (writeA _), still atB (writeB _)]
      · simp at run
    · simp at run

/-- **A borrow of a host that only reads** leaves the run as it was. -/
theorem lent_back {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) : back (.Ok (v, index)) = x := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  cases r0 with
  | Err e => cases same run
  | Ok k =>
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have old := unwritten read
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  cases s
  cases ‹image.TcpReceivers› <;>
  · simp only [bind_ok] at run
    cases same run
    exact congrArg (fun hs => ({ x with hosts := hs } : Rust)) old

/-- **`source_mut` lends the pair at a position**, and it is the borrow of `flow_source_mut` if the pair is the first of its
    flow. -/
theorem lent_at {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {position : Usize} {v : scalar.SourceView}
    {back : core.result.Result scalar.SourceView scalar.ExecutionError → Rust} (whole : x.local_node = none)
    (first : ∀ i, (indices x.hosts)[node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index))
    (run : scalar.TransitionState.source_mut x node position = ok (.Ok v, back)) :
    ∃ s i g, Lent x node.state_slot.val flow position s i g (fun r => back (match r with
      | .Ok (some (_, w)) => .Ok w
      | _ => .Ok v)) ∧ v = SourceTick.view s g x.packets := by
  unfold scalar.TransitionState.source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨generatorAt, generatorPut⟩ := taken generator
  refine ⟨s, i, g, ⟨at' ▸ E.state, at' ▸ E.index, first i (at' ▸ E.index), generatorAt, fun w => ⟨_, rfl, ?_, ?_⟩⟩, rfl⟩
  · exact E.kept _
  · rw [E.stored, at']
    have put : putGenerator w.generator = s.generators.set position w.generator :=
      alloc.vec.Vec.ext _ _ ((generatorPut w.generator).trans (by simp))
    simp only [written, ← put]

/-- **The PLB step comes before the timers of the pair**, and writes the sprayer only. So the call is that of a state with the new sprayer. -/
theorem Lent.labelled {x z z' : Rust} {a : Raw} {packet : image.PacketDescriptor} {slot : Nat} {flow f : event.FlowId} {position : Usize}
    {s : image.HostState} {i : stage_index.HostStageSlot} {g : image.FlowGeneratorState}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust} {w : scalar.SourceView} {ack : plb.AckEvent}
    (C : Consumed x z a packet) (L : Lent z slot flow position s i g back)
    (planned : z.spray.isSome = true → z.image.spray.isSome = true)
    (run : scalar.TransitionState.plb_ack (back (.Ok (some (position, w)))) f ack = ok (.Ok (), z')) :
    ∃ choices, Consumed x { z with spray := choices } a packet ∧
      Lent { z with spray := choices } slot flow position s i g (fun r => { back r with spray := choices }) ∧
      z' = { back (.Ok (some (position, w))) with spray := choices } := by
  obtain ⟨hs, put, _, _⟩ := L.back w
  rw [put] at run ⊢
  have kept := label_kept (w := { z with hosts := hs }) C.paths (by exact planned) rfl rfl rfl run
  obtain ⟨⟨choices, rfl⟩, _⟩ := label_step (x := { z with hosts := hs }) (by exact planned) run
  refine ⟨choices, { C with paths := kept, wrote := C.wrote.frame rfl rfl }, { L with back := fun v => ?_ }, rfl⟩
  obtain ⟨hs, put, rest⟩ := L.back v
  exact ⟨hs, by rw [put], rest⟩

/-- **`host_swift_feedback_arrival` on the shipped code** is the reaction `swiftHears`, and the question to the card. -/
theorem swift_heard {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader}
    (real : Real (hostStorage sentBits) x) (scaled : Scaled x) (planned : x.spray.isSome = x.image.spray.isSome) (owner : node.id = a.target)
    (stored : packets x a.payload.val = some e) (word : Into.SwiftSays e.descriptor.kind said header)
    (run : scalar.host.TransitionState.host_swift_feedback_arrival SPRAY x node a e.descriptor said header blank = ok (.Ok (), y, out)) :
    Heard SPRAY swiftHears x y node a blank out := by
  unfold scalar.host.TransitionState.host_swift_feedback_arrival at run
  obtain ⟨r, routed, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r, z⟩, gone, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  have C : Consumed x z a e.descriptor := consumed real.store gone
  have whole := C.whole.trans real.whole
  -- The host finds the pair of the flow.
  obtain ⟨⟨r, back0⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s0, i0, host, slot, rfl, vgens, -⟩ := stages_lent whole lend
  simp only [uncurry] at run
  obtain ⟨⟨o, index1⟩, first, run⟩ := bound run
  obtain rfl : index1 = i0.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  simp only [uncurry] at run
  cases o with
  | none => cases same run
  | some position =>
  obtain ⟨g0, get, run⟩ := bound run
  have at' : s0.generators.val[position.val]? = some g0 := by
    rw [vgens] at get
    unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index Slice.index_usize at get
    split at get
    · simp at get
    · rename_i eq; cases same get; exact eq
  cases kind : g0.kind <;> simp only [kind] at run
  case Swift q =>
    simp only [lent_back lend] at run
    obtain ⟨r, table, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok t =>
    have scale := scale_read whole (fun {_ _ _ _ _ _} => by unfold Scaled at scaled; rw [C.hosts]; exact scaled) host at' kind table
    simp only [bind_ok] at run
    -- The pair reacts.
    obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
    cases r with
    | Err e => cases same run
    | Ok v1 =>
    obtain ⟨s, i, g, L, rfl⟩ := lent_at (flow := e.descriptor.flow) whole
      (fun i here => by obtain rfl := Option.some.inj (slot.symm.trans here); exact first) borrow
    obtain rfl : s0 = s := Option.some.inj (host.symm.trans L.state)
    obtain rfl : g0 = g := Option.some.inj (at'.symm.trans L.generator)
    obtain ⟨waited, was, run⟩ := bound run
    obtain ⟨⟨r, g1, q1⟩, step, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok res =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨r, pfc⟩, seat, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨r, cursor, out1⟩, sent, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨⟨plain, _⟩, _⟩ := swift_parts step
    rw [owner] at plain
    let new : Reaction := ⟨⟨g1, s0.roce_selective, res.tick_ns, res.new_rto_ns⟩, s0.pfc, q.pacing_timer_payload,
      res.superseded_rto_ns, none⟩
    -- The rest of the call, from a state that may have another sprayer.
    have finish : ∀ {z1 back1}, z1.image = z.image → Consumed x z1 a e.descriptor →
        Lent z1 node.state_slot.val e.descriptor.flow position s0 i g0 back1 →
        (do let z2 ← scalar.host.TransitionState.supersede (back1 (.Ok (some (position, { SourceTick.view s0 g0 z1.packets with
              generator := g1, pfc := pfc
              port := { (SourceTick.view s0 g0 z1.packets).port with next_origin_seq := cursor } })))) node.id q.pacing_timer_payload res.superseded_rto_ns
            let trace ← scalar.pfc.host.publish full none res.record z2.mechanism_transitions
            scalar.host.TransitionState.ask_card { z2 with mechanism_transitions := trace } node a out1) = ok (.Ok (), y, out) →
        Heard SPRAY swiftHears x y node a blank out := by
      intro z1 back1 net C1 L1 run
      obtain ⟨z2, replaced, run⟩ := bound run
      obtain ⟨trace, _, ask⟩ := bound run
      have R : Reacted swiftHears x _ node a e.descriptor blank out1 s0 i g0 position new pfc cursor :=
        L1.reacted (transitions := trace) C1 (out := new) ⟨said, header, q, t, _, g1, q1, word, kind, scale,
          (show scalar.swift.feedback a.target a e.descriptor said header z1.image.stop_time_ns false t g0 q = ok (.Ok { res with record := none }, g1, q1) by rw [net]; exact plain), rfl⟩ (.refl _ _)
          (priority_of (x := z1) (by change scalar.image_flow z1.image _ = _; rw [C1.net]; exact routed)) was seat sent replaced
      refine ⟨e, _, y, out1, out, s0, i, g0, position, new, pfc, cursor, stored, ?_, R, ask, rfl, rfl⟩
      cases is : e.descriptor.kind <;> cases said <;> rw [is] at word <;> first | exact word.elim | rfl
    split at run
    · obtain ⟨moved, _, run⟩ := bound run
      cases moved with
      | none => exact finish rfl C L run
      | some ack =>
        dsimp only at run
        obtain ⟨⟨r, z3⟩, label, run⟩ := bound run
        cases r with
        | Err e => simp at run
        | Ok _ =>
        simp only [bind_ok, uncurry] at run
        obtain ⟨choices, C1, L1, rfl⟩ := Lent.labelled C L (fun on => by rw [C.net, ← planned, ← C.paths.sprays]; exact on) label
        exact finish (z1 := { z with spray := choices }) rfl C1 L1 run
    · exact finish rfl C L run
  all_goals cases same run

/-! ## The case of the arm -/

/-- The packet of the event is Swift feedback. -/
def SwiftFeedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e said header, packets x a.payload.val = some e ∧ Into.SwiftSays e.descriptor.kind said header

/-- **Swift feedback at its sender** is the shared step with the reaction `swiftHears`, in every run with Swift. -/
theorem swift_feedback {image : SimulationImage (family (Role Kept))} {SPRAY TRIM : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d (Into.swiftly SPRAY TRIM))
    (includes : ∀ {input a plan timer}, pairReplies fix.content fix.carried swiftHears .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SwiftFeedback := by
  refine pair_feedback (hears := swiftHears) owned ids distinct includes once listed armed run given begin' sized ?_
    (fun heard _ => swift_spared heard) buf held rest'
  intro x y before n a old children sync _ case own role ran
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  obtain ⟨e, said, header, stored, word⟩ := case
  exact ⟨_, _, .inl rfl, rfl, swift_heard (sentBits := sentBits) real (run.still there).scaled
    ((run.still there).sprays.trans (congrArg (·.spray.isSome) (run.still there).image.symm)) own stored word
    (Into.swift_feedback enters (hosted_by (Prod.mk.inj role).1) (arrives role) real.store stored word ran)⟩

end DispatchProof.HostArm
