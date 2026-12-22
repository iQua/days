import Proof.Dispatch.StageArrival
import Proof.Dispatch.Started

/-! # The counters of the stages, against the specification

`stage_notice` names the counters of a host by the call that writes them. Here they are those
of the stage specification: each stage that the index names for the flow of the message and
that still waits for bytes takes one `StageSpec.advance`. No other stage record changes. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The stage still waits for bytes of its inputs. -/
abbrev owes (s : image.CollectiveStage) (n : Nat) : Bool :=
  StageSpec.waiting (StageProof.required s.dependencies) (StageProof.current s.dependencies) (.delivered n)

/-- **One delivery of `n` bytes at the stages `positions`**, in order. A stage that waits counts
    it, and receives at most the bytes that it needs. -/
inductive Tallies (n : Nat) : List Nat → Records → Records → Prop
  | done (l : Records) : Tallies n [] l l
  | skip {p : Nat} {ps : List Nat} {l l' : Records} (idle : ∀ s, l[p]?.join = some s → owes s n = false)
      (rest : Tallies n ps l l') : Tallies n (p :: ps) l l'
  | count {p : Nat} {ps : List Nat} {l l' : Records} {s : image.CollectiveStage} {bytes : U64}
      (at' : l[p]? = some (some s)) (active : owes s n = true)
      (now : let deps := { s.dependencies with inbound_bytes_received := bytes }
        StageProof.current deps = StageSpec.advance (StageProof.current s.dependencies) (.delivered n) ∧
          (StageProof.current deps).received ≤ (StageProof.required deps).received)
      (rest : Tallies n ps
        (l.set p (some { s with dependencies := { s.dependencies with inbound_bytes_received := bytes } })) l') :
      Tallies n (p :: ps) l l'

/-- A stage that the delivery does not name keeps its record. -/
theorem Tallies.other {n : Nat} {ps : List Nat} {l l' : Records} (h : Tallies n ps l l') {p : Nat} (out : p ∉ ps) :
    l'[p]? = l[p]? := by
  induction h with
  | done => rfl
  | skip _ _ ih => exact ih fun inside => out (List.mem_cons_of_mem _ inside)
  | count _ _ _ _ ih =>
    rw [ih fun inside => out (List.mem_cons_of_mem _ inside)]
    exact List.getElem?_set_ne fun eq => out (by subst eq; exact List.mem_cons_self ..)

/-- **What one stage has after the delivery**, if the index names no stage twice: one step of
    the specification if it is named and waits, and its old record otherwise. -/
theorem Tallies.stage {n : Nat} {ps : List Nat} {l l' : Records} (h : Tallies n ps l l') (once : ps.Nodup)
    {p : Nat} {s : image.CollectiveStage} (at' : l[p]? = some (some s)) :
    ∃ s', l'[p]? = some (some s') ∧ s'.activated = s.activated ∧
      StageProof.required s'.dependencies = StageProof.required s.dependencies ∧
      StageProof.current s'.dependencies = if p ∈ ps ∧ owes s n = true
        then StageSpec.advance (StageProof.current s.dependencies) (.delivered n)
        else StageProof.current s.dependencies := by
  induction h with
  | done => exact ⟨s, at', rfl, rfl, by simp⟩
  | @skip q ps l l' idle rest ih =>
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    by_cases eq : p = q
    · subst eq
      have := idle s (by rw [at']; rfl)
      exact ⟨s, by rw [rest.other apart]; exact at', rfl, rfl, by simp [this]⟩
    · obtain ⟨s', now, live, same', counts⟩ := ih once at'
      exact ⟨s', now, live, same', by simpa [eq] using counts⟩
  | @count q ps l l' s0 bytes here active now rest ih =>
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    by_cases eq : p = q
    · subst eq
      obtain rfl : s = s0 := by rw [at'] at here; exact Option.some.inj (Option.some.inj here)
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
      refine ⟨{ s with dependencies := { s.dependencies with inbound_bytes_received := bytes } },
        by rw [rest.other apart]; exact List.getElem?_set_self inside, rfl, rfl, ?_⟩
      rw [ite_eq_left ⟨List.mem_cons_self .., active⟩]
      exact now.1
    · obtain ⟨s', now, live, same', counts⟩ := ih once (by rw [List.getElem?_set_ne (Ne.symm eq)]; exact at')
      exact ⟨s', now, live, same', by simpa [eq] using counts⟩

/-! ## The shipped loop -/

/-- **`receive` is one step of the specification**, from its success. -/
theorem receives {stage : Option image.CollectiveStage} {flow inbound : event.FlowId} {q b n : U64} {node : event.NodeId}
    {o : Option (scalar.PendingCollectiveProgress × image.CollectiveStage)}
    (run : scalar.receive_stage stage flow inbound (.Segment q b n) node = ok (.Ok o)) :
    match o with
    | none => ∀ s, stage = some s → owes s n.val = false
    | some (_, s') => ∃ s bytes, stage = some s ∧ owes s n.val = true ∧
        s' = { s with dependencies := { s.dependencies with inbound_bytes_received := bytes } } ∧
        StageProof.current s'.dependencies = StageSpec.advance (StageProof.current s.dependencies) (.delivered n.val) ∧
        (StageProof.current s'.dependencies).received ≤ (StageProof.required s'.dependencies).received := by
  unfold scalar.receive_stage at run
  cases stage with
  | none => cases same run; rintro s ⟨⟩
  | some s =>
  obtain ⟨⟨r, deps⟩, receive, run⟩ := bound run
  unfold scalar.stage.receive image.StageDependencies.inbound_complete at receive
  simp only [bind_ok] at receive
  split at receive
  · rename_i full
    cases same receive
    cases same run
    rintro _ ⟨⟩
    simp only [decide_eq_true_eq] at full
    simp [owes, StageSpec.waiting, StageProof.required, StageProof.current, full]
  rename_i short
  simp only [decide_eq_true_eq] at short
  try dsimp only at receive
  obtain ⟨o', add, receive⟩ := bound receive
  obtain ⟨r1, some', receive⟩ := bound receive
  cases r1 with
  | Err e => simp at receive; obtain ⟨rfl, rfl⟩ := receive; cases same run
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at receive
  split at receive
  · cases same receive; cases same run
  rename_i room
  obtain ⟨_, _, receive⟩ := bound receive
  cases same receive
  cases same run
  have sum : val.val = s.dependencies.inbound_bytes_received.val + n.val := by
    have h := StageProof.checked_add s.dependencies.inbound_bytes_received n
    simp only [lift] at add
    obtain rfl := same add
    split at h
    · obtain ⟨z, eq, v⟩ := h
      rw [eq] at some'
      simp [core.option.Option.ok_or] at some'
      rw [← some']; exact v
    · rw [h] at some'
      simp [core.option.Option.ok_or] at some'
  have low : val.val ≤ s.dependencies.inbound_predecessor_bytes.val := by
    simpa [UScalar.lt_equiv] using room
  have ne : s.dependencies.inbound_bytes_received.val ≠ s.dependencies.inbound_predecessor_bytes.val :=
    fun eq => short (UScalar.eq_of_val_eq eq)
  have lt : s.dependencies.inbound_bytes_received.val < s.dependencies.inbound_predecessor_bytes.val := by omega
  refine ⟨s, val, rfl, decide_eq_true lt, rfl, ?_, low⟩
  · simp [StageProof.current, StageSpec.advance, sum]

/-- The stages of the host that wait for the flow, as the index has them. -/
def waiters (index : stage_index.HostStageIndex) (flow : event.FlowId) : List Nat :=
  match ControlFrame.result (stage_index.HostStageIndex.inbound_successors_of index flow) with
  | some (some (positions, _), _) => positions.val.map (·.val)
  | _ => []

/-- **`record_inbound_progress` is one delivery of the specification**, from its success. -/
theorem counted_spec {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {q b n : U64} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound (.Segment q b n) node causes =
      ok (.Ok (), gens', stages', index', causes')) :
    Tallies n.val (waiters index inbound) stages.items.val stages'.items.val := by
  have loop : ∀ (give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex)
      (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
        (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.record_inbound_progress_loop give back gens l inbound (.Segment q b n) node causes successors releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) →
          Tallies n.val ((successors.val.drop i.val).map (·.val)) l.val res.2.2.2.val := by
    intro give gens successors
    refine scalar.record_inbound_progress_loop.fixpoint_induct give gens inbound (.Segment q b n) node successors
      (motive := fun f => ∀ back l causes releasable i, Sizes.Holds (f back l causes releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) →
          Tallies n.val ((successors.val.drop i.val).map (·.val)) l.val res.2.2.2.val) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · rename_i more
        obtain ⟨position, pick, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨r, receive, run4⟩ := bound run3
        clear run run1 run2 run3
        have here : successors.val[i.val]? = some position := by
          exact looked pick
        obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp here
        have head : (successors.val.drop i.val).map (·.val) =
            position.val :: (successors.val.drop (i.val + 1)).map (·.val) := by
          rw [List.drop_eq_getElem_cons inside, List.map_cons, value]
        have look : l.val[position.val]?.join = stage := stage_at (l := l) look
        cases r with
        | Err e => cases same run4; exact fun bad => by cases bad
        | Ok o =>
        have R := receives receive
        try dsimp only at run4
        cases o with
        | none =>
          simp only [bind_ok, uncurry] at run4
          obtain ⟨j, add, run5⟩ := bound run4
          intro good keeps
          have rest := step _ _ _ _ _ res run5 good keeps
          rw [head, ← Start.next add]
          exact .skip (fun s is => R s (look.symm.trans is)) rest
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        try simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, bytes, rfl, active, rfl, now⟩ := R
        try simp only [uncurry] at run5
        obtain ⟨j, add, run6⟩ := bound run5
        intro good keeps
        have rest := step _ _ _ _ _ res run6 good (fun s => keeps s)
        rw [head, ← Start.next add]
        rw [items] at rest
        exact .count (Option.join_eq_some_iff.mp look) active now rest
      · rename_i less
        cases same run
        intro _ keeps
        rw [keeps, List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using less)]
        exact .done _
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  unfold waiters
  rw [look]
  cases o with
  | none => cases same run1; exact .done _
  | some p =>
  obtain ⟨successors, releasable⟩ := p
  try simp only [uncurry] at run1
  obtain ⟨⟨r, index1, causes1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  have := loop give gens.items successors _ stages.items causes releasable 0#usize _ all rfl (fun _ => rfl)
  simpa using this

/-- **The step of a stage message, in the specification's terms.** Each named stage counts the
    bytes of the message as one arrival (`StageSpec.arrival`), the senders stay, and the starts
    follow from the new counters. `Opens.spec` and `opened_spec` say what one start is. -/
theorem notice_spec {sent : Sent} {input a plan timer} (does : noticeReplies sent .host input a plan timer) :
    ∃ packet slot b c ms, Brings sent a packet ∧ packet.kind = .StageNotify ∧
      input.privateState.rest.index = some slot ∧
      StageSpec.arrival packet.size_bytes.val = .delivered packet.size_bytes.val ∧
      Tallies packet.size_bytes.val (waiters slot.index packet.flow) input.privateState.rest.state.stages.val b.stages.val ∧
      b.senders = input.privateState.rest.state.generators ∧ b.next = input.privateState.rest.state.next_payload_seq ∧
      Ensues input.privateState.rest.net a.target a.key.time_ns input.privateState.rest.state.roce_selective b ms c ∧
      plan.rest = input.privateState.rest.after slot c ∧ plan.ops = ms.filterMap Begun.op ∧ timer = none := by
  obtain ⟨packet, slot, stages, index, causes, c, ms, brings, kind, _, has, counts, ensues, rfl, rfl⟩ := does
  exact ⟨packet, slot, _, c, ms, brings, kind, has, rfl, by have := counted_spec counts; exact this, rfl, rfl, ensues, rfl, rfl, rfl⟩

end DispatchProof.HostArm
