import Proof.Dispatch.HostState

/-! # The armed timers of a host

`SimulationImage.armedTimers` asks which retransmission timers a host has armed.
`armedTimers` answers it for the state family of the shipped engine, as a function of the
host's senders. Each sender has at most one timer. When it is armed depends on the transport:

* TCP: the sender keeps its active timer, with the attempt that the timer names
  (`executor/src/scalar/tcp.rs`, `arm`).
* RoCE Go-back-N, HPCC and Swift: the retransmission timeout is on and data is in flight
  (`qp::live_timeout`, `hpcc::live_timeout`, `swift::live_timeout`).
* RoCE with a selective record: the record has an active timer generation
  (`roce_selective::live_selective_timeout`).

The conditions are those under which the engine cancels the timer when feedback arrives, and
those of the validator. A call that writes one sender changes one entry (`armed_others`,
`armed_lookup`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

open Classical in
/-- The selective record of a flow: the one that the engine's own lookup finds. -/
noncomputable def recordFor (selective : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    Option roce_selective.RoceSelectiveSenderState :=
  if found : ∃ s back, scalar.selective.find_sender_mut selective flow = ok (some s, back) then some found.choose else none

theorem recordFor_some {selective : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s : roce_selective.RoceSelectiveSenderState} {back} (look : scalar.selective.find_sender_mut selective flow = ok (some s, back)) :
    recordFor selective flow = some s := by
  have found : ∃ s back, scalar.selective.find_sender_mut selective flow = ok (some s, back) := ⟨s, back, look⟩
  obtain ⟨_, again⟩ := found.choose_spec
  unfold recordFor
  rw [dite_eq_left found]
  have := same (look.symm.trans again)
  simp only [Prod.mk.injEq, Option.some.injEq] at this
  rw [← this.1]

theorem recordFor_none {selective : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {back}
    (look : scalar.selective.find_sender_mut selective flow = ok (none, back)) : recordFor selective flow = none := by
  unfold recordFor
  rw [dite_eq_right]
  rintro ⟨s, back', again⟩
  have := same (look.symm.trans again)
  simp at this

/-- The timer of a queue pair names its pacing token. -/
def pinned (token : event.PayloadId) (deadline : U64) (on : Bool) : Option ArmedTimer :=
  if on then some ⟨.roce token.val, deadline.val⟩ else none

/-- **The armed timer of one sender.** -/
noncomputable def armedOf (selective : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) :
    Option ArmedTimer :=
  match g.kind with
  | .Tcp t => t.active_timer.map fun e => ⟨.tcp e.attempt.val, e.deadline_ns.val⟩
  | .Roce r => pinned r.pacing_timer_payload r.rto_deadline_ns <|
      match recordFor selective g.flow with
      | some s => decide (s.active_timer_generation.val ≠ 0)
      | none => decide (r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val)
  | .Hpcc q => pinned q.pacing_timer_payload q.rto_deadline_ns <|
      decide (q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val)
  | .Swift q => pinned q.pacing_timer_payload q.rto_deadline_ns <|
      decide (q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val)
  | _ => none

/-- The armed timers of a list of senders, in its order. -/
noncomputable def armedIn (selective : Option roce_selective.HostSelectiveRoceState) (senders : List image.FlowGeneratorState) :
    List (Nat × ArmedTimer) :=
  senders.filterMap fun g => (armedOf selective g).map (g.flow.val, ·)

/-- The armed timers of a host's state. -/
noncomputable def armedAt : {k : NodeKind} → RoleState (family (Role Kept)) k → List (Nat × ArmedTimer)
  | .switch, _ => []
  | .host, st => armedIn st.privateState.rest.state.roce_selective st.privateState.rest.state.generators.val

/-- **`SimulationImage.armedTimers` for the shipped engine.** -/
noncomputable def armedTimers (node : NodeDescriptor) (st : RoleState (family (Role Kept)) node.kind) : List (Nat × ArmedTimer) :=
  armedAt st

/-- The row of a host shows the timers of its senders. -/
theorem armed_row {look : Nat → Option Model.Resident} {indices : List stage_index.HostStageSlot} {ledger : Ledger}
    {net : image.SimulationImage} {slot : Nat} {s : image.HostState} :
    armedAt (decode (R := Role Kept) (k := .host) look (row sentBits indices ledger net slot s)) =
      armedIn s.roce_selective s.generators.val := rfl

/-- The timers of all flows but one. -/
def besides (flow : Nat) (timers : List (Nat × ArmedTimer)) : List (Nat × ArmedTimer) :=
  timers.filter fun entry => entry.1 != flow

private theorem besides_append {flow : Nat} {l m : List (Nat × ArmedTimer)} :
    besides flow (l ++ m) = besides flow l ++ besides flow m := List.filter_append ..

private theorem besides_one {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {l : List image.FlowGeneratorState} :
    besides g.flow.val (armedIn sel (g :: l)) = besides g.flow.val (armedIn sel l) := by
  unfold armedIn
  rw [List.filterMap_cons]
  cases armedOf sel g <;> simp [besides]

/-- **A call that writes one sender keeps the timers of all other flows.** The selective
    records of the other flows stay. -/
theorem armed_others {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {g g' : image.FlowGeneratorState} (flow : g'.flow = g.flow)
    (records : ∀ f, f ≠ g.flow → recordFor sel' f = recordFor sel f) :
    ∀ {gs : List image.FlowGeneratorState} {i : Nat}, gs[i]? = some g →
      besides g.flow.val (armedIn sel' (gs.set i g')) = besides g.flow.val (armedIn sel gs) := by
  have same : ∀ l : List image.FlowGeneratorState,
      besides g.flow.val (armedIn sel' l) = besides g.flow.val (armedIn sel l) := by
    intro l
    induction l with
    | nil => rfl
    | cons o l step =>
      by_cases eq : o.flow = g.flow
      · rw [← eq] at step ⊢
        rw [besides_one, besides_one, step]
      · have : armedOf sel' o = armedOf sel o := by unfold armedOf; rw [records _ eq]
        unfold armedIn at step ⊢
        rw [List.filterMap_cons, List.filterMap_cons, this]
        cases armedOf sel o with
        | none => exact step
        | some t =>
          change besides _ (_ :: _) = besides _ (_ :: _)
          unfold besides at step ⊢
          rw [List.filter_cons, List.filter_cons, step]
  intro gs
  induction gs with
  | nil => intro i at'; simp at at'
  | cons o l step =>
    intro i at'
    cases i with
    | zero =>
      obtain rfl : o = g := by simpa using at'
      rw [List.set_cons_zero, ← flow, besides_one, flow, besides_one, same]
    | succ i =>
      have rest := step (i := i) (by simpa using at')
      rw [List.set_cons_succ]
      change besides _ (armedIn sel' ([o] ++ l.set i g')) = besides _ (armedIn sel ([o] ++ l))
      have parts : ∀ s m, armedIn s ([o] ++ m) = armedIn s [o] ++ armedIn s m := fun s m => List.filterMap_append ..
      rw [parts, parts, besides_append, besides_append, rest, same]

/-- **The timer that a flow has armed** is the one of its sender, if no two senders of the
    host have the same flow. -/
theorem armed_lookup {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} :
    ∀ {gs : List image.FlowGeneratorState} {i : Nat}, (gs.map (·.flow)).Nodup → gs[i]? = some g →
      (armedIn sel gs).lookup g.flow.val = armedOf sel g := by
  have away : ∀ {l : List image.FlowGeneratorState}, (∀ o ∈ l, o.flow ≠ g.flow) →
      (armedIn sel l).lookup g.flow.val = none := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons o l step =>
      intro other
      have rest := step fun o mem => other o (List.mem_cons_of_mem _ mem)
      have ne : (g.flow.val == o.flow.val) = false := by
        simpa using fun eq => other o (List.mem_cons_self ..) (UScalar.eq_of_val_eq eq).symm
      unfold armedIn at rest ⊢
      rw [List.filterMap_cons]
      cases armedOf sel o with
      | none => exact rest
      | some t => simpa [List.lookup_cons, ne] using rest
  intro gs
  induction gs with
  | nil => intro i _ at'; simp at at'
  | cons o l step =>
    intro i distinct at'
    rw [List.map_cons, List.nodup_cons] at distinct
    cases i with
    | zero =>
      obtain rfl : o = g := by simpa using at'
      have rest := away fun p mem eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
      unfold armedIn at rest ⊢
      rw [List.filterMap_cons]
      cases armedOf sel o with
      | none => exact rest
      | some t => simp
    | succ i =>
      have at' : l[i]? = some g := by simpa using at'
      have rest := step distinct.2 at'
      have ne : (g.flow.val == o.flow.val) = false := by
        simpa using fun eq : g.flow.val = o.flow.val => distinct.1 (UScalar.eq_of_val_eq eq ▸
          List.mem_map_of_mem (f := (·.flow)) (List.mem_of_getElem? at'))
      unfold armedIn at rest ⊢
      rw [List.filterMap_cons]
      cases armedOf sel o with
      | none => exact rest
      | some t => simpa [List.lookup_cons, ne] using rest

/-- **Feedback that writes one sender releases no other timer.** -/
theorem none_released {image : SimulationImage (family (Role Kept))} (armed : image.armedTimers = armedTimers)
    {node : NodeDescriptor} {st st' : RoleState (family (Role Kept)) node.kind} {flow : Nat}
    (same : (besides flow (armedAt st')).Perm (besides flow (armedAt st))) :
    releasedTcpTimersMatch image node st st' flow [] = true := by
  unfold releasedTcpTimersMatch
  rw [armed]
  have : ((armedTimers node st').filter fun entry => entry.1 != flow).Perm
    ((armedTimers node st).filter fun entry => entry.1 != flow) := same
  simp [this]

end DispatchProof.HostArm
