import Proof.Dispatch.OnSpec.DepthReceive

/-! # The implicit switch layout uses the same indexed gate at zero

The single-port protocol also has a credit-return branch. It cannot
succeed at an adaptive switch. A PFC frame takes the control branch
with no addition to the table of waiting packets. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

variable {v : RoleState Rows .switch} {q : image.SwitchQueueState}
    {content : Nat → Nat → Option Content} {carried : Nat → Nat → SideRecords}
    {via : HostArm.Paths} {a : Raw} {seq : U64} {b l : Landing Kept}

def firstPort (v : RoleState Rows .switch) : PortRow :=
  ⟨v.serviceQueue, v.committedService.head?, v.committedService.head?.any v.marked.contains,
    v.privateState.wake⟩

theorem first_busy (single : v.committedService.length ≤ 1) :
    (firstPort v).busy.toList = v.committedService := by
  unfold firstPort
  match eq : v.committedService with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp [eq] at single

private theorem no_repayment (one : v.privateState.rest.queues = [q])
    (credit : onCredit v.privateState.rest = false)
    (run : repays content .switch v a seq = some l) : False := by
  have empty : creditOf q.pfc = none := by
    simpa [onCredit, one] using credit
  simp only [repays, one] at run
  split at run
  · rename_i same
    cases List.singleton_inj.mp same
    split at run
    · simp [repay, empty] at run
      cases run
    · cases run
  · cases run

theorem single_gate (one : v.privateState.rest.queues = [q])
    (credit : onCredit v.privateState.rest = false) (busy : v.committedService.length ≤ 1)
    (run : landings via content carried .switch v a seq = some l) :
    ∃ b, gateAt 0 v.privateState.rest.queues via content v.privateState.rest (firstPort v)
      v.privateState.waiting a seq = some b ∧ l = b.bring a.payload.val (carried a.payload.val a.target.val) := by
  simp only [landings] at run
  split at run
  · rename_i h kind
    obtain ⟨⟨t, d⟩, found, kind⟩ := Option.map_eq_some_iff.mp kind
    have test : headerOf (content a.payload.val a.target.val) = some h := by
      rw [found, headerOf, kind]
    simp only [pauses] at run
    refine ⟨l, ?_, ?_⟩
    · simp only [gateAt, test, first_busy busy]
      exact run
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := pause_effect run
      rfl
  · exact (no_repayment one credit run).elim
  · rename_i no _
    obtain ⟨landing, step, rfl⟩ := Option.map_eq_some_iff.mp run
    refine ⟨landing, ?_, rfl⟩
    have test : headerOf (content a.payload.val a.target.val) = none := by
      cases e : content a.payload.val a.target.val with
      | none => rfl
      | some c =>
        obtain ⟨t, d⟩ := c
        simp only [headerOf]
        split
        · rename_i h same
          exact (no h (by rw [e, Option.map_some, same])).elim
        · rfl
    have idle : (firstPort v).busy.isNone = v.committedService.isEmpty := by
      unfold firstPort
      cases v.committedService <;> rfl
    simp only [gateAt, test, idle, queueingAt_one credit (by rw [one]; rfl)]
    exact step

theorem gate_totals (port : OnSpec.Port a.key.time_ns.val v)
    (policy : ∀ q, v.privateState.rest.queues = [q] → QueueRole.Admitted q.drop_mark)
    (counts : Totals v.privateState.rest v.privateState.waiting)
    (run : gateAt 0 v.privateState.rest.queues via content v.privateState.rest (firstPort v)
      v.privateState.waiting a seq = some b)
    (within : ∀ i, b.place = some i → i ≤ v.privateState.waiting.length) :
    Totals b.rest (b.waiting v.privateState.waiting) := by
  simp only [gateAt] at run
  split at run
  · obtain ⟨_, _, q, _, ctl, _, sets, _, one, _, which, _, _, rfl⟩ := pause_effect run
    exact counts.control one which (after := q) (p' := {ctl with paused_by_controller := sets}) rfl rfl
  · unfold queueingAt at run
    split at run
    · obtain ⟨q, one⟩ := port.single
      exact metered_totals counts one (port.lined.controls _ one) run within
    · exact (entry_at (j := 0) (content := content) (a := a) (wake := (firstPort v).wake)
        (idle := (firstPort v).busy.isNone) false port policy run).totals counts within

end DispatchProof.OnSpec
