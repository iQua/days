import Proof.Pfc.SettlementStorage
import Proof.Pfc.HostRoleObservation
import Proof.Pfc.Park
import Proof.Pfc.HostRole

/-! End-to-end host pause test before any window check or credit
accrual. An open tick continues to ordinary transport. A blocked tick
terminates in the updated generator, class index and trace. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.roce RustTime.dcqcn RustTime.mechanism_trace
open LeanGuard.Days LeanGuard.Days.Semantics Reception

structure Armed (parent : Event) (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  tick : r.pacer_armed = true
  token : r.pacing_timer_payload = parent.payload
  time : g.next_emission.departure_time_ns = parent.key.time_ns

/-- A phase-one tick freezes a completed controller. -/
def frozen (r : RoceGenerator) := decide (r.pacer.total_bytes.val ≤ r.snd_una.val)

def TickEffect {W : Type} (entries : W → List Nat) (parent : Event) (full : Bool)
    (mask : Pfc.PauseMask) (priority : U8) (i : Usize) (table final : Host.Generators)
    (sets out : Sets W) (g : FlowGeneratorState) (prior : RoceGenerator)
    (before : RoceSenderView) (ctrl : DcqcnController) (advance : Option DcqcnTransitionRecord)
    (result : pfc.host.Tick) : Prop :=
  let initial := if full then some before else none
  let r := {prior with controller := ctrl, pacer_armed := false}
  match gate mask priority.val (Grid.senderConfig prior) ctrl.current_rate_bps.val
      (Grid.senderState g prior) with
  | none => result = .Open r initial ∧ final = table ∧ out = sets
  | some response =>
    ∃ t step row, result = .Blocked row ∧
      response = ⟨Grid.senderState t r, none, none⟩ ∧
      final = ⟨table.items.set i t⟩ ∧
      Park.Output parent priority i g t prior r initial step ∧
      step.record parent t r initial = ok row ∧ Published full advance row ∧
      ∀ c j, Contains entries out c j ↔ Contains entries sets c j ∨
        (priority.val = c ∧ step.parked.map UScalar.val = some j)

variable {C W F : Type} {controllers : pfc.reception.Controllers C} {sets : Sets W}
  {holders : Sets C} {ops : pfc.reception.Parked W} {entries : W → List Nat}
  {table : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8} {mask : Pfc.PauseMask} {i : Usize} {flow : FlowDescriptor}
  {parent : Event} {g t : FlowGeneratorState} {prior r : RoceGenerator}
  {flows : FlowRead F} {image : F}

private theorem preserved {before : Option RoceSenderView} {out : Sets W}
    {step : pfc.park.Blocked} (source : Located table classes i g prior flow)
    (inv : Inventory entries sets table stages classes mask)
    (armed : prior.pacer_armed = true) (active : Host.activeAt stages i.val = true)
    (result : Park.Output parent flow.priority i g t prior r before step)
    (position : step.parked = if Host.member true r.window_parked mask flow.priority.val
      (Grid.senderConfig r) (Grid.senderState t r) then some i else none)
    (changed : ∀ c j, Contains entries out c j ↔ Contains entries sets c j ∨
      (step.class.val = c ∧ step.parked.map UScalar.val = some j)) :
    Inventory entries out ⟨table.items.set i t⟩ stages classes mask := by
  have kind : t.kind = .Roce r := congrArg FlowGeneratorState.kind result.generator
  have same : t.flow = g.flow := by rw [result.generator]
  refine inventory_write inv source.slot (fun _ _ => rfl) kind
    (same.symm ▸ source.priority) ?_ ?_
  · intro c
    rw [changed, inv, selected_at source.slot source.kind source.priority,
      result.dataClass, active, position]
    have absent : ¬ Host.member true prior.window_parked mask c
        (Grid.senderConfig prior) (Grid.senderState g prior) := by
      rw [Host.member_iff]
      simp [armed]
    by_cases target : flow.priority.val = c
    · subst c
      simp [absent]
    · simp [target]
  · intro c j other
    rw [changed, position]
    split <;> simp [other]

private theorem data_gate (counts : Counts controllers holders mask)
    (priority : U8) (bound : priority.val < 8) :
    ∃ n, pfc.host.data_gate controllers holders none priority = ok (.Controllers n) ∧
      n.val = (mask.getD priority.val []).length := by
  obtain ⟨s, n, hit, get, eq⟩ := counts priority.val bound
  exact ⟨n, by simp [pfc.host.data_gate, lift, Array.index_usize,
    core.convert.num.FromUsizeU8.from_val_eq, hit, get], eq⟩

/-- A valid tick reads only its own data class. The pause test is the
actual branch to the terminal blocked result or to ordinary transport.
The resulting index remains exact for all priorities and positions. -/
theorem tick_refines (laws : SetLaws ops entries)
    (counts : Counts controllers holders mask)
    (inv : Inventory entries sets table stages classes mask)
    (source : Located table classes i g prior flow) (armed : Armed parent g prior)
    (active : Host.activeAt stages i.val = true) (window : prior.window_parked = false)
    (outstanding : prior.snd_una.val ≤ g.bytes_emitted.val)
    (lookup : flows.call image g.flow = ok (.Ok flow))
    (valid : frozen prior = false →
      Host.WhenDue prior.controller (Dcqcn.later parent.key.time_ns.val 1))
    (full : Bool) :
    ∃ before ctrl advance result final out,
      pfc.host.tick controllers ops flows parent g.flow i table
        (some ⟨holders, sets, none⟩) image full =
        ok (.Ok (result, advance), final, fun x => x, some ⟨holders, out, none⟩) ∧
      Grid.senderView before = Grid.senderState g prior ∧
      pfc.host.phase_one parent g.flow full (frozen prior) prior.controller = ok (advance, ctrl) ∧
      Advanced parent g.flow full (frozen prior) prior.controller ctrl advance ∧
      TickEffect entries parent full mask flow.priority i table final sets out g prior
        before ctrl advance result ∧
      Inventory entries out final stages classes mask := by
  obtain ⟨get, _, write⟩ := Host.at_index table.items i g source.slot
  obtain ⟨ctrl, advance, materialize, applied⟩ :=
    phase_one_refines parent g.flow full (frozen prior) prior.controller valid
  obtain ⟨n, read, count⟩ := data_gate counts flow.priority source.bound
  obtain ⟨before, choice, t, view, first, run, effect⟩ := Park.tick_refines parent mask
    flow.priority n i g prior ctrl full count window outstanding
  have snapshot : pfc.host.snapshot full g prior = ok (if full then some before else none) := by
    cases full <;> simp [pfc.host.snapshot, view]
  have token : core.cmp.PartialEq.ne.trait_default PayloadId.Insts.CoreCmpPartialEqPayloadId
      prior.pacing_timer_payload parent.payload = ok false := by
    simp [armed.token, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  unfold frozen at materialize
  cases table
  simp only [pfc.host.tick, get, source.kind, armed.tick, token, armed.time,
    ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
    bind_ok, snapshot, ge_iff_le, UScalar.le_equiv, materialize, uncurry, lookup,
    core.result.Result.Insts.CoreOpsTry.branch, read, run]
  split at effect
  · rename_i openGate
    obtain ⟨rfl, rfl⟩ := effect
    refine ⟨before, ctrl, advance, _, _, _, rfl, first, materialize, applied, ?_, inv⟩
    simp [TickEffect, gate, openGate]
  · rename_i paused
    obtain ⟨step, rfl, outcome, position⟩ := effect
    obtain ⟨out, insert, changed⟩ := insert_refines laws step
      (outcome.dataClass.symm ▸ source.bound) (fun _ row =>
        insert_room laws inv source.slot source.kind armed.tick row)
    obtain ⟨after, due, _, _, record⟩ := outcome.trace
    simp only [write, insert, record, bind_ok, uncurry]
    refine ⟨before, ctrl, advance, _, _, _, rfl, first, materialize, applied, ?_,
      preserved source inv armed.tick active outcome position changed⟩
    simp only [TickEffect, gate, paused]
    refine ⟨t, step, _, rfl, outcome.sender, rfl, outcome, record,
      publish_refines full advance _, ?_⟩
    rw [outcome.dataClass] at changed
    exact changed

/-- Ordinary pacing and window decisions after an open gate can
replace the sender without editing the pause index. The data class
is already free, regardless of the resulting pacer or window state. -/
theorem open_tick_inventory {full : Bool} {final : Host.Generators} {out : Sets W}
    {before : RoceSenderView} {ctrl : DcqcnController} {advance : Option DcqcnTransitionRecord}
    {disarmed : RoceGenerator} {view : Option RoceSenderView}
    (inv : Inventory entries sets table stages classes mask)
    (source : Located table classes i g prior flow)
    (result : TickEffect entries parent full mask flow.priority i table final sets out g prior
      before ctrl advance (.Open disarmed view))
    (same : t.flow = g.flow) (kind : t.kind = .Roce r) :
    Inventory entries out ⟨final.items.set i t⟩ stages classes mask := by
  by_cases free : Pfc.eligible mask flow.priority.val
  · simp only [TickEffect, gate, free, ↓reduceIte] at result
    obtain ⟨_, rfl, rfl⟩ := result
    refine inventory_write inv source.slot (fun _ _ => rfl) kind (same.symm ▸ source.priority)
      (fun c => ?_) (fun _ _ _ => Iff.rfl)
    rw [inv, selected_at source.slot source.kind source.priority]
    by_cases target : flow.priority.val = c
    · subst c
      simp [Host.member, free]
    · simp [target]
  · simp [TickEffect, gate, free] at result

end PfcControl.HostRole
