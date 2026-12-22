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

/-- These are the concrete slot operation and the three calls on the local
sender before the pause test. Only the subsequent link step can commit. -/
structure TickPrefix (table : Host.Generators) (i : Usize) (g : FlowGeneratorState)
    (parent : Event) (r : RoceGenerator) (full : Bool) (before : RoceSenderView)
    (ctrl : DcqcnController) (advance : Option DcqcnTransitionRecord) : Prop where
  slot : table.items.index_mut_usize i = ok (g, table.items.set i)
  token : pfc.host.armed parent g.flow g = ok (.Ok ())
  sender : g.kind = .Roce r
  view : pfc.host.snapshot full g r = ok (if full then some before else none)
  consumed : pfc.host.activate parent g.flow full r =
    ok (advance, {r with controller := ctrl, pacer_armed := false})

def TickEffect {W : Type} (entries : W → List Nat) (parent : Event) (full : Bool)
    (mask : Pfc.PauseMask) (priority : U8) (i : Usize) (table : Host.Generators)
    (sets out : Sets W) (g : FlowGeneratorState) (prior : RoceGenerator)
    (before : RoceSenderView) (ctrl : DcqcnController) (advance : Option DcqcnTransitionRecord)
    (choice : Option pfc.park.Blocked) (post : FlowGeneratorState) : Prop :=
  let initial := if full then some before else none
  let r := {prior with controller := ctrl, pacer_armed := false}
  match gate mask priority.val (Grid.senderConfig prior) ctrl.current_rate_bps.val
      (Grid.senderState g prior) with
  | none => choice = none ∧ post = g ∧ table.items.set i post = table.items ∧ out = sets
  | some response =>
    ∃ step row, choice = some step ∧
      response = ⟨Grid.senderState post r, none, none⟩ ∧
      Park.Output parent priority i g post prior r initial step ∧
      step.record parent post r initial = ok row ∧ Published full advance row ∧
      ∀ c j, Contains entries out c j ↔ Contains entries sets c j ∨
        (priority.val = c ∧ step.parked.map UScalar.val = some j)

variable {C W F : Type} {controllers : pfc.reception.Controllers C} {sets : Sets W}
  {holders : Sets C} {ops : pfc.reception.Parked W} {entries : W → List Nat}
  {table : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8} {mask : Pfc.PauseMask} {i : Usize} {flow : FlowDescriptor}
  {parent : Event} {g t : FlowGeneratorState} {prior r : RoceGenerator}
  {data : core.ops.function.FnOnce F Unit (core.result.Result U8 ExecutionError)} {key : F}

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

theorem tick_prefix {full : Bool} {before : RoceSenderView}
    {ctrl : DcqcnController} {advance : Option DcqcnTransitionRecord}
    (slot : table.items.val[i.val]? = some g) (kind : g.kind = .Roce prior)
    (armed : Armed parent g prior)
    (view : pfc.host.snapshot full g prior = ok (if full then some before else none))
    (phase : pfc.host.phase_one parent g.flow full (frozen prior) prior.controller =
      ok (advance, ctrl)) :
    TickPrefix table i g parent prior full before ctrl advance := by
  refine ⟨?_, ?_, kind, view, ?_⟩
  · simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq, slot]
  · simp [pfc.host.armed, kind, armed.tick, armed.token, armed.time,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  · unfold frozen at phase
    simp only [pfc.host.activate, ge_iff_le, UScalar.le_equiv, phase, bind_ok, uncurry]

/-- A valid tick reads only its own data class. The pause test is the
actual branch to the terminal blocked result or to ordinary transport.
The resulting index remains exact for all priorities and positions. -/
theorem tick_refines (laws : SetLaws ops entries)
    (counts : Counts controllers holders mask)
    (inv : Inventory entries sets table stages classes mask)
    (source : Located table classes i g prior flow) (armed : Armed parent g prior)
    (active : Host.activeAt stages i.val = true) (window : prior.window_parked = false)
    (outstanding : prior.snd_una.val ≤ g.bytes_emitted.val)
    (lookup : data.call_once key () = ok (.Ok flow.priority))
    (valid : frozen prior = false →
      Host.WhenDue prior.controller (Dcqcn.later parent.key.time_ns.val 1))
    (full : Bool) :
    ∃ before ctrl advance choice post out,
      TickPrefix table i g parent prior full before ctrl advance ∧
      pfc.host.tick controllers ops data i g
        {prior with controller := ctrl, pacer_armed := false}
        (some ⟨holders, sets, none⟩) key =
        ok (.Ok choice, post, some ⟨holders, out, none⟩) ∧
      Grid.senderView before = Grid.senderState g prior ∧
      pfc.host.phase_one parent g.flow full (frozen prior) prior.controller = ok (advance, ctrl) ∧
      Advanced parent g.flow full (frozen prior) prior.controller ctrl advance ∧
      TickEffect entries parent full mask flow.priority i table sets out g prior
        before ctrl advance choice post ∧
      Inventory entries out ⟨table.items.set i post⟩ stages classes mask := by
  obtain ⟨_, same, _⟩ := Host.at_index table.items i g source.slot
  obtain ⟨ctrl, advance, materialize, applied⟩ :=
    phase_one_refines parent g.flow full (frozen prior) prior.controller valid
  obtain ⟨n, read, count⟩ := data_gate counts flow.priority source.bound
  obtain ⟨before, choice, t, view, first, run, effect⟩ := Park.tick_refines parent mask
    flow.priority n i g prior ctrl full count window outstanding
  have snapshot : pfc.host.snapshot full g prior = ok (if full then some before else none) := by
    cases full <;> simp [pfc.host.snapshot, view]
  have pre := tick_prefix source.slot source.kind armed snapshot materialize
  refine ⟨before, ctrl, advance, ?_⟩
  simp only [pfc.host.tick, bind_ok, uncurry, lookup, core.result.Result.Insts.CoreOpsTry.branch,
    read, run]
  split at effect
  · rename_i openGate
    obtain ⟨rfl, rfl⟩ := effect
    refine ⟨_, _, _, pre, rfl, first, materialize, applied, ?_, ?_⟩
    · simp [TickEffect, gate, openGate, same]
    · rw [same]
      exact inv
  · rename_i paused
    obtain ⟨step, rfl, outcome, position⟩ := effect
    obtain ⟨out, insert, changed⟩ := insert_refines laws step
      (outcome.dataClass.symm ▸ source.bound) (fun _ row =>
        insert_room laws inv source.slot source.kind armed.tick row)
    obtain ⟨_, _, _, _, record⟩ := outcome.trace
    simp only [insert, bind_ok]
    refine ⟨_, _, _, pre, rfl, first, materialize, applied, ?_,
      preserved source inv armed.tick active outcome position changed⟩
    simp only [TickEffect, gate, paused]
    refine ⟨step, _, rfl, outcome.sender, outcome, record, publish_refines full advance _, ?_⟩
    rw [outcome.dataClass] at changed
    exact changed

/-- Ordinary pacing and window decisions after an open gate can
replace the sender without editing the pause index. The data class
is already free, regardless of the resulting pacer or window state. -/
theorem open_tick_inventory {full : Bool} {post : FlowGeneratorState} {out : Sets W}
    {before : RoceSenderView} {ctrl : DcqcnController} {advance : Option DcqcnTransitionRecord}
    (inv : Inventory entries sets table stages classes mask)
    (source : Located table classes i g prior flow)
    (result : TickEffect entries parent full mask flow.priority i table sets out g prior
      before ctrl advance none post)
    (same : t.flow = g.flow) (kind : t.kind = .Roce r) :
    Inventory entries out ⟨table.items.set i t⟩ stages classes mask := by
  by_cases free : Pfc.eligible mask flow.priority.val
  · simp only [TickEffect, gate, free, ↓reduceIte] at result
    obtain ⟨_, _, _, rfl⟩ := result
    refine inventory_write inv source.slot (fun _ _ => rfl) kind (same.symm ▸ source.priority)
      (fun c => ?_) (fun _ _ _ => Iff.rfl)
    rw [inv, selected_at source.slot source.kind source.priority]
    by_cases target : flow.priority.val = c
    · subst c
      simp [Host.member, free]
    · simp [target]
  · simp [TickEffect, gate, free] at result

end PfcControl.HostRole
