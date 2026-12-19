import Proof.Pfc.Host
import Proof.Pfc.GridStatus
import Proof.Dcqcn.Materialize

/-!
The host gate in `host_roce_pacing_timer` operates after disarming the
pacer and materializing the controller. Its references are the committed
`Host.member` and LeanGuard's `Roce.onPausedTick`. See `Proof.Pfc.Host`
for the standards and Days differences. The credit-link branch shares
this code and uses the next packet's size in whole credit units.
-/

namespace PfcControl.Park

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce RustTime.scalar.pfc.park
open LeanGuard.Days LeanGuard.Days.Semantics DcqcnProof

/-- All changes to a blocked generator, its optional parked-set insertion
and the observation of the installed state. The position belongs to the
original generator table. The tick consumes no link or pacing credit. -/
structure Output (parent : event.Event) (priority : U8) (position : Usize)
    (g t : FlowGeneratorState) (prior r : RoceGenerator) (before : Option RoceSenderView)
    (blocked : Blocked) : Prop where
  generator : t = { g with
    kind := .Roce r
    next_emission := { g.next_emission with status := t.next_emission.status }
    feedback := { g.feedback with
      outstanding_bytes := t.feedback.outstanding_bytes
      unacknowledged_bytes := t.feedback.outstanding_bytes } }
  outstanding : t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  sender : Roce.onPausedTick (Grid.senderConfig prior) r.controller.current_rate_bps.val
      (Grid.senderState g prior) = ⟨Grid.senderState t r, none, none⟩
  credit : (Grid.senderState t r).creditQuanta = (Grid.senderState g prior).creditQuanta
  parked : (Grid.senderState t r).pacer = .parked
  dataClass : blocked.class = priority
  position : blocked.parked = if r.next_psn.val < r.pacer.total_bytes.val ∧
      r.snd_una.val < r.pacer.total_bytes.val then some position else none
  trace : ∃ after due, Grid.senderView after = Grid.senderState t r ∧
    due.val = min (Dcqcn.increaseDue (state r.controller)) (Dcqcn.decreaseDue (state r.controller)) ∧
    blocked.record parent t r before = ok (before.map fun v => .Roce (.Sender
      { Grid.resumeRecord parent.key parent.target g.flow priority r v after due with
        kind := .Tick
        class_paused := true }))

private theorem record (parent : event.Event) (priority : U8) (g : FlowGeneratorState)
    (r : RoceGenerator) (before after : RoceSenderView) (due : U64)
    (hdue : r.controller.due_ns = ok due) :
    scalar.roce_sender_record parent.key parent.target g.flow .Tick (some .ClassPaused) priority r
      none none none before after = ok (.Roce (.Sender
        { Grid.resumeRecord parent.key parent.target g.flow priority r before after due with
          kind := .Tick
          class_paused := true })) := by
  simp [scalar.roce_sender_record, core.option.Option.map, hdue, Grid.resumeRecord]

/-- Even the last short packet needs a whole number of credit units.
A zero-byte remainder costs nothing. Compare with the available *bytes*
over the natural numbers so a large credit pool cannot overflow. -/
private theorem needed (c : CreditEgressState) (r : RoceGenerator) (unit : 0 < c.unit_bytes.val) :
    ∃ n, (if r.next_psn < r.pacer.total_bytes then do
            let size ← packet_size r r.next_psn
            c.packet_units size
          else ok 0#u64) = ok n ∧
      (c.available_credits ≥ n ↔ Roce.packetSize (Grid.senderConfig r) r.next_psn.val ≤
        c.unit_bytes.val * c.available_credits.val) := by
  split
  · rename_i pending
    obtain ⟨size, get, bytes⟩ := Grid.packet_size_refines r r.next_psn
      (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp pending))
    simp only [get, bind_ok, CreditEgressState.packet_units, ← bytes, ge_iff_le, UScalar.le_equiv]
    split
    · rename_i zero
      refine ⟨_, rfl, ?_⟩
      simp [zero]
    obtain ⟨n, div, ceil⟩ := Protocols.success
      (core.num.U64.div_ceil.spec size c.unit_bytes (Nat.ne_of_gt unit))
    refine ⟨n, div, ?_⟩
    rw [ceil, ceilDiv_le_iff_le_mul unit]
  · rename_i empty
    have bound := Nat.le_of_not_lt (mt (UScalar.lt_equiv _ _).mpr empty)
    refine ⟨_, rfl, ?_⟩
    simp [Roce.packetSize, Grid.senderConfig, Nat.sub_eq_zero_of_le bound]

private theorem install (parent : event.Event) (priority : U8) (position : Usize)
    (g : FlowGeneratorState) (prior : RoceGenerator) (controller : dcqcn.DcqcnController)
    (before : Option RoceSenderView) (outstanding : prior.snd_una.val ≤ g.bytes_emitted.val) :
    let r := { prior with controller, pacer_armed := false }
    ∃ t, ∃ step : Blocked, scalar.settle_roce_sender g r .Blocked = ok t ∧
      Output parent priority position g { t with kind := .Roce r } prior r before step := by
  intro r
  obtain ⟨bytes, sub, value, _⟩ := Protocols.success
    (U64.sub_spec (x := g.bytes_emitted) (y := prior.snd_una) outstanding)
  let status : GeneratorStatus :=
    if prior.snd_una.val ≥ prior.pacer.total_bytes.val then .Finished else .Blocked
  let t := { g with
    next_emission := { g.next_emission with status }
    feedback := { g.feedback with outstanding_bytes := bytes, unacknowledged_bytes := bytes } }
  have settle : scalar.settle_roce_sender g r .Blocked = ok t := by
    simp only [scalar.settle_roce_sender, settled_status, r, ge_iff_le, UScalar.le_equiv, t,
      status, sub, bind_ok]
    split <;> simp
  let installed := { t with kind := FlowGeneratorKind.Roce r }
  obtain ⟨after, final, projected⟩ := Grid.sender_view_refines installed r
  obtain ⟨due, hd, hval⟩ := due_ns_refines r.controller
  let insert := if r.next_psn.val < r.pacer.total_bytes.val ∧ r.snd_una.val < r.pacer.total_bytes.val
    then some position else none
  refine ⟨t, ⟨priority, insert⟩, settle, rfl, value, ?_, rfl, ?_, rfl, rfl,
    after, due, projected, hval, ?_⟩
  · by_cases done : prior.pacer.total_bytes.val ≤ prior.snd_una.val <;>
      simp [Roce.onPausedTick, Roce.settle, Grid.senderState, Grid.senderConfig,
        Grid.pacerFor, Grid.status, t, r, status, done]
  · by_cases done : prior.pacer.total_bytes.val ≤ prior.snd_una.val <;>
      simp [Grid.senderState, Grid.pacerFor, Grid.status, t, r, status, done]
  · cases before with
    | none => rfl
    | some v =>
      have written := record parent priority installed r v after due hd
      unfold installed at final written
      simp only [Blocked.record, core.option.Option.map,
        Blocked.record.closure.Insts.CoreOpsFunctionFnOnceTupleRoceSenderViewMechanismTransitionRecord.call_once,
        uncurry, final, bind_ok, bind_tc_ok, written, Option.map_some]
      rfl

private theorem insertion (r : RoceGenerator) (position : Usize) :
    (if r.next_psn < r.pacer.total_bytes then
       if r.snd_una < r.pacer.total_bytes then ok (some position) else ok none
     else ok none) = ok (if r.next_psn.val < r.pacer.total_bytes.val ∧
       r.snd_una.val < r.pacer.total_bytes.val then some position else none) := by
  simp only [UScalar.lt_equiv, ite_and]
  split_ifs <;> rfl

/-- The active tick of a host queue pair is outside a window park.
Only the count in its addressed class is supplied by controller storage.
An open class leaves the generator intact. A blocked class requests
exactly the position prescribed by the host inventory for the new sender.
The preceding controller advance is an input to this gate. -/
theorem tick_refines (parent : event.Event) (mask : Pfc.PauseMask) (priority : U8)
    (count position : Usize) (g : FlowGeneratorState) (prior : RoceGenerator)
    (controller : dcqcn.DcqcnController) (full : Bool)
    (read : count.val = (mask.getD priority.val []).length)
    (noWindow : prior.window_parked = false)
    (outstanding : prior.snd_una.val ≤ g.bytes_emitted.val) :
    let r := { prior with controller, pacer_armed := false }
    ∃ before result t, RoceSenderView.of g prior = ok before ∧
      Grid.senderView before = Grid.senderState g prior ∧
      tick (.Controllers count) priority position g r = ok (result, t) ∧
      if Pfc.eligible mask priority.val then result = none ∧ t = g
      else ∃ blocked, result = some blocked ∧
        Output parent priority position g t prior r (if full then some before else none) blocked ∧
        blocked.parked = if Host.member true r.window_parked mask priority.val
          (Grid.senderConfig r) (Grid.senderState t r) then some position else none := by
  intro r
  obtain ⟨before, get, initial⟩ := Grid.sender_view_refines g prior
  have openGate : Pfc.eligible mask priority.val = true ↔ count.val = 0 := by
    rw [Pfc.eligible, List.isEmpty_iff_length_eq_zero, read]
  by_cases allowed : Pfc.eligible mask priority.val
  · refine ⟨before, none, g, get, initial, ?_, by simp [allowed]⟩
    simp only [tick, openGate.mp allowed]
  obtain ⟨t, step, settle, installed⟩ := install parent priority position g prior controller
    (if full then some before else none) outstanding
  have nonempty := mt openGate.mpr allowed
  refine ⟨before, some step, { t with kind := .Roce r }, get, initial, ?_, ?_⟩
  · change scalar.settle_roce_sender g r .Blocked = ok t at settle
    cases holding : count.val
    · contradiction
    · simp only [tick, holding, insertion, settle, bind_ok]
      rw [← installed.position, ← installed.dataClass]
  · rw [ite_eq_right allowed]
    refine ⟨step, rfl, installed, ?_⟩
    rw [installed.position, Host.member, installed.parked]
    simp [Grid.senderConfig, Grid.senderState, r, noWindow, allowed]

/-- The other possible link gate compares the next packet's byte size
to the supplied credits. Sufficient credit leaves the generator intact.
Insufficient credit invokes the same paused-tick rule. -/
theorem credit_tick_refines (parent : event.Event) (c : CreditEgressState)
    (priority : U8) (position : Usize) (g : FlowGeneratorState) (prior : RoceGenerator)
    (controller : dcqcn.DcqcnController) (full : Bool) (unit : 0 < c.unit_bytes.val)
    (outstanding : prior.snd_una.val ≤ g.bytes_emitted.val) :
    let r := { prior with controller, pacer_armed := false }
    ∃ before result t, RoceSenderView.of g prior = ok before ∧
      Grid.senderView before = Grid.senderState g prior ∧
      tick (.Credit c) priority position g r = ok (result, t) ∧
      if Roce.packetSize (Grid.senderConfig r) r.next_psn.val ≤
          c.unit_bytes.val * c.available_credits.val then result = none ∧ t = g
      else ∃ blocked, result = some blocked ∧
        Output parent priority position g t prior r (if full then some before else none) blocked := by
  intro r
  obtain ⟨before, get, initial⟩ := Grid.sender_view_refines g prior
  obtain ⟨n, load, enough⟩ := needed c r unit
  simp only [tick, load, bind_ok, ← enough]
  split
  · exact ⟨before, _, _, get, initial, rfl, rfl, rfl⟩
  obtain ⟨t, step, settle, installed⟩ := install parent priority position g prior controller
    (if full then some before else none) outstanding
  change scalar.settle_roce_sender g r .Blocked = ok t at settle
  refine ⟨before, some step, { t with kind := .Roce r }, get, initial, ?_, step, rfl, installed⟩
  simp only [insertion, settle, bind_ok]
  rw [← installed.position, ← installed.dataClass]

end PfcControl.Park
