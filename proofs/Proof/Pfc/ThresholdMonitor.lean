import Proof.Pfc.ThresholdView
import Proof.Time.Key

namespace PfcControl.Threshold

open Aeneas Aeneas.Std Result RustTime.image RustTime.scalar RustTime.mechanism_trace
open LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)

def selected (i : Option PfcIngressState) (p : Usize) (h : p.val < 8) : Option Monitor :=
  i.map fun x => monitor x p h

/-- The switch supplies one resolved monitor and the packet actually
arriving or leaving the waiting queue. A missing monitor is permitted. -/
structure Input (i : Option PfcIngressState) (t : pfc.threshold.Trigger) (s : Trigger) : Prop where
  bound : t.priority.val < 8
  queue : t.queue_id.val = 0
  key : EventProof.key t.key = s.key
  node : t.node.val = s.node
  link : ∀ x ∈ i, x.controlled_link.val = s.link
  priority : t.priority.val = s.priority
  flow : t.flow.val = s.flow
  bytes : t.bytes.val = s.bytes
  valid : ∀ m ∈ selected i t.priority bound, Valid m

def request (plan : PfcFramePlan) : Request :=
  ⟨plan.channel_index.val, plan.flow.val,
    ⟨plan.header.controlled_link.val, plan.header.priority.val, plan.header.pause⟩⟩

def movement : PfcOccupancyAction → Movement
  | .Admit => .enqueue
  | .Drain => .drain

def signal : PfcControlAction → Pfc.Control
  | .Pause => .pause
  | .Resume => .resume

/-- All fields of a persisted threshold row. The flow is in the frame
plan, while the controller channel belongs to the ingress configuration. -/
structure RecordView (r : PfcThresholdTransitionRecord) (s : Record) : Prop where
  key : EventProof.key r.key = s.trigger.key
  node : r.node.val = s.trigger.node
  queue : r.queue_id.val = 0
  link : r.controlled_link.val = s.trigger.link
  priority : r.priority.val = s.trigger.priority
  xon : r.xon_bytes.val = s.before.xon
  xoff : r.xoff_bytes.val = s.before.xoff
  capacity : r.buffer_capacity_bytes.val = s.before.capacity
  amount : r.amount_bytes.val = s.trigger.bytes
  action : movement r.action = s.movement
  before : r.before_occupancy_bytes.val = s.before.occupancy
  asserted : r.before_asserted = s.before.asserted
  after : r.after_occupancy_bytes.val = s.after.occupancy
  paused : r.after_asserted = s.after.asserted
  emitted : r.emitted.map signal = s.emitted

abbrev Signals := Option PfcFramePlan × Option PfcThresholdTransitionRecord

/-- Exact post-state at the selected priority. All other slots and the
configuration stay fixed. Silence preserves the entire ingress. -/
structure Output (i j : Option PfcIngressState) (p : Usize) (h : p.val < 8)
    (actual : Signals) (u : Update) : Prop where
  state : selected j p h = u.state
  valid : ∀ m ∈ u.state, Valid m
  write : match u.record with
    | none => j = i
    | some _ => ∃ x depth gate, i = some x ∧ j = some
        { x with
          occupancy_bytes := x.occupancy_bytes.set p depth
          pause_asserted := x.pause_asserted.set p gate }
  row : Option.Rel RecordView actual.2 u.record
  frame : actual.1.map request = u.record.bind Record.request

variable {t : pfc.threshold.Trigger} {s : Trigger} {i : PfcIngressState}

private theorem index {α : Type} (v : Aeneas.Std.Array α 8#usize)
    {p : Usize} (h : p.val < 8) :
    v.index_usize p = ok (v.val[p.val]'(by simpa using h)) := by
  have bound : p.val < v.val.length := by simpa using h
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound]

private theorem write {α : Type} (v : Aeneas.Std.Array α 8#usize)
    {p : Usize} (h : p.val < 8) (a : α) : v.update p a = ok (v.set p a) := by
  have bound : p.val < v.val.length := by simpa using h
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound]
  rfl

/-- Hysteresis makes the opposite edge impossible in each direction. -/
private theorem hysteresis (m : Monitor) (a : PfcOccupancyAction) (d : Nat)
    (valid : Valid m) (on : m.xoff ≠ 0) (room : d ≤ m.capacity)
    (dir : match a with | .Admit => m.occupancy ≤ d | .Drain => d ≤ m.occupancy) :
    let (g, edge) := Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ d
    (match a with
      | .Admit => if d ≥ m.xoff then true else m.asserted
      | .Drain => if d > m.xon then m.asserted else false) = g.asserted ∧
    edge = (if g.asserted = m.asserted then none else
      some (if g.asserted then .pause else .resume)) ∧
    Valid { m with occupancy := d, asserted := g.asserted } := by
  obtain ⟨gap, cap, _, state⟩ := valid.resolve_left on
  cases a <;> cases h : m.asserted <;>
    simp [h, Pfc.occupancyTransition, Valid, on, gap, cap, room] at state dir ⊢ <;>
    split_ifs <;> simp_all <;> omega

private theorem change_refines (inp : Input (some i) t s) (a : PfcOccupancyAction) (d : U64)
    (on : (monitor i t.priority inp.bound).xoff ≠ 0)
    (room : d.val ≤ (monitor i t.priority inp.bound).capacity)
    (dir : match a with
      | .Admit => (monitor i t.priority inp.bound).occupancy ≤ d.val
      | .Drain => d.val ≤ (monitor i t.priority inp.bound).occupancy) :
    ∃ actual j, pfc.threshold.change i t a d = ok (actual, j) ∧
      Output (some i) (some j) t.priority inp.bound actual
        (change s (monitor i t.priority inp.bound) (movement a) d.val) := by
  let m := monitor i t.priority inp.bound
  let transition := Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ d.val
  let g := transition.1.asserted
  have valid : Valid m := inp.valid _ rfl
  obtain ⟨gate, emitted, next⟩ := hysteresis m a d.val valid on room dir
  have read : (match (generalizing := false) a with
    | .Admit => if d >= i.xoff_threshold_bytes.val[t.priority.val]'(by simpa using inp.bound)
        then ok true else ok m.asserted
    | .Drain => if d > i.xon_threshold_bytes.val[t.priority.val]'(by simpa using inp.bound)
        then ok m.asserted else ok false) = ok g := by
    cases a <;>
      simp only [ge_iff_le, gt_iff_lt, UScalar.le_equiv, UScalar.lt_equiv, m, monitor] at gate ⊢ <;>
      split <;> rename_i h <;>
      simp only [h, ↓reduceIte] at gate <;> exact congrArg ok gate
  change transition.2 = (if g = m.asserted then none else
    some (if g then .pause else .resume)) at emitted
  change Valid { m with occupancy := d.val, asserted := g } at next
  have narrow : (UScalar.cast .U8 t.priority).val = s.priority := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have := inp.bound
      change t.priority.val < 256
      omega), inp.priority]
  have link := inp.link i rfl
  have updated : monitor { i with
      occupancy_bytes := i.occupancy_bytes.set t.priority d
      pause_asserted := i.pause_asserted.set t.priority g } t.priority inp.bound =
      { m with occupancy := d.val, asserted := g } := by
    simp only [monitor, Array.set_val_eq, List.getElem_set_self, m]
  let after := { m with occupancy := d.val, asserted := g }
  have spec : change s (monitor i t.priority inp.bound) (movement a) d.val =
      ⟨some after, some ⟨s, movement a, m, after,
        if g = m.asserted then none else some (if g then .pause else .resume)⟩⟩ := by
    rw [← emitted]
    rfl
  have preserved : ∀ x ∈ some after, Valid x := by
    intro x h
    cases Option.some.inj h
    exact next
  dsimp only [m, monitor] at read
  simp only [pfc.threshold.change, index _ inp.bound, spec, bind_ok, lift, write _ inp.bound]
  cases a <;> simp only at read ⊢ <;> rw [read, bind_ok]

  all_goals
    split <;> [skip; split] <;> simp only [bind_ok, uncurry] <;>
      refine ⟨_, _, rfl, congrArg some updated, preserved,
        ⟨i, d, g, rfl, rfl⟩, .some ⟨inp.key, inp.node, inp.queue, link, narrow, rfl, rfl, rfl,
          inp.bytes, rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩

  all_goals simp [Record.request, request, m, monitor, *, signal, inp.flow]
  all_goals grind only

private theorem unchanged {i : Option PfcIngressState} (inp : Input i t s) :
    Output i i t.priority inp.bound (none, none) ⟨selected i t.priority inp.bound, none⟩ :=
  ⟨rfl, inp.valid, rfl, .none, rfl⟩

/-- Removing the served packet decrements only its waiting class.
Underflow reports the originating switch and leaves the ingress untouched. -/
theorem drain_refines {i : Option PfcIngressState} (inp : Input i t s) :
    ∃ status j, pfc.threshold.drain i t = ok (status, j) ∧
      match drain s (selected i t.priority inp.bound) with
      | none => status = .Err (.CounterOverflow t.node) ∧ j = i
      | some u => ∃ actual, status = .Ok actual ∧ Output i j t.priority inp.bound actual u := by
  cases i with
  | none => exact ⟨_, _, rfl, _, rfl, unchanged inp⟩
  | some i =>
    let m := monitor i t.priority inp.bound
    let x := i.xoff_threshold_bytes.val[t.priority.val]'(by simpa using inp.bound)
    let before := i.occupancy_bytes.val[t.priority.val]'(by simpa using inp.bound)
    have disabled : x = 0#u64 ↔ m.xoff = 0 := UScalar.eq_equiv _ _
    simp only [pfc.threshold.drain, index _ inp.bound, bind_ok, lift, selected, Option.map_some,
      drain]
    by_cases off : m.xoff = 0
    · rw [ite_eq_left (disabled.mpr off), ite_eq_left off]
      exact ⟨_, _, rfl, _, rfl, unchanged inp⟩
    rw [ite_eq_right (mt disabled.mp off), ite_eq_right off]
    have checked := U64.checked_sub_bv_spec before t.bytes
    cases sub : U64.checked_sub before t.bytes with
    | none =>
      rw [sub] at checked
      have short : ¬s.bytes ≤ m.occupancy := by
        rw [← inp.bytes]
        exact Nat.not_le_of_gt checked
      rw [ite_eq_right short]
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, _, rfl, rfl, rfl⟩
    | some depth =>
      rw [sub] at checked
      have enough : s.bytes ≤ m.occupancy := inp.bytes ▸ checked.1
      have diff : depth.val = m.occupancy - s.bytes := by rw [← inp.bytes]; exact checked.2.1
      have less : depth.val ≤ m.occupancy := by omega
      have valid : Valid m := inp.valid _ rfl
      obtain ⟨actual, j, run, out⟩ := change_refines inp .Drain depth off
        (Nat.le_trans less (valid.resolve_left off).2.2.1) less
      rw [ite_eq_left enough, ← diff]
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, run, uncurry]
      exact ⟨_, _, rfl, actual, rfl, out⟩

abbrev Decision := core.result.Result QueueAdmissionAction ExecutionError

def policyAction : QueueAdmissionAction → Aqm.Action
  | .Enqueue | .High | .Trim => .enqueue
  | .Mark => .mark
  | .Drop => .drop

/-- PFC is disjoint from the two-queue mode. Its policy can only yield
an ordinary AQM action (or fail). Keep the actual answer in the contract. -/
def raw : Aqm.Action → QueueAdmissionAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

def Ordinary : Decision → Prop
  | .Ok a => a = raw (policyAction a)
  | .Err _ => True

def decision : Decision → Except ExecutionError Aqm.Action
  | .Ok action => .ok (policyAction action)
  | .Err err => .error err

def ArrivalView (i j : Option PfcIngressState) (p : Usize) (h : p.val < 8)
    (status : core.result.Result (Option QueueAdmissionAction × Signals) ExecutionError)
    (expected : Except ExecutionError Arrival) : Prop :=
  match expected with
  | .error err => status = .Err err ∧ j = i
  | .ok result => ∃ choice actual, status = .Ok (choice, actual) ∧
      choice = result.policy.map raw ∧ Output i j p h actual result.update

/-- The queue policy is arbitrary, including rejection and failure. Only a
packet within the PFC byte limit needs a policy call. The callback need not
even terminate in the veto case. -/
theorem arrive_refines {i : Option PfcIngressState} (inp : Input i t s)
    {T : Type} (enqueue : core.ops.function.FnOnce T Unit Decision) (ctx : T) (choice : Decision)
    (ordinary : Ordinary choice) (policy : (selected i t.priority inp.bound).any (fun m => overflow m s.bytes) = false →
      enqueue.call_once ctx () = ok choice) :
    ∃ status j, pfc.threshold.arrive enqueue i t ctx = ok (status, j) ∧
      ArrivalView i j t.priority inp.bound status
        (arrive s (selected i t.priority inp.bound) (decision choice)) := by
  cases i with
  | none =>
    have call := policy rfl
    cases choice <;>
      simp only [pfc.threshold.arrive, call, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · exact ⟨_, _, rfl, _, _, rfl, congrArg some ordinary, unchanged inp⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩
  | some i =>
    let m := monitor i t.priority inp.bound
    let x := i.xoff_threshold_bytes.val[t.priority.val]'(by simpa using inp.bound)
    let before := i.occupancy_bytes.val[t.priority.val]'(by simpa using inp.bound)
    let cap := i.buffer_capacity_bytes.val[t.priority.val]'(by simpa using inp.bound)
    have disabled : x = 0#u64 ↔ m.xoff = 0 := UScalar.eq_equiv _ _
    change overflow m s.bytes = false → _ at policy
    simp only [pfc.threshold.arrive, index _ inp.bound, bind_ok, lift]
    by_cases off : m.xoff = 0
    · have call := policy (by simp [overflow, off])
      rw [ite_eq_left (disabled.mpr off)]
      cases choice <;>
        simp only [call, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      · refine ⟨_, _, rfl, ?_⟩
        simp only [arrive, selected, Option.map_some, Option.any_some, overflow,
          show (monitor i t.priority inp.bound).xoff = 0 from off, bne_self_eq_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, decision, Except.map, true_or]
        exact ⟨_, _, rfl, congrArg some ordinary, unchanged inp⟩
      · refine ⟨_, _, rfl, ?_⟩
        simp [arrive, selected, overflow, show (monitor i t.priority inp.bound).xoff = 0 from off,
          decision, Except.map, ArrivalView]
    rw [ite_eq_right (mt disabled.mp off)]
    have veto (full : m.capacity < m.occupancy + s.bytes) :
        ArrivalView (some i) (some i) t.priority inp.bound (.Ok (none, none, none))
          (arrive s (selected (some i) t.priority inp.bound) (decision choice)) := by
      have stop : (selected (some i) t.priority inp.bound).any (fun m => overflow m s.bytes) =
          true := by
        change overflow m s.bytes = true
        simp [overflow, off, full]
      rw [arrive, ite_eq_left stop]
      exact ⟨_, _, rfl, rfl, unchanged inp⟩
    have checked := U64.checked_add_bv_spec before t.bytes
    cases add : U64.checked_add before t.bytes with
    | none =>
      rw [add] at checked
      have bound : m.capacity ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max cap
      refine ⟨_, _, rfl, veto ?_⟩
      rw [← inp.bytes]
      exact Nat.lt_of_le_of_lt bound checked
    | some depth =>
      rw [add] at checked
      have sum : depth.val = m.occupancy + s.bytes := by rw [← inp.bytes]; exact checked.2.1
      simp only
      by_cases full : depth > cap
      · rw [ite_eq_left full]
        exact ⟨_, _, rfl, veto (by rw [← sum]; exact (UScalar.lt_equiv _ _).mp full)⟩
      rw [ite_eq_right full]
      have room : depth.val ≤ m.capacity := Nat.le_of_not_lt (mt (UScalar.lt_equiv _ _).mpr full)
      have fits : overflow m s.bytes = false := by
        simp [overflow, ← sum, Nat.not_lt_of_ge room]
      have call := policy fits
      have go : (selected (some i) t.priority inp.bound).any (fun m => overflow m s.bytes) ≠
          true := by
        change overflow m s.bytes ≠ true
        simp [fits]
      rw [arrive, ite_eq_right go]
      cases choice with
      | Err err =>
        simp only [call, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        exact ⟨_, _, rfl, rfl, rfl⟩
      | Ok action =>
        obtain ⟨actual, j, run, out⟩ := change_refines inp .Admit depth off room
          (show m.occupancy ≤ depth.val by omega)
        rw [sum] at out
        cases action <;> try contradiction
        all_goals
          simp only [call, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run, uncurry,
            decision, Except.map, selected, Option.map_some, policyAction,
            show (monitor i t.priority inp.bound).xoff ≠ 0 from off, false_or, ↓reduceIte]
        · exact ⟨_, _, rfl, _, _, rfl, rfl, out⟩
        · exact ⟨_, _, rfl, _, _, rfl, rfl, out⟩
        · exact ⟨_, _, rfl, _, _, rfl, rfl, unchanged inp⟩

end PfcControl.Threshold
