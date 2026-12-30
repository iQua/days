import Proof.Pfc.SwitchQueue

/-! Arrival policy, controller gating and finite counters. The first
failure leaves the already completed part of the operation visible. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole Reception Storage
open LeanGuard.Days.Semantics

abbrev ArrivalResult (K : Type) :=
  core.result.Result pfc.egress.Admission ExecutionError × pfc.egress.Buffer K × Bool × U64

/-- A completed insertion into a FIFO appends at the back. With no
index, policy may place the packet anywhere in the physical order. -/
def Placement (indexed kept : Bool) (q q' : List Traffic) (x : Traffic) : Prop :=
  if kept then q'.Perm (x :: q) ∧ (indexed → q' = q ++ [x]) else q' = q

structure Billed {K : Type} (contents : K → List U64) (b : pfc.egress.Buffer K)
    (cursor : U64) (q : List Traffic) (x : Traffic) (a : Threshold.Arrival)
    (bill : Charge) (actual : Threshold.Signals)
    (out : pfc.egress.Admission) (b' : pfc.egress.Buffer K) (drops : U64) : Prop where
  choice : out.choice = a.policy.map Threshold.raw
  kept : out.kept = bill.kept
  mark : out.mark = bill.mark
  token : out.token.map UScalar.val = bill.token
  signals : out.update = actual
  charged : b'.bytes.val = bill.bytes
  dropped : drops.val = bill.dropped
  indexed : b'.order.isSome = b.order.isSome
  order : ∀ q', Placement b.order.isSome bill.kept q q' x → IndexAt contents b'.order q' cursor

def Charged {K : Type} (contents : K → List U64) (b : pfc.egress.Buffer K)
    (cursor : U64) (q : List Traffic) (x : Traffic) (a : Threshold.Arrival)
    (bill : Charge) (actual : Threshold.Signals) (node : NodeId) (drops : U64)
    (result : ArrivalResult K) : Prop :=
  let (status, b', ready, drops') := result
  ready = bill.ready ∧
    if bill.bytes ≤ maxWord ∧ bill.dropped ≤ maxWord then
      ∃ out, status = .Ok out ∧ Billed contents b cursor q x a bill actual out b' drops'
    else status = .Err (.CounterOverflow node) ∧ b'.bytes = b.bytes ∧
      b'.order = b.order ∧ drops' = drops

variable {K C : Type} {lanes : pfc.order.Lane K} {contents : K → List U64}
  {ctrl : pfc.reception.Controllers C} {sets : Sets C} {m : Pfc.PauseMask}
  {b : pfc.egress.Buffer K} {q : List Traffic} {cursor : U64} {p : Usize}
  {x : Traffic} {e : Event} {a : Threshold.Arrival}

/-- The token test short circuits at the first failed condition. -/
theorem reserve_refines (counts : Counts ctrl sets m)
    (h : p.val < 8) (id : e.payload.val = x.payload) (priority : x.priority = p.val)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool)
    (cursor : U64) (q : List Traffic) (kept : admitted a = true) :
    let token := arrival (port m q busy pending cursor) link.isSome x a
    ∃ next raw, (if link.isSome then
        if busy.isNone then
          if pending then ok (e, pending, none) else do
            let free ← pfc.order.open ctrl (some sets) p
            if free then ok (e, true, some e.payload) else ok (e, pending, none)
        else ok (e, pending, none)
      else ok (e, pending, none)) = ok (e, next, raw) ∧
      raw.map UScalar.val = token ∧ next = (pending || token.isSome) := by
  have check := open_refines counts p h
  simp only [arrival, port, priority, kept, ← id, check, bind_ok, Option.isNone_map]
  cases link.isSome <;> cases busy.isNone <;> cases pending <;>
    cases Pfc.eligible m p.val <;> exact ⟨_, _, rfl, rfl, rfl⟩

theorem flags (choice : Option QueueAdmissionAction)
    : choice = a.policy.map Threshold.raw →
    (match choice with
    | none => ok (none, false, false)
    | some action => do
      let (keep, mark) ← match action with
        | .Enqueue => ok (true, false)
        | .Mark => ok (true, true)
        | .Drop => ok (false, false)
        | .High => ok (true, false)
        | .Trim => ok (true, false)
      ok (choice, keep, mark)) =
      ok (choice, admitted a, decide (a.policy = some .mark)) := by
  intro view
  rw [view, admitted]
  rcases a.policy with _ | (_ | _ | _) <;> simp [Threshold.raw]

private theorem ordinary_choice (choice : Option QueueAdmissionAction)
    : choice = a.policy.map Threshold.raw →
    (match choice with
    | none => ok (none, false)
    | some action => do
      let high ← match action with
        | .Enqueue => ok false
        | .Mark => ok false
        | .Drop => ok false
        | .High => ok true
        | .Trim => ok true
      ok (choice, high)) = ok (choice, false) := by
  intro view
  rw [view]
  rcases a.policy with _ | (_ | _ | _) <;> simp [Threshold.raw]

abbrev Policy (T : Type) := core.ops.function.FnOnce T Unit Threshold.Decision

variable {T : Type} {policy : Policy T} {ctx : T}

/-- The exact policy answer is visible for ECN logging. The update of
the selected ingress is already in force at either counter operation. -/
theorem charge_refines (counts : Counts ctrl sets m)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (rings : Rings lanes contents) (order : IndexAt contents b.order q cursor)
    (room : Space q) (packet : PacketDescriptor) (flow : FlowDescriptor) (l : Option LinkId)
    (id : e.payload.val = x.payload) (size : x.bytes = packet.size_bytes.val)
    {c : U8} (cls : flow.packet_priority packet.kind = ok c)
    (cast : core.convert.num.FromUsizeU8.from c = p) (h : p.val < 8)
    (priority : x.priority = p.val) {i : Option PfcIngressState}
    {choice : Option QueueAdmissionAction} {signals : Threshold.Signals}
    (threshold : pfc.threshold.arrive policy (lookup b.ingresses l)
      (trigger e packet p) ctx = ok (.Ok (choice, signals), i))
    (view : choice = a.policy.map Threshold.raw)
    (output : Threshold.Output (lookup b.ingresses l) i p h signals a.update) :
    let bill := account (port m q busy pending cursor) link.isSome x a b.bytes.val drops.val
    ∃ result, pfc.egress.arrive lanes ctrl policy e 0#u64 packet flow l b
      ⟨some sets, link, busy⟩ pending drops ctx = ok result ∧
      Pressure b.ingresses result.2.1.ingresses l p h signals a.update ∧
      Charged contents b cursor q x a bill signals e.target drops result := by
  obtain ⟨back, read, _, write⟩ := monitor_refines b.ingresses l
  have pressure := Pressure.of_write (ms' := back i) (write i) output
  have command : pfc.egress.trigger e 0#u64 packet p = ok (trigger e packet p) := rfl
  have flag := flags choice view
  simp only [pfc.egress.arrive, core.option.Option.is_some, Option.isSome_some, ite_true,
    cls, lift, cast, bind_ok, uncurry, read, command, threshold,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]
  conv =>
    enter [1, result, 1, 1, 1]
    tactic => exact flag
  simp only [bind_ok, uncurry]
  cases keep : admitted a
  case false =>
    have checked := U64.checked_add_bv_spec drops 1#u64
    have bounded : b.bytes.val ≤ maxWord := U64.le_max _
    have one : (1#u64).val = 1 := rfl
    rw [one] at checked
    cases add : U64.checked_add drops 1#u64 with
    | none =>
      rw [add, U64.max_eq] at checked
      have full : ¬drops.val + 1 ≤ maxWord := Nat.not_le_of_gt checked
      simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.ok_or, bind_ok,
        bind_tc_ok, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨_, rfl, pressure, ?_⟩
      simp [Charged, account, arrival, port, keep, full]
    | some d =>
      rw [add, U64.max_eq] at checked
      have fits : drops.val + 1 ≤ maxWord := checked.1
      simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.ok_or, bind_ok]
      refine ⟨_, rfl, pressure, ?_⟩
      simp only [Charged, account, arrival, keep, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        port, Option.isSome_none, Bool.or_false, and_self, fits, bounded]
      refine ⟨trivial, _, rfl, view, rfl, rfl, rfl, rfl, rfl, checked.2.1, rfl, ?_⟩
      intro q' place
      change q' = q at place
      exact place.symm ▸ order
  case true =>
    obtain ⟨next, raw, gate, rawEq, nextEq⟩ :=
      reserve_refines counts h id priority link busy pending cursor q keep
    simp only [↓reduceIte, gate, bind_ok, uncurry]
    conv =>
      enter [1, result, 1, 1, 1]
      tactic => exact ordinary_choice choice view
    simp only [bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]
    have checked := U64.checked_add_bv_spec b.bytes packet.size_bytes
    have bounded : drops.val ≤ maxWord := U64.le_max _
    cases add : U64.checked_add b.bytes packet.size_bytes with
    | none =>
      rw [add, U64.max_eq] at checked
      have full : ¬b.bytes.val + x.bytes ≤ maxWord := by
        rw [size]; exact Nat.not_le_of_gt checked
      simp only [core.option.Option.ok_or, bind_ok,
        bind_tc_ok, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨_, rfl, pressure, nextEq, ?_⟩
      simp [account, keep, full]
    | some n =>
      rw [add, U64.max_eq] at checked
      have fits : b.bytes.val + x.bytes ≤ maxWord := by rw [size]; exact checked.1
      have total : n.val = b.bytes.val + x.bytes := by rw [size]; exact checked.2.1
      obtain ⟨after, addOrder, newOrder⟩ := order.push rings room h priority
      simp only [core.option.Option.ok_or, bind_ok]
      cases old : b.order with
      | none =>
        have absent : after = none := by simpa [old] using addOrder
        refine ⟨_, rfl, pressure, nextEq, ?_⟩
        simp only [account, keep, fits, bounded, and_self, ↓reduceIte]
        exact ⟨_, rfl, view, rfl, rfl, rawEq, rfl, total, rfl, by rw [old],
          fun _ _ _ ho => by cases ho⟩
      | some o =>
        rw [old] at addOrder
        obtain ⟨o', push, rfl, _⟩ := addOrder
        simp only [push, bind_ok]
        refine ⟨_, rfl, pressure, nextEq, ?_⟩
        simp only [account, keep, fits, bounded, and_self, ↓reduceIte]
        refine ⟨_, rfl, view, rfl, rfl, rawEq, rfl, total, rfl, by rw [old]; rfl, ?_⟩
        intro q' place
        rw [old] at place
        have eq := (show q'.Perm (x :: q) ∧ (true = true → q' = q ++ [x]) from place).2 rfl
        exact eq.symm ▸ newOrder

end PfcControl.Switch
