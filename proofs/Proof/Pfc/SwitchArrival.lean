import Proof.Pfc.SwitchCharge

/-! The arriving descriptor determines both the threshold trigger and
the class for immediate service. A veto has no policy call premise. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole Reception Storage
open LeanGuard.Days.Semantics

variable {K C T : Type} {lanes : pfc.order.Lane K} {contents : K → List U64}
  {ctrl : pfc.reception.Controllers C} {sets : Sets C} {m : Pfc.PauseMask}
  {b : pfc.egress.Buffer K} {q : List Traffic} {cursor : U64} {p : Usize}
  {x : Traffic} {e : Event} {a : Threshold.Arrival} {h : p.val < 8}
  {answer : Threshold.Decision} {l : Option LinkId} {signals : Threshold.Signals}
  {hop : Hop} {v : Packet} {policy : Policy T} {ctx : T}

theorem Placement.balance {indexed kept : Bool} {q' : List Traffic}
    (place : Placement indexed kept q q' x) : Delta q q' x (if kept then x.bytes else 0) 0 := by
  cases kept
  · change q' = q at place
    exact place.symm ▸ Delta.same q x
  · exact Delta.insert (show q'.Perm (x :: q) ∧ _ from place).1

/-- On any successful queue insertion, policy supplies a placement.
Every such placement gives the correct total and per-ingress bytes,
including zero charge on either kind of drop. -/
theorem Charged.preserve {link : Option LinkId} {busy : Option PayloadId}
    {pending : Bool} {drops : U64} {out : pfc.egress.Admission}
    {b' : pfc.egress.Buffer K} {ready : Bool} {drops' : U64}
    (pre : BufferView contents b q cursor) (source : x.incoming = l.map UScalar.val)
    (priority : x.priority = p.val)
    (move : Threshold.arrive (x.trigger (EventProof.wire e false)) (cell b.ingresses l p h)
      (Threshold.decision answer) = .ok a)
    (pressure : Pressure b.ingresses b'.ingresses l p h signals a.update)
    (paid : Charged contents b cursor q x a
      (account (port m q busy pending cursor) link.isSome x a b.bytes.val drops.val)
      signals e.target drops (.Ok out, b', ready, drops')) :
    ∀ q', Placement b.order.isSome out.kept q q' x → BufferView contents b' q' cursor := by
  obtain ⟨_, paid⟩ := paid
  split at paid
  · obtain ⟨raw, eq, bill⟩ := paid
    cases eq
    intro q' place
    rw [bill.kept] at place
    have balance : Delta q q' x (if admitted a then x.bytes else 0) 0 := place.balance
    refine ⟨?_, pressure.preserve pre.health balance source priority (arrival_charge move),
      bill.order q' place⟩
    rw [bill.charged, account, pre.total]
    have total := balance.total
    cases keep : admitted a <;> simp [keep] at total ⊢ <;> exact total.symm
  · cases paid.1

def AdmissionView (contents : K → List U64) (b : pfc.egress.Buffer K)
    (cursor : U64) (q : List Traffic) (m : Pfc.PauseMask)
    (link busy : Option U64) (pending : Bool) (drops : U64)
    (e : Event) (l : Option LinkId) (p : Usize) (h : p.val < 8)
    (x : Traffic) (answer : Threshold.Decision) (result : ArrivalResult K) : Prop :=
  let before := cell b.ingresses l p h
  let s := x.trigger (EventProof.wire e false)
  match Threshold.arrive s before (Threshold.decision answer) with
  | .error err => result = (.Err err, b, pending, drops)
  | .ok a =>
    let bill := account (port m q busy pending cursor) link.isSome x a b.bytes.val drops.val
    ∃ signals, Pressure b.ingresses result.2.1.ingresses l p h signals a.update ∧
      Threshold.Edges s before a.update ∧ Threshold.Checked signals ∧
      Charged contents b cursor q x a bill signals e.target drops result ∧
      ∀ out, result.1 = .Ok out →
        ∀ q', Placement b.order.isSome out.kept q q' x → BufferView contents result.2.1 q' cursor

theorem arrive_refines (pre : BufferView contents b q cursor)
    (counts : Counts ctrl sets m) (rings : Rings lanes contents) (room : Space q)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (phase : e.key.phase.val = 0) (id : e.payload = v.2.id) (positive : 0 < v.2.size_bytes.val)
    (classes : v.1.priority.val < 8 ∧ v.1.feedback_priority.val < 8)
    (resolved : l = hop v.1 v.2.kind) (answer : Threshold.Decision)
    (ordinary : Threshold.Ordinary answer)
    (action : ∀ p h, p.val = (traffic hop v).priority →
      (cell b.ingresses l p h).any (fun s => Threshold.overflow s v.2.size_bytes.val) = false →
        policy.call_once ctx () = ok answer) :
    ∃ p h result, p.val = (traffic hop v).priority ∧
      pfc.egress.arrive lanes ctrl policy e 0#u64 v.2 v.1 l b ⟨some sets, link, busy⟩
        pending drops ctx = ok result ∧
      AdmissionView contents b cursor q m link busy pending drops e l p h (traffic hop v)
        answer result := by
  obtain ⟨c, cls, classEq, _⟩ := Admission.packet_priority_refines v.1 v.2.kind
  let p := core.convert.num.FromUsizeU8.from c
  have eq : p.val = (traffic hop v).priority := (core.convert.num.FromUsizeU8.from_val_eq c).trans classEq
  have h : p.val < 8 := eq ▸ priority_lt v classes
  have source : (traffic hop v).incoming = l.map UScalar.val := by rw [resolved]; rfl
  have input : Threshold.Input (lookup b.ingresses l) (trigger e v.2 p)
      ((traffic hop v).trigger (EventProof.wire e false)) := by
    rw [Traffic.trigger, source, ← eq]
    exact trigger_input pre.health e v.2 l p h
  obtain ⟨status, i, step, view⟩ :=
    Threshold.arrive_refines input policy ctx answer ordinary (action p h eq)
  let s := (traffic hop v).trigger (EventProof.wire e false)
  change Threshold.ArrivalView _ i p h status
    (Threshold.arrive s (cell b.ingresses l p h) (Threshold.decision answer)) at view
  unfold Threshold.ArrivalView at view
  cases move : Threshold.arrive s (cell b.ingresses l p h) (Threshold.decision answer) with
  | error err =>
    rw [move] at view
    obtain ⟨rfl, rfl⟩ := view
    obtain ⟨back, read, same, _⟩ := monitor_refines b.ingresses l
    have command : pfc.egress.trigger e 0#u64 v.2 p = ok (trigger e v.2 p) := rfl
    dsimp only [p] at command step
    refine ⟨p, h, (.Err err, b, pending, drops), eq, ?_, ?_⟩
    · simp only [pfc.egress.arrive, core.option.Option.is_some, Option.isSome_some, ite_true,
        cls, lift, bind_ok, uncurry, read, command, step, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, same]
    · dsimp only [s] at move
      simp only [AdmissionView, move]
  | ok a =>
    rw [move] at view
    obtain ⟨choice, signals, rfl, choiceEq, output⟩ := view
    obtain ⟨result, run, changed, billed⟩ := charge_refines counts link busy pending drops
      rings pre.order room v.2 v.1 l (x := traffic hop v) (congrArg UScalar.val id) rfl
      cls rfl h eq.symm step choiceEq output
    refine ⟨p, h, result, eq, run, ?_⟩
    dsimp only [s] at move
    simp only [AdmissionView, move]
    refine ⟨signals, changed, Threshold.arrival_edges move,
      Threshold.arrival_checked input _ positive phase move output, billed, ?_⟩
    obtain ⟨status, b', ready, dropped⟩ := result
    intro out success
    change status = .Ok out at success
    subst status
    exact Charged.preserve pre source eq.symm move changed billed

end PfcControl.Switch
