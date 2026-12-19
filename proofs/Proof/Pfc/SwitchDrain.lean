import Proof.Pfc.SwitchRemove

/-! The selected packet, possibly distinct from the wake token, is a
physical waiter. It cannot overdraw either the queue or its monitor. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole
open LeanGuard.Days.Semantics

variable {K : Type} {contents : K → List U64} {b : pfc.egress.Buffer K}
  {ms : Meters} {q : List Traffic} {cursor : U64} {m : Pfc.PauseMask}
  {indexed : Bool} {s : PfcSelection} {e : Event}

theorem Pick.funded (pick : Pick indexed m q s) (health : Healthy ms q)
    (h : s.priority.val < 8) (e : Event) :
    ∃ u, Threshold.drain ((winner s).1.trigger (EventProof.wire e false))
      (cell ms s.incoming_link s.priority h) = some u := by
  cases read : cell ms s.incoming_link s.priority h with
  | none => exact ⟨_, rfl⟩
  | some old =>
    simp only [Threshold.drain]
    split
    · exact ⟨_, rfl⟩
    rename_i on
    cases incoming : s.incoming_link with
    | none =>
      rw [incoming] at read
      cases entry : lookup ms none with
      | none => simp [cell, Threshold.selected, entry] at read
      | some i => cases (lookup_link (x := i) entry).2
    | some link =>
      have source : (winner s).1.incoming = some link.val := by
        simp [winner, chosen, incoming]
      have balance := (Delta.erase pick.payload.1).contains source
      rw [incoming] at read
      have enough : (winner s).1.bytes ≤ old.occupancy := by
        rw [(health link s.priority h old read).2 on]
        exact balance.2
      exact ⟨_, ite_eq_left enough⟩

theorem Pick.total (pick : Pick indexed m q s) (pre : BufferView contents b q cursor) :
    ∃ bytes, U64.checked_sub b.bytes s.packet.size_bytes = some bytes ∧
      bytes.val = depth (q.eraseIdx s.position.val) := by
  have balance : depth (q.eraseIdx s.position.val) + s.packet.size_bytes.val = b.bytes.val := by
    rw [pre.total]
    exact (Delta.erase pick.payload.1).total
  have sub := U64.checked_sub_bv_spec b.bytes s.packet.size_bytes
  cases op : U64.checked_sub b.bytes s.packet.size_bytes with
  | none =>
    rw [op] at sub
    have under : b.bytes.val < s.packet.size_bytes.val := sub
    omega
  | some bytes =>
    rw [op] at sub
    exact ⟨bytes, rfl, by rw [sub.2.1]; omega⟩

def Drained (ms ms' : Meters) (e : Event) (q : List Traffic) (s : PfcSelection)
    (h : s.priority.val < 8) (actual : Threshold.Signals) : Prop :=
  let x := (winner s).1
  let t := x.trigger (EventProof.wire e false)
  let before := cell ms s.incoming_link s.priority h
  ∃ u, Threshold.drain t before = some u ∧
    Pressure ms ms' s.incoming_link s.priority h actual u ∧
    Threshold.Edges t before u ∧ Threshold.Checked actual ∧
    Healthy ms' (q.eraseIdx s.position.val)

theorem drain_refines (good : Healthy ms q) (pick : Pick indexed m q s)
    (h : s.priority.val < 8) (phase : e.key.phase.val = 2) (positive : 0 < s.packet.size_bytes.val) :
    ∃ actual i back, pfc.egress.monitor ms s.incoming_link =
        ok (lookup ms s.incoming_link, back) ∧
      pfc.threshold.drain (lookup ms s.incoming_link) (trigger e s.packet s.priority) =
        ok (.Ok actual, i) ∧ Drained ms (back i) e q s h actual := by
  obtain ⟨back, read, _, write⟩ := monitor_refines ms s.incoming_link
  have input := trigger_input good e s.packet s.incoming_link s.priority h
  obtain ⟨u, spec⟩ := pick.funded good h e
  obtain ⟨status, i, call, result⟩ := Threshold.drain_refines input
  change (match Threshold.drain ((winner s).1.trigger (EventProof.wire e false))
            (cell ms s.incoming_link s.priority h) with
    | none => status = .Err (.CounterOverflow e.target) ∧ i = lookup ms s.incoming_link
    | some v => ∃ actual, status = .Ok actual ∧
        Threshold.Output (lookup ms s.incoming_link) i s.priority h actual v) at result
  rw [spec] at result
  obtain ⟨actual, rfl, out⟩ := result
  have update := Pressure.of_write (ms' := back i) (write i) out
  exact ⟨actual, i, back, read, call, u, spec, update, Threshold.drain_edges spec,
    Threshold.drain_checked input positive phase spec out,
    update.preserve good (Delta.erase pick.payload.1) rfl rfl (drain_charge spec)⟩

end PfcControl.Switch
