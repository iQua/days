import Proof.Pfc.SwitchWitnessArrival

/-! A concrete successful execution of each role theorem. The
capture compares every parent and child in the three Scalar cuts.
These proofs concern the indicated PFC steps within those cuts. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole PortQueue Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

open EventProof (wire)

def releasing : Threshold.Update :=
  Threshold.change ((winner resume.chosen).1.trigger (wire resume.e false))
    (Threshold.monitor (meter 5#u64 9#u32 1000#u64 2000#u64 true) 3#usize (by decide))
    .drain 1000

def silent : Threshold.Update :=
  ⟨some (Threshold.monitor (meter 7#u64 10#u32 0#u64 0#u64 false) 0#usize (by decide)), none⟩

def Served (c : Service) (b : pfc.egress.Buffer (Slice U64)) (u : Threshold.Update)
    (tx next : U64) : Prop :=
  ∃ b' actual, Started c b b' actual ∧
    actual.1.map Threshold.request = u.record.bind Threshold.Record.request ∧
    Posted c.e c.cursor actual u (.Service c.chosen.packet.id tx tx (.Ok 15#u64))
      (.serve c.chosen.packet.id.val tx.val tx.val 15) (.Ok ()) next ∧
    Active true b'.order.isSome (mask c.holders) ∧
    BufferView Slice.val b' ((trafficOf c.waiting).eraseIdx c.chosen.position.val) next

private theorem run {c : Service} {b : pfc.egress.Buffer (Slice U64)}
    (which : Example c) (pre : BufferView Slice.val b (trafficOf c.waiting) c.cursor)
    (active : Active true b.order.isSome (mask c.holders))
    (u : Threshold.Update) (tx next : U64) (later : c.e.key.time_ns.val < tx.val)
    (move : ∀ h, Threshold.drain ((winner c.chosen).1.trigger (wire c.e false))
      (cell b.ingresses c.chosen.incoming_link c.chosen.priority h) = some u)
    (route : ∀ r ∈ u.record.bind Threshold.Record.request,
      Threshold.Routed channels c.e r (lanes r))
    (fits : ∀ r ∈ u.record.bind Threshold.Record.request,
      (delivery lanes c.e 18#u64 c.cursor r).canIssue (fun _ => false))
    (length : c.cursor.val + (children (wire c.e false) c.cursor.val
      ((u.record.bind Threshold.Record.request).map (delivery lanes c.e 18#u64 c.cursor))
      (.serve c.chosen.packet.id.val tx.val tx.val 15)).length = next.val) :
    Served c b u tx next := by
  obtain ⟨b', actual, applied⟩ := started which pre
  obtain ⟨_, _, _, h, _, _, _, _, _, view⟩ := id applied.2
  have request : actual.1.map Threshold.request = u.record.bind Threshold.Record.request := by
    obtain ⟨_, eq, _, _, ⟨update, drain, step, _⟩, _⟩ := id view
    cases eq
    have same := Option.some.inj (drain.symm.trans (move h))
    subst update
    exact step.output.frame
  obtain ⟨update, status, cursor, drain, post, on, after⟩ :=
    view.effects active tx tx 15#u64 later later (Model.sink_ops Unit) journal
      (by change 0 < Usize.max; scalar_tac) (store vacant) (request.symm ▸ route) 18#u64 empty
      (by change 0 + 3 ≤ Usize.max; scalar_tac)
  have same := Option.some.inj (drain.symm.trans (move h))
  subst update
  obtain ⟨done, seq⟩ := delivered post (by rcases which with rfl | rfl <;> decide) fits
  have n : cursor = next := UScalar.eq_of_val_eq (seq.trans length)
  subst status cursor
  exact ⟨b', actual, applied, request, post, on, after rfl⟩

theorem resumed : Served resume loaded releasing 11000#u64 29#u64 := by
  refine run (.inl rfl) at_resume clear _ _ _ (by decide) ?_ ?_ ?_ rfl
  · intro h
    have observed : lookup loaded.ingresses (some 5#u64) =
        some (meter 5#u64 9#u32 1000#u64 2000#u64 true) := by rfl
    change Threshold.drain _ (cell loaded.ingresses (some 5#u64) 3#usize h) = _
    unfold cell
    rw [observed]
    have high : Threshold.selected (some (meter 5#u64 9#u32 1000#u64 2000#u64 true))
        3#usize h = some ⟨9, 100000, 1000, 3000, 1000, 2000, true⟩ := by rfl
    rw [high]
    unfold Threshold.drain
    simp only [show ¬ (3000 : Nat) = 0 by decide, ↓reduceIte]
    rfl
  · change ∀ r ∈ some (edge false), _
    intro r member
    have eq : edge false = r := Option.some.inj member
    subst r
    exact (routed resumeEvent rfl false).2
  · change ∀ r ∈ some (edge false), _
    intro r member
    have eq : edge false = r := Option.some.inj member
    subst r
    unfold Threshold.Delivery.canIssue
    decide

theorem bypassed : ∃ ks : Keys, ks.isSome ∧ Reserved ks ∧
    Served bypass (blocked ks) silent 13000#u64 35#u64 := by
  obtain ⟨ks, present, wake, pre⟩ := reserved
  have active : Active true (blocked ks).order.isSome (mask held) := by
    exact ⟨fun _ => rfl, by simp [blocked, present]⟩
  refine ⟨ks, present, wake, run (.inr rfl) pre active _ _ _ (by decide) ?_ ?_ ?_ rfl⟩
  · intro h
    have observed : lookup (blocked ks).ingresses (some 7#u64) =
        some (meter 7#u64 10#u32 0#u64 0#u64 false) := by rfl
    change Threshold.drain _ (cell (blocked ks).ingresses (some 7#u64) 0#usize h) = _
    unfold cell
    rw [observed]
    rfl
  · simp [silent]
  · simp [silent]

def Realized (c : Capture) : Prop :=
  c = captured ∧ Paused ∧ Served resume loaded releasing 11000#u64 29#u64 ∧
    ∃ ks : Keys, ks.isSome ∧ Reserved ks ∧ Served bypass (blocked ks) silent 13000#u64 35#u64

theorem applies : Realized captured := ⟨rfl, paused, resumed, bypassed⟩

end PfcControl.Switch.Witness
