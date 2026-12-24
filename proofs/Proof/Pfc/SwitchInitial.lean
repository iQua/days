import Proof.Pfc.AdmissionRefinement
import Proof.Pfc.SwitchPressure

/-! A successfully checked ingress starts with the exact physical
account. Waiting slices can split anywhere, including inside a class. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image SwitchRole PortQueue

/-- Projection of the read-only packet, flow and incoming-hop lookups
used by image validation. A descriptor on another link yields no entry. -/
def onLink (hop : Hop) (link : LinkId) (x : Packet) : Option Packet :=
  if hop x.1 x.2.kind = some link then some x else none

theorem waiting_at {hop : Hop} {xs : Packets} {link : LinkId}
    {inventory : Admission.Inventory}
    (read : ∀ x ∈ xs, inventory x.2.id = onLink hop link x) (p : Nat) :
    Admission.waitingBytes ((xs.map fun x => x.2.id).filterMap
      (Admission.waitingFrame inventory)) p = waitingBytes (xs.map (traffic hop)) link.val p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun y hy => read y (by simp [hy]))
    have hit := read x (by simp)
    unfold Admission.waitingBytes waitingBytes at *
    rw [List.map_cons, List.filterMap_cons, List.map_cons, Admission.waitingFrame, hit, onLink]
    by_cases same : hop x.1 x.2.kind = some link
    · rw [ite_eq_left same]
      by_cases classEq : Admission.packetClass x.1 x.2.kind = p <;>
        simp [traffic, same, classEq, Admission.waitingFrame] at rest ⊢ <;> exact rest
    · have ne : (hop x.1 x.2.kind).map UScalar.val ≠ some link.val := by
        intro equal
        cases src : hop x.1 x.2.kind with
        | none => rw [src] at equal; contradiction
        | some other =>
          rw [src] at equal
          exact same (src.trans (congrArg some (UScalar.eq_of_val_eq (Option.some.inj equal))))
      rw [ite_eq_right same]
      simp only [Option.map_none, List.filter_cons, traffic, beq_eq_false_iff_ne.mpr ne,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact rest

/-- Each table element passed the actual ingress validator using the
two physical slices, the packet lookups for this owner and its channel. -/
def CheckedIngress {T : Type} (read : Admission.PacketRead T) (ctx : T)
    (i : PfcIngressState) (xs : Packets) (hop : Hop) : Prop :=
  ∃ (controlled reverse : LinkDescriptor) (delay : U64) (reachable : Admission.Counters)
    (left right : Slice PayloadId) (inventory : Admission.Inventory),
    left.val ++ right.val = xs.map (fun x => x.2.id) ∧
    reverse.delay_ns 64#u64 = ok (.Ok delay) ∧
    (∀ x ∈ xs, read.call ctx x.2.id = ok (inventory x.2.id) ∧
      inventory x.2.id = onLink hop i.controlled_link x) ∧
    RustTime.validate.pfc.validate_ingress read i controlled delay reachable
      (left, right) ctx = ok (.Ok ())

theorem healthy_of_checked {ms : Meters} {xs : Packets} {hop : Hop}
    {T : Type} {read : Admission.PacketRead T}
    (classes : ∀ x ∈ xs, x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8)
    (checked : ∀ i ∈ ms.val, ∃ ctx, CheckedIngress read ctx i xs hop) :
    Healthy ms (xs.map (traffic hop)) := by
  intro link p bound m mem
  cases lookupEq : lookup ms (some link) with
  | none => simp [cell, lookupEq, Threshold.selected] at mem
  | some i =>
    obtain ⟨present, same⟩ := lookup_link (x := i) lookupEq
    obtain rfl := Option.some.inj same
    obtain ⟨ctx, controlled, reverse, delay, reachable, left, right, inv,
      ids, time, reads, run⟩ := checked i present
    have resolved : ∀ id ∈ left.val ++ right.val, Admission.Resolved read ctx inv id := by
      rw [ids]
      intro id hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      refine ⟨(reads x hx).1, fun f d eq => ?_⟩
      rw [(reads x hx).2, onLink] at eq
      split at eq
      · obtain rfl := Option.some.inj eq
        exact classes _ hx
      contradiction
    have eq : Threshold.monitor i p bound = m := by
      simpa [cell, lookupEq, Threshold.selected] using mem
    subst m
    obtain ⟨valid, priority, _⟩ :=
      Admission.accepted_priority controlled reverse delay reachable time resolved run p bound
    refine ⟨valid, fun on => ?_⟩
    rw [ids, waiting_at (fun x h => (reads x h).2), Admission.validPriority,
      ite_eq_right on] at priority
    exact (of_decide_eq_true priority).1

end PfcControl.Switch
