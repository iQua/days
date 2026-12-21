import Proof.Fel.Insert
import Proof.Fel.Primitives

/-! # Eager cancellation by timer identity, including multiple carriers -/

namespace FelProof

open DaysExecutor

variable {q : Layout} {p : List Event} {e : Event}

/-- The map view is exactly the timeout projection, in key order. -/
theorem timers_eq (r : Rep q p) :
    q.timers = p.filter (fun a => decide (a.kind = .retransmissionTimeout)) := by
  let isTimer := fun a : Event => decide (a.kind = .retransmissionTimeout)
  have noneHeap : q.heap.filter isTimer = [] := List.filter_eq_nil_iff.mpr fun a ha =>
    fun h => (r.current a ha).1 (of_decide_eq_true h)
  have noneLater : (q.later.map Prod.snd).filter isTimer = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha yes
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (r.future _ hx).2.1 (of_decide_eq_true yes)
  have all : q.timers.filter isTimer = q.timers := List.filter_eq_self.mpr
    fun a ha => decide_eq_true (r.timeout a ha).1
  have pm := r.perm.filter isTimer
  simp only [Layout.contents, List.filter_append, noneHeap, noneLater, all,
    List.nil_append, List.append_nil] at pm
  exact List.Perm.eq_of_pairwise (fun x y hx hy xy yx =>
    key_injective r.valid ((r.timer_mem x).mp hx).1 (List.mem_filter.mp hy).1
      (EventKey.le_antisymm xy yx)) r.timers
    ((List.Pairwise.filter _ r.valid).imp EventKey.lt_implies_le) pm

def lookup (q : Layout) (parent : Event) (timer : ArmedTimer) :=
  q.timers.find? fun a => decide (timer.carries parent.target a)

theorem lookup_eq (r : Rep q p) (parent : Event) (timer : ArmedTimer) :
    lookup q parent timer = cancelledTimer parent (some timer) p := by
  rw [lookup, timers_eq r]
  change _ = p.find? fun a => decide (timer.carries parent.target a)
  rw [← List.head?_filter, ← List.head?_filter, List.filter_filter]
  congr 2
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h, h.2.2.1⟩⟩

theorem lookup_least (r : Rep q p) (parent : Event) (timer : ArmedTimer)
    (found : lookup q parent timer = some e) :
    e ∈ p ∧ timer.carries parent.target e ∧
      ∀ x ∈ p, timer.carries parent.target x → e.key ≤ x.key := by
  have ok : timer.carries parent.target e := by
    have pass := List.find?_some found
    exact of_decide_eq_true pass
  rw [lookup_eq r] at found
  exact ⟨(cancelledTimer_spec found).1, ok, fun _ hx h => cancelledTimer_least r.valid found hx h⟩

def removeTimer (q : Layout) (a : Event) := { q with timers := q.timers.erase a }

theorem remove_rep (r : Rep q p) (h : e ∈ q.timers) :
    Rep (removeTimer q e) (p.erase e) ∧ e.key ∉ (p.erase e).map Event.key := by
  obtain ⟨valid, gone⟩ := erase_key r.valid ((r.timer_mem _).mp h).1
  have sub : (q.timers.erase e).Sublist q.timers := List.erase_sublist ..
  have pm : q.contents.Perm (e :: (removeTimer q e).contents) :=
    (((List.perm_cons_erase h).append_right _).append_left q.heap).trans List.perm_middle
  have pp := List.perm_cons_erase ((r.timer_mem _).mp h).1
  exact ⟨⟨⟨r.heap, r.timers.sublist sub, r.current, fun x hx => r.timeout x (sub.subset hx),
    r.future⟩, valid, (pm.symm.trans (r.perm.trans pp)).cons_inv,
    fun x hx => r.fits x ((List.erase_sublist ..).subset hx), r.small⟩, gone⟩

def cancel (q : Layout) (parent : Event) (timer : ArmedTimer) : Option (Event × Layout) :=
  (lookup q parent timer).map fun a => (a, removeTimer q a)

theorem cancel_refines (r : Rep q p) (parent : Event) (timer : ArmedTimer) :
    match cancel q parent timer, FelSpec.cancel parent timer p with
    | none, none => ∀ x ∈ p, ¬timer.carries parent.target x
    | some (a, after), some (b, rest) => a = b ∧ Rep after rest ∧ a.key ∉ rest.map Event.key
    | _, _ => False := by
  rw [cancel, FelSpec.cancel, ← lookup_eq r]
  cases h : lookup q parent timer with
  | none =>
    rw [lookup_eq r] at h
    change p.find? (fun a => decide (timer.carries parent.target a)) = none at h
    exact fun x hx yes => (List.find?_eq_none.mp h x hx) (decide_eq_true yes)
  | some a =>
    exact ⟨rfl, remove_rep r (List.mem_of_find?_eq_some h)⟩

section Rust

open Aeneas Aeneas.Std Result RustTime EventProof

/-- A range scan in map order. An element outside the bounds has no match.
    Both bounds, the comparisons and the identity test use the extraction. -/
def scan (s : scalar.SupersededTimer) :
    List Recorded → Result (Option DaysExecutor.Event)
  | [] => ok none
  | a :: tail => do
    let yes ← inRange s a.event
    if yes then ok (some a.wire) else scan s tail

theorem scan_refines (s : scalar.SupersededTimer) (timer : ArmedTimer)
    (payload : timer.token.payload = s.payload.val)
    (deadline : timer.deadlineNs = s.deadline_ns.val)
    (xs : List Recorded) :
    scan s xs = ok ((xs.map Recorded.wire).find? fun a => decide (timer.carries s.target.val a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [scan, timer_carrier _ _ a.marked timer payload deadline]
    simp only [bind_ok, List.map_cons, List.find?_cons, Recorded.wire, ih]
    cases decide (timer.carries s.target.val (wire a.event a.marked)) <;> rfl

theorem scan_cancelledTimer (r : Rep q p) (s : scalar.SupersededTimer)
    (parent : DaysExecutor.Event) (timer : ArmedTimer) (xs : List Recorded)
    (entries : xs.map Recorded.wire = q.timers) (target : parent.target = s.target.val)
    (payload : timer.token.payload = s.payload.val) (deadline : timer.deadlineNs = s.deadline_ns.val) :
    scan s xs = ok (cancelledTimer parent (some timer) p) := by
  rw [scan_refines s timer payload deadline, entries, ← lookup_eq r, lookup, target]

end Rust
end FelProof
