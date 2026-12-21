import Proof.Fel.Cache
import Proof.Fel.Pop
import Proof.Fel.Cancel

/-! # Coupling cache updates to the queue operations -/

namespace FelProof

open DaysExecutor

/-- Heap pushes and map changes preserve both caches. -/
def Cache.record (c : Cache) (floor : Option Nat) (e : Event) :=
  if e.kind ≠ .retransmissionTimeout ∧ floor ≠ none ∧ floor.getD 0 < e.key.timeNs
  then c.push (bucket (floor.getD 0) e.key.timeNs) e else c

def Cache.move (c : Cache) (floor : Option Nat) (xs : List Event) :=
  xs.foldl (fun cache e => cache.record floor e) c

variable {q after : Layout} {c : Cache} {p : List Event} {a : Event}

theorem Cached.record (h : Cached c q.later) (fit : a.key.timeNs < 2^64) :
    Cached (c.record q.floor a) (q.put a).later := by
  unfold Cache.record Layout.put
  by_cases timeout : a.kind = .retransmissionTimeout
  · simpa [timeout] using h
  · rw [ite_eq_right timeout]
    by_cases future : q.floor ≠ none ∧ q.base < a.key.timeNs
    · rw [ite_eq_left ⟨timeout, future⟩, ite_eq_left future]
      exact h.push (bucket_range future.2 fit) a fit
    · rw [ite_eq_right (fun cond => future cond.2), ite_eq_right future]
      exact h

theorem Cached.move (h : Cached c q.later) (xs : List Event)
    (fit : ∀ a ∈ xs, a.key.timeNs < 2^64) :
    Cached (c.move q.floor xs) (scatter q xs).later := by
  induction xs generalizing q c with
  | nil => exact h
  | cons a xs ih =>
    have rest := ih (h.record (fit a List.mem_cons_self)) (fun x hx =>
      fit _ (List.mem_cons_of_mem _ hx))
    rw [put_floor] at rest
    exact rest

/-- A promotion starts with a zero word and sixty-four sentinels. -/
theorem cached_promotion (r : Rep q p) (buffer : List Event) (drained : buffer.Perm q.heap) :
    Cached (vacant.move (some 0) buffer) (promote q buffer).later :=
  Cached.move (q := { floor := some 0, timers := q.timers }) cached_empty buffer
    (fun _ he => r.fits _ (r.perm.subset (List.mem_append_left _ (drained.subset he))))

def Cache.addEvent (c : Cache) (q : Layout) (buffer : List Event) (a : Event) :=
  if needsPromotion q a then (vacant.move (some 0) buffer).record (some 0) a
  else c.record q.floor a

theorem Cached.addEvent (h : Cached c q.later) (r : Rep q p)
    (buffer : List Event) (drained : buffer.Perm q.heap) (fit : a.key.timeNs < 2^64)
    (run : add q buffer a = .ok after) :
    Cached (c.addEvent q buffer a) after.later := by
  unfold add at run
  split at run
  · cases run
  · unfold Cache.addEvent
    split at run
    next promoteNow =>
      cases run
      rw [ite_eq_left promoteNow]
      have next := (cached_promotion r buffer drained).record fit
      rw [(promote_rep r ((at_threshold r a).mp promoteNow).1 buffer drained).2] at next
      exact next
    next stay =>
      cases run
      rw [ite_eq_right stay]
      exact h.record fit

theorem Cached.pull (h : Cached c q.later) (s : Shape q) {b t : Nat} (m : First q.later b t) :
    Cached ((c.clear b).move (some t) (bin q.later b)) (FelProof.pull q b t).later := by
  have resetCache : Cached (c.clear b) (reset q b t).later :=
    h.clear (m.at_index s).2.2
  exact resetCache.move _ (fun _ he => (s.future _ ((mem_bin ..).mp he)).2.2.2.1)

def Cache.prepare (c : Cache) (q : Layout) :=
  match q.heap, c.read with
  | [], some (b,t) =>
    if q.timers.head?.any (fun a : Event => decide (a.key.timeNs < t)) then c
    else (c.clear b).move (some t) (bin q.later b)
  | _, _ => c

theorem Cached.prepare (h : Cached c q.later) (s : Shape q) :
    Cached (c.prepare q) (FelProof.prepare q).later := by
  unfold Cache.prepare FelProof.prepare
  rw [h.read]
  cases q.heap with
  | cons => exact h
  | nil =>
    cases low : lowest q.later with
    | none => exact h
    | some pair =>
      obtain ⟨b,t⟩ := pair
      by_cases early : q.timers.head?.any (fun a : Event => decide (a.key.timeNs < t)) = true
      · simpa only [ite_eq_left early] using h
      · simpa only [ite_eq_right early] using h.pull s (lowest_spec low)

theorem choose_later (chosen : choose q = some (a,after)) : after.later = q.later := by
  unfold choose at chosen
  split at chosen
  · cases chosen
  · cases chosen; rfl
  · cases chosen; rfl
  · split at chosen <;> cases chosen <;> rfl

theorem Cached.pop (h : Cached c q.later) (s : Shape q)
    (run : popHot q = .ok (some (a,after))) :
    Cached (c.prepare q) after.later := by
  rw [popHot] at run
  split at run
  · cases run
  next x next chosen =>
    split at run
    · cases run
    · cases run
      rw [choose_later chosen]
      exact h.prepare s

theorem Cached.cancel (h : Cached c q.later) (parent : Event) (timer : ArmedTimer)
    (run : FelProof.cancel q parent timer = some (a,after)) : Cached c after.later := by
  obtain ⟨x, _, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  exact h

end FelProof
