import Proof.Pfc.HostWakePending
import Proof.Pfc.ValidatedRaces

/-! Disjoint accounting follows from the pending bit. No matching
of RESUMEs to competing PAUSEs is required as an input. -/

namespace PfcControl.HostWake

open Validated

/-- Any subset of unsuccessful ready events, including the whole
set. Each position in the delivery list is visited exactly once. -/
inductive Tally : List Item → Nat → Prop
  | done : Tally [] 0
  | skip {a : Item} {xs : List Item} {n : Nat} (tail : Tally xs n) : Tally (a :: xs) n
  | miss {a : Item} {xs : List Item} {n : Nat} (loss : Missed a xs) (tail : Tally xs n) :
      Tally (a :: xs) (n + 1)

/-- Mark every recorded empty selection, keyed by its issuing control.
The local service evidence suffices to tally the entire log. -/
theorem Tally.of_log (xs : List Item) (marked : Item → Bool)
    (selection : ∀ front x tail, xs = front ++ x :: tail → marked x → Missed x tail) :
    Tally xs (xs.filter marked).length := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    have rest := ih fun front a tail h => selection (x :: front) a tail (congrArg (x :: ·) h)
    rw [List.filter_cons]
    split
    · rename_i failed
      exact .miss (selection [] _ _ rfl failed) rest
    · exact .skip rest

structure Schedule (route : Nat → Lane) (size : Nat) (xs : List Item) : Prop where
  order : xs.Pairwise Earlier
  valid : ∀ x ∈ xs, Sent (route x.lane) x
  slot : ∀ x ∈ xs, x.lane < size

def importedResume (a : Item) : Bool := a.parent.isNone && !a.frame.header.pause
def racer (i : Nat) (a : Item) : Bool := a.lane == i && !importedResume a

/-- Each race consumes the release and a PAUSE in its outstanding
interval. Recursion on the remaining suffix makes reusing either
occurrence impossible, even when lane numbers repeat. -/
inductive Matching : List Item → Nat → List (Nat × Nat) → Prop
  | empty (xs : List Item) : Matching xs 0 []
  | skip {a xs k ps} (rest : Matching xs k ps) : Matching (a :: xs) k ps
  | imported {a xs k ps} (loss : Missed a xs) (old : importedResume a)
      (rest : Matching xs k ps) : Matching (a :: xs) (k + 1) ps
  | race {a b : Item} {middle xs k ps} (loss : Missed a (middle ++ xs))
      (fresh : a.parent ≠ none) (during : b ∈ middle)
      (pending : ∀ x ∈ middle, x.input.ready = true)
      (pause : b.frame.header.pause) (same : a.frame.now = b.frame.now) (ne : a.lane ≠ b.lane)
      (rest : Matching xs k ps) :
      Matching (a :: (middle ++ xs)) k ((a.lane, b.lane) :: ps)

/-- Lane counts charge occurrences, even when several pairs have the
same lane numbers. Imported releases are accounted for separately. -/
def Paid (size : Nat) (xs : List Item) (n : Nat) : Prop :=
  ∃ k : Nat, ∃ pairs : List (Nat × Nat),
    Matching xs k pairs ∧ n = k + pairs.length ∧ k ≤ (xs.filter importedResume).length ∧
      (∀ e ∈ pairs, e.1 < size ∧ e.2 < size ∧ e.1 ≠ e.2) ∧
      ∀ i, (pairs.filter (usesLane i)).length ≤ (xs.filter (racer i)).length

variable {a b : Item} {xs middle : List Item} {n size : Nat} {route : Nat → Lane}

private theorem Schedule.tail (s : Schedule route size (a :: xs)) : Schedule route size xs :=
  ⟨(List.pairwise_cons.mp s.order).2, fun x h => s.valid x (.tail _ h),
    fun x h => s.slot x (.tail _ h)⟩

private theorem extend {p : Item → Bool} (le : n ≤ (xs.filter p).length) :
    n ≤ ((a :: xs).filter p).length := by
  rw [List.filter_cons]
  split
  · rw [List.length_cons]
    omega
  · exact le

private theorem Paid.cons (used : Paid size xs n) (loss : Missed a xs)
    (old : importedResume a = true) :
    Paid size (a :: xs) (n + 1) := by
  obtain ⟨k, ps, witness, exactCount, limit, endpoints, distinct⟩ := used
  refine ⟨k + 1, ps, .imported loss old witness, by omega, ?_, endpoints,
    fun i => extend (distinct i)⟩
  rw [List.filter_cons, ite_eq_left old, List.length_cons]
  omega

private theorem Paid.skip (used : Paid size xs n) : Paid size (a :: xs) n := by
  obtain ⟨k, ps, witness, exactCount, limit, endpoints, distinct⟩ := used
  exact ⟨k, ps, .skip witness, exactCount, extend limit, endpoints, fun i => extend (distinct i)⟩

private theorem Paid.race (used : Paid size xs n) (loss : Missed a (middle ++ xs))
    (source : a.parent ≠ none) (inList : b ∈ middle)
    (pending : ∀ x ∈ middle, x.input.ready = true)
    (pause : b.frame.header.pause = true) (same : a.frame.now = b.frame.now)
    (first : a.lane < size) (second : b.lane < size) (ne : a.lane ≠ b.lane) :
    Paid size (a :: (middle ++ xs)) (n + 1) := by
  obtain ⟨k, ps, witness, exactCount, limit, endpoints, distinct⟩ := used
  refine ⟨k, (a.lane, b.lane) :: ps, .race loss source inList pending pause same ne witness,
    by simp [exactCount, Nat.add_assoc], ?_, ?_, ?_⟩
  · rw [List.filter_cons, List.filter_append]
    split <;> simp only [List.length_append, List.length_cons] <;> omega
  · exact List.forall_mem_cons.mpr ⟨⟨first, second, ne⟩, endpoints⟩
  · intro i
    have bound := distinct i
    have fresh : a.parent.isSome = true := Option.isSome_iff_ne_none.mpr source
    have paid : (racer a.lane a) = true := by simp [racer, importedResume, fresh]
    have extra : 0 < (middle.filter (racer b.lane)).length := by
      exact List.length_pos_of_mem (List.mem_filter.mpr
        ⟨inList, by simp [racer, importedResume, pause]⟩)
    rw [List.filter_cons, List.filter_cons, List.filter_append]
    split
    · rename_i charge
      have hit : a.lane = i ∨ b.lane = i := by simpa [usesLane] using charge
      rcases hit with rfl | rfl
      · rw [ite_eq_left paid, List.length_cons, List.length_cons, List.length_append]
        omega
      · split <;> simp only [List.length_cons, List.length_append] <;> omega
    · split <;> simp only [List.length_cons, List.length_append] <;> omega

/-- Stronger induction hypothesis: any prefix during which ready is
already set can be removed from the budget. A later failed token can
never reuse a frame charged in that prefix. -/
private theorem Tally.strip (tally : Tally xs n) (s : Schedule route size xs) :
    ∀ front rest, xs = front ++ rest → (∀ x ∈ front, x.input.ready = true) → Paid size rest n := by
  induction tally with
  | done =>
    intro front rest _ _
    exact ⟨0, [], .empty _, by simp⟩
  | @skip x tail n _ ih =>
    intro front rest split armed
    cases front with
    | nil =>
      rw [List.nil_append] at split
      subst rest
      exact (ih s.tail [] tail rfl (by simp)).skip
    | cons y ys =>
      rw [List.cons_append, List.cons.injEq] at split
      exact ih s.tail ys rest split.2 (fun z h => armed z (.tail _ h))
  | @miss x tail n loss _ ih =>
    intro front rest split armed
    cases front with
    | cons y ys =>
      rw [List.cons_append, List.cons.injEq] at split
      have on := armed y (.head _)
      rw [← split.1, loss.released.2] at on
      contradiction
    | nil =>
      rw [List.nil_append] at split
      subst rest
      by_cases imported : x.parent = none
      · exact (ih s.tail [] tail rfl (by simp)).cons loss
          (by simp [importedResume, imported, loss.released.1])
      obtain ⟨middle, rest, part, pending, y, during, pause, same, different⟩ :=
        loss.competitor imported s.valid (List.pairwise_cons.mp s.order).1
      have later := ih s.tail middle rest part pending
      have inside : y ∈ tail := part.symm ▸ List.mem_append_left rest during
      rw [part] at loss ⊢
      exact later.race loss imported during pending pause same
        (s.slot x (.head _)) (s.tail.slot y inside) different

theorem Tally.disjoint (tally : Tally xs n) (s : Schedule route size xs) : Paid size xs n :=
  tally.strip s [] xs rfl (by simp)

theorem Tally.bound {lanes : List LaneWork} (tally : Tally xs n)
    (s : Schedule route lanes.length xs)
    (resume : (xs.filter importedResume).length ≤
      (lanes.map fun l => (l.imported.filter (!·)).length).sum)
    (all : ∀ i, ∀ h : i < lanes.length, (xs.filter (racer i)).length ≤ lanes[i].racers) :
    n ≤ wakeups lanes := by
  obtain ⟨k, ps, _, rfl, limit, endpoints, single⟩ := tally.disjoint s
  exact race_bound lanes ps k (limit.trans resume) endpoints
    (fun i h => (single i).trans (all i h))

end PfcControl.HostWake
