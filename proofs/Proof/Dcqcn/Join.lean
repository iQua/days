import Proof.Dcqcn.Replay

/-! The two logs meet on time and flow, with multiplicity. The checker
counts feedback, spends a count per live CNP, and scans the original rows
for leftovers. The support invariant below justifies that last scan without
assuming anything about enumeration order in a hash table. -/

namespace DcqcnProof.Trace

open LeanGuard.Days.DcqcnEventLog

abbrev Key := ℕ × ℕ
private abbrev SetN := Std.HashSet ℕ
private abbrev Times := Std.HashMap ℕ ℕ
private abbrev Bag := Std.HashMap Key ℕ

def unreliable (rows : List Row) (id : ℕ) : Bool :=
  rows.any fun r => r.kind = .tick && r.flowId == id

def freeze (rows : List Row) (id : ℕ) : Option ℕ :=
  rows.foldl (fun time r => if r.frozen && r.flowId == id then some r.key.timeNs else time) none

private def discover (m : SetN × Times) (r : Row) : SetN × Times :=
  (if r.kind = .tick then m.1.insert r.flowId else m.1,
    if r.frozen then m.2.insert r.flowId r.key.timeNs else m.2)

private theorem discovered (rows : List Row) (m : SetN × Times) (id : ℕ) :
    (rows.foldl discover m).1.contains id = (m.1.contains id || unreliable rows id) ∧
    (rows.foldl discover m).2.get? id =
      rows.foldl (fun time r => if r.frozen && r.flowId == id then some r.key.timeNs else time)
        (m.2.get? id) := by
  induction rows generalizing m with
  | nil => simp [unreliable]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨a, b⟩ := ih (discover m r)
    rw [a, b]
    by_cases tick : r.kind = .tick <;> cases frozen : r.frozen <;>
      simp [unreliable, discover, tick, frozen, Std.HashSet.contains_insert, Std.HashMap.getElem?_insert,
        Bool.or_assoc, Bool.or_left_comm]

private def counted (u : SetN) (r : Row) : Bool := r.kind = .feedback && u.contains r.flowId

private def add (u : SetN) (m : Bag) (r : Row) : Bag :=
  if counted u r then
    let k := (r.key.timeNs, r.flowId)
    m.insert k (m.getD k 0 + 1)
  else m

private def total (u : SetN) (rows : List Row) (k : Key) : ℕ :=
  rows.countP (fun r => counted u r && (r.key.timeNs, r.flowId) == k)

private theorem tally (u : SetN) (rows : List Row) (m : Bag) (k : Key) :
    (rows.foldl (add u) m).getD k 0 = m.getD k 0 + total u rows k := by
  induction rows generalizing m with
  | nil => simp [total]
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    cases h : counted u r <;> by_cases same : (r.key.timeNs, r.flowId) = k <;>
      simp [add, h, total, Std.HashMap.getD_insert, same, beq_iff_eq]
    omega

private def Supported (u : SetN) (rows : List Row) (m : Bag) : Prop :=
  ∀ k, m.getD k 0 ≤ total u rows k

private def live (f : Times) (x : CnpArrival) : Bool := (f.get? x.flowId).all (x.timeNs ≤ ·)

private def pay (f : Times) (x : CnpArrival) (m : Bag) : Bag :=
  let k := (x.timeNs, x.flowId)
  if live f x then m.insert k (m.getD k 0 - 1) else m

private theorem Supported.spent {u : SetN} {rows : List Row} {m : Bag} (bound : Supported u rows m)
    (f : Times) (x : CnpArrival) : Supported u rows (pay f x m) := by
  intro k
  refine le_trans ?_ (bound k)
  unfold pay
  dsimp only
  split
  · rw [Std.HashMap.getD_insert]
    split
    · rename_i e
      rw [beq_iff_eq.mp e]
      omega
    · exact le_rfl
  · exact le_rfl

private def Fresh (u seen : SetN) (xs : List CnpArrival) : Prop :=
  (xs.map (·.payload)).Nodup ∧ ∀ x ∈ xs, seen.contains x.payload = false ∧ u.contains x.flowId

private theorem fresh_cons (u seen : SetN) (x : CnpArrival) (xs : List CnpArrival) :
    Fresh u seen (x :: xs) ↔
      seen.contains x.payload = false ∧ u.contains x.flowId ∧ Fresh u (seen.insert x.payload) xs := by
  simp only [Fresh, List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons,
    Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  grind

private def Matches (f : Times) (xs : List CnpArrival) (m : Bag) : Prop :=
  ∀ k : Key, m.getD k 0 =
    xs.countP (fun x => live f x && (x.timeNs, x.flowId) == k)

private theorem matches_cons (f : Times) (x : CnpArrival) (xs : List CnpArrival) (m : Bag) :
    Matches f (x :: xs) m ↔
      (live f x → 0 < m.getD (x.timeNs, x.flowId) 0) ∧ Matches f xs (pay f x m) := by
  cases h : live f x
  · simp [Matches, pay, h]
  simp only [Matches, List.countP_cons, pay, h, ↓reduceIte, true_implies, Bool.true_and,
    Std.HashMap.getD_insert, beq_iff_eq]
  constructor
  · intro all
    refine ⟨?_, fun k => ?_⟩
    · have := all (x.timeNs, x.flowId)
      simp at this
      omega
    · specialize all k
      split
      · rename_i e; subst k; simp at all; omega
      · simp [*]
  · rintro ⟨pos, all⟩ k
    specialize all k
    split
    · rename_i e; subst k; simp at all; omega
    · simpa [*] using all

/- The loop boundaries retain the exact diagnostics and state passed by
LeanGuard. The equations reducing them below are checked by the kernel. -/

private def classify (rows : List Row) (u : SetN) (f : Times) : Except String (SetN × Times) := do
  let mut unreliable := u
  let mut freeze := f
  for row in rows do
    if row.kind = .tick then unreliable := unreliable.insert row.flowId
    if row.frozen then freeze := freeze.insert row.flowId row.key.timeNs
  return (unreliable, freeze)

private def countRows (rows : List Row) (unreliable : SetN) (m : Bag) : Except String Bag := do
  let mut feedback := m
  for row in rows do
    if row.kind = .feedback && unreliable.contains row.flowId then
      let key := (row.key.timeNs, row.flowId)
      feedback := feedback.insert key (feedback.getD key 0 + 1)
  return feedback

private def remove (cnps : List CnpArrival) (unreliable : SetN) (freeze : Times)
    (m : Bag) (s : SetN) : Except String Bag := do
  let mut feedback := m
  let mut seen := s
  for cnp in cnps do
    if seen.contains cnp.payload then
      throw s!"cnp: line {cnp.srcLine}: CNP payload {cnp.payload} already delivered"
    seen := seen.insert cnp.payload
    if !unreliable.contains cnp.flowId then
      throw s!"cnp: line {cnp.srcLine}: CNP arrival for flow {cnp.flowId}, which has no DCQCN tick rows (not an unreliable DCQCN flow)"
    let live := (freeze.get? cnp.flowId).all (cnp.timeNs ≤ ·)
    if live then
      let key := (cnp.timeNs, cnp.flowId)
      match feedback.getD key 0 with
      | 0 =>
          throw s!"cnp: line {cnp.srcLine}: CNP arrival at {cnp.timeNs} before the freeze of flow {cnp.flowId} has no DCQCN feedback row"
      | count + 1 => feedback := feedback.insert key count
  return feedback

private def empty (rows : List Row) (unreliable : SetN) (feedback : Bag) : Except String Unit := do
  for row in rows do
    if row.kind = .feedback && unreliable.contains row.flowId &&
        feedback.getD (row.key.timeNs, row.flowId) 0 > 0 then
      throw s!"dcqcn: line {row.srcLine}: DCQCN feedback row of unreliable flow {row.flowId} with no CNP arrival at its time"

private def reconcile (rows : List Row) (xs : List CnpArrival) (u : SetN) (f : Times)
    (m : Bag) (s : SetN) : Except String Unit := do
  let rest ← remove xs u f m s
  empty rows u rest

private theorem loops (rows : List Row) (xs : List CnpArrival) :
    checkCnpJoin rows xs = (do
      inRole "cnp" (checkCnpOrder xs)
      let (u, f) ← classify rows ∅ ∅
      let m ← countRows rows u ∅
      reconcile rows xs u f m ∅) := by
  unfold checkCnpJoin classify countRows reconcile remove empty
  simp only [bind_assoc, pure_bind]
  rfl

private theorem classify_eq (rows : List Row) (u : SetN) (f : Times) :
    classify rows u f = .ok (rows.foldl discover (u, f)) := by
  induction rows generalizing u f with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons]
    generalize hd : discover (u, f) r = m
    rw [← show (m.1, m.2) = m from rfl, ← ih, ← hd]
    by_cases tick : r.kind = .tick <;> cases frozen : r.frozen <;>
      simp only [classify, List.forIn_cons, discover, tick, frozen, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem count_eq (rows : List Row) (u : SetN) (m : Bag) :
    countRows rows u m = .ok (rows.foldl (add u) m) := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ← ih]
    simp only [add, counted, countRows, List.forIn_cons]
    by_cases h : (decide (r.kind = .feedback) && u.contains r.flowId) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]

private theorem empty_iff (rows : List Row) (u : SetN) (m : Bag) :
    empty rows u m = .ok () ↔ ∀ w ∈ rows, counted u w → m.getD (w.key.timeNs, w.flowId) 0 = 0 := by
  induction rows with
  | nil => exact iff_of_true rfl (by simp)
  | cons w ws ih =>
    rw [List.forall_mem_cons, ← ih]
    unfold empty counted
    rw [List.forIn_cons]
    by_cases active : (w.kind = .feedback && u.contains w.flowId) = true <;>
      by_cases left : m.getD (w.key.timeNs, w.flowId) 0 = 0 <;>
      simp [active, left, Nat.pos_iff_ne_zero, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw]

private theorem finished (rows : List Row) (u : SetN) (m : Bag) (bound : Supported u rows m) :
    empty rows u m = .ok () ↔ ∀ k, m.getD k 0 = 0 := by
  rw [empty_iff]
  constructor
  · intro all k
    by_cases e : m.getD k 0 = 0
    · exact e
    have pos : 0 < total u rows k := lt_of_lt_of_le (Nat.pos_of_ne_zero e) (bound k)
    obtain ⟨w, hw, ok⟩ := List.countP_pos_iff.mp pos
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    rw [← ok.2]
    exact all w hw ok.1
  · intro all w _ _
    exact all _

private theorem reconcile_cons (rows : List Row) (x : CnpArrival) (xs : List CnpArrival)
    (u : SetN) (f : Times) (m : Bag) (s : SetN) :
    reconcile rows (x :: xs) u f m s = .ok () ↔
      s.contains x.payload = false ∧ u.contains x.flowId ∧
      (live f x → 0 < m.getD (x.timeNs, x.flowId) 0) ∧
      reconcile rows xs u f (pay f x m) (s.insert x.payload) = .ok () := by
  by_cases dup : s.contains x.payload = true
  · simp only [reconcile, remove, List.forIn_cons, dup, ↓reduceIte, Bool.true_eq_false, false_and]
    exact iff_of_false (by intro h; cases h) id
  have fresh := Bool.eq_false_iff.mpr dup
  by_cases member : u.contains x.flowId = true
  case neg =>
    simp only [reconcile, remove, List.forIn_cons, fresh, Bool.eq_false_iff.mpr member, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, false_and]
    exact iff_of_false (by intro h; cases h) id
  simp only [reconcile, remove, pay, live, List.forIn_cons, fresh, member, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, true_and]
  by_cases before : (f.get? x.flowId).all (x.timeNs ≤ ·) = true
  · cases n : m.getD (x.timeNs, x.flowId) 0 with
    | zero =>
      simp only [before, ↓reduceIte, true_implies, Nat.lt_irrefl, false_and]
      exact iff_of_false (by intro h; cases h) id
    | succ k =>
      simp only [before, ↓reduceIte, true_implies, Nat.succ_pos, true_and, Nat.add_sub_cancel]
      rfl
  · simp only [before, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    rfl

private theorem reconcile_iff (rows : List Row) (xs : List CnpArrival)
    (u : SetN) (f : Times) (m : Bag) (s : SetN) (bound : Supported u rows m) :
    reconcile rows xs u f m s = .ok () ↔ Fresh u s xs ∧ Matches f xs m := by
  induction xs generalizing m s with
  | nil =>
    change empty rows u m = .ok () ↔ _
    rw [finished rows u m bound]
    simp [Fresh, Matches]
  | cons x xs ih =>
    rw [reconcile_cons, ih _ _ (bound.spent f x), fresh_cons, matches_cons]
    tauto

/-- A repeated arrival payload is rejected even if it arrives after
freeze. Up to and including freeze the join is equality of multisets. -/
theorem join_iff (rows : List Row) (xs : List CnpArrival) :
    checkCnpJoin rows xs = .ok () ↔ checkCnpOrder xs = .ok () ∧
      DcqcnHostSpec.Joined (unreliable rows) (freeze rows) rows xs := by
  rw [loops]
  cases ord : checkCnpOrder xs with
  | error e => exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  | ok a =>
  cases a
  rw [classify_eq]
  simp only [inRole, pure_bind, count_eq, true_and]
  let u := (rows.foldl discover (∅, ∅)).1
  let f := (rows.foldl discover (∅, ∅)).2
  have hu (id : ℕ) : u.contains id = unreliable rows id := by
    simpa [u] using (discovered rows (∅, ∅) id).1
  have hf (id : ℕ) : f[id]? = freeze rows id := by
    simpa [f, freeze] using (discovered rows (∅, ∅) id).2
  have counts (k : Key) : (rows.foldl (add u) ∅).getD k 0 = total u rows k := by
    simp [tally]
  have bound : Supported u rows (rows.foldl (add u) ∅) := fun k => le_of_eq (counts k)
  change reconcile rows xs u f (rows.foldl (add u) ∅) ∅ = .ok () ↔ _
  rw [reconcile_iff _ _ _ _ _ _ bound]
  simp [DcqcnHostSpec.Joined, Matches, Fresh, counts, total, live, counted, hu, hf, and_assoc]

/-- Ties in the arrival log are broken by flow, then payload. -/
def earlier (a b : CnpArrival) : Prop :=
  a.timeNs < b.timeNs ∨ (a.timeNs = b.timeNs ∧
    (a.flowId < b.flowId ∨ (a.flowId = b.flowId ∧ a.payload < b.payload)))

theorem cnp_order_iff (xs : List CnpArrival) :
    checkCnpOrder xs = .ok () ↔ xs.IsChain earlier := by
  induction xs with
  | nil => exact iff_of_true rfl (by simp)
  | cons x xs ih =>
    cases xs with
    | nil => exact iff_of_true rfl (by simp)
    | cons y ys =>
      rw [checkCnpOrder, require_then, ih, List.isChain_cons_cons]
      simp only [earlier, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- The coverage-emitting entry point imposes the same controller, history,
grid and arrival obligations as the two independent logs. -/
theorem logs_iff (rows : List Row) (xs : List CnpArrival) :
    (∃ cov, checkTraceWithCoverage rows xs = .ok cov) ∧ (∀ w ∈ rows, w.kind ≠ .advance) ↔
      rows ≠ [] ∧ runRows {} rows ∧ xs.IsChain earlier ∧
        DcqcnHostSpec.Joined (unreliable rows) (freeze rows) rows xs := by
  rw [observed_trace_iff, join_iff, cnp_order_iff]

end DcqcnProof.Trace
