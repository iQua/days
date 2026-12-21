import Proof.Trees.Funs
import Proof.Collective.FlowSpec
import Proof.Words

/-!
The common release predicate, including an imported cut with partial deliveries.
The validator counts finished local predecessors and sums the individual receivers'
in-order byte frontiers. Each frontier is bounded by its own flow total. The stage
index notifies a successor once per local completion or inbound frontier advance.
-/

namespace StageRelease

open Aeneas Aeneas.Std Result RustTrees.image

def pred : StagePredecessors → FlowSpec.Pred
  | .None => .none
  | .One id => .one id.val
  | .Join first count => .join first.val count.val

def members (table : List Nat) (p : StagePredecessors) : List Nat :=
  (pred p).members table

/-- The two checks on a join run in `validate_stage_dependencies`. -/
def Run (table : List Nat) (p : StagePredecessors) : Prop :=
  (members table p).Pairwise (· < ·) ∧
  match p with
  | .Join first count => 2 ≤ count.val ∧ first.val + count.val ≤ table.length
  | _ => True

/-- Appending other stages' predecessors does not change this run. -/
theorem stored_run {ids pre post : List Nat} {p : StagePredecessors}
    (h : FlowSpec.Stored ids pre (pred p) post) (suffix : List Nat) :
    Run (post ++ suffix) p ∧ (∀ i, i ∈ members (post ++ suffix) p ↔ i ∈ ids) := by
  obtain ⟨s, ⟨sorted, mem⟩, hs⟩ := h
  have eq : members (post ++ suffix) p = s := by
    unfold members
    match s with
    | [] | [_] => rw [hs.1]; rfl
    | a :: b :: xs =>
      rw [hs.1, hs.2, List.append_assoc, FlowSpec.Pred.members, List.drop_left, List.take_left]
  refine ⟨⟨by rwa [eq], ?_⟩, by rwa [eq]⟩
  cases p with
  | None | One => trivial
  | Join first count =>
    match s with
    | [] | [_] => simp [pred] at hs
    | a :: b :: xs =>
      change FlowSpec.Pred.join first.val count.val = .join pre.length (a :: b :: xs).length ∧
        post = pre ++ a :: b :: xs at hs
      obtain ⟨f, c⟩ := FlowSpec.Pred.join.inj hs.1
      change 2 ≤ count.val ∧ first.val + count.val ≤ (post ++ suffix).length
      rw [f, c, hs.2]
      simp only [List.length_append, List.length_cons]
      omega

variable {table : List Nat} {d : StageDependencies} {finished : Nat → Bool}
    {frontier total : Nat → Nat}

theorem Run.count {p : StagePredecessors} (h : Run table p) :
    ∃ n : U32, p.count = ok n ∧ n.val = (members table p).length := by
  cases p with
  | None | One => exact ⟨_, rfl, rfl⟩
  | Join first count =>
    have bound : first.val + count.val ≤ table.length := h.2.2
    exact ⟨count, rfl, by simp [members, pred, FlowSpec.Pred.members]; omega⟩

/-- State of the two counters immediately before or after a host event. -/
structure Counted (table : List Nat) (d : StageDependencies) (finished : Nat → Bool)
    (frontier total : Nat → Nat) : Prop where
  localRun : Run table d.local
  inboundRun : Run table d.inbound
  completed : d.local_completed.val = ((members table d.local).filter finished).length
  received : d.inbound_bytes_received.val = ((members table d.inbound).map frontier).sum
  required : d.inbound_predecessor_bytes.val = ((members table d.inbound).map total).sum
  bounded : ∀ i ∈ members table d.inbound, frontier i ≤ total i

theorem initial (hl : Run table d.local) (hi : Run table d.inbound)
    (hl0 : d.local_completed.val = 0) (hi0 : d.inbound_bytes_received.val = 0)
    (req : d.inbound_predecessor_bytes.val = ((members table d.inbound).map total).sum) :
    Counted table d (fun _ => false) (fun _ => 0) total :=
  ⟨hl, hi, by simpa using hl0, by simpa using hi0, req, fun _ _ => Nat.zero_le _⟩

private theorem summed {xs : List Nat} (h : ∀ i ∈ xs, frontier i ≤ total i) :
    (xs.map frontier).sum = (xs.map total).sum ↔ ∀ i ∈ xs, frontier i = total i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have le := List.sum_le_sum ht
    rw [List.forall_mem_cons, ← ih ht, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem Counted.local_refines (h : Counted table d finished frontier total) :
    d.local_complete = ok ((members table d.local).all finished) := by
  obtain ⟨n, run, value⟩ := h.localRun.count
  simp only [StageDependencies.local_complete, run, bind_ok]
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv, value, h.completed, List.length_filter_eq_length_iff]

theorem Counted.inbound_refines (h : Counted table d finished frontier total) :
    d.inbound_complete =
      ok ((members table d.inbound).all fun i => decide (frontier i = total i)) := by
  unfold StageDependencies.inbound_complete
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv, h.received, h.required, summed h.bounded]

theorem Counted.release_refines (h : Counted table d finished frontier total) :
    d.prerequisites_complete = ok (((members table d.local).all finished) &&
      (members table d.inbound).all fun i => decide (frontier i = total i)) := by
  simp only [StageDependencies.prerequisites_complete, h.local_refines, bind_ok, h.inbound_refines]
  cases (members table d.local).all finished <;> rfl

/-- No incomplete peer can be masked by the bytes of a different peer. -/
theorem Counted.release_iff (h : Counted table d finished frontier total) :
    d.prerequisites_complete = ok true ↔
      (∀ i ∈ members table d.local, finished i = true) ∧
      ∀ i ∈ members table d.inbound, frontier i = total i := by
  rw [h.release_refines]
  simp

private theorem gain {xs : List Nat} {i : Nat} (nd : xs.Nodup) (hit : i ∈ xs)
    (f : Nat → Nat) (advance : Nat) :
    (xs.map (Function.update f i (f i + advance))).sum = (xs.map f).sum + advance := by
  let delta := fun j => if j = i then advance else 0
  have eq : Function.update f i (f i + advance) = fun j => f j + delta j := by
    funext j
    by_cases h : j = i
    · subst j; simp [delta]
    · simp [delta, h]
  rw [eq, List.sum_map_add, List.sum_map_eq_nsmul_single i delta
    (by intro j ne _; simp [delta, ne]), List.count_eq_one_of_mem nd hit]
  simp [delta]

private theorem filtered (xs : List Nat) (f : Nat → Bool) :
    (xs.filter f).length = (xs.map fun i => if f i then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih, Nat.add_comm]

/-- A fresh local completion in the indexed successor list increments the ordinary
u32 counter exactly once, including at the last possible predecessor. -/
theorem Counted.local_step (h : Counted table d finished frontier total)
    (i : Nat) (hit : i ∈ members table d.local) (fresh : finished i = false) :
    ∃ n : U32, d.local_completed + 1#u32 = ok n ∧
      Counted table {d with local_completed := n}
        (Function.update finished i true) frontier total := by
  let f := fun j => if finished j then 1 else 0
  have eq : (fun j => if Function.update finished i true j then 1 else 0) =
      Function.update f i (f i + 1) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [f, fresh]
    · simp [Function.update_of_ne hj, f]
  have nd : (members table d.local).Nodup := h.localRun.1.imp Nat.ne_of_lt
  have inc : ((members table d.local).filter (Function.update finished i true)).length =
      d.local_completed.val + 1 := by
    rw [h.completed, filtered, filtered, eq]
    exact gain nd hit f 1
  obtain ⟨count, _, cap⟩ := h.localRun.count
  have bound := List.length_filter_le (Function.update finished i true) (members table d.local)
  rw [inc, ← cap] at bound
  obtain ⟨n, added, nv⟩ := Protocols.success (U32.add_spec (x := d.local_completed) (y := 1#u32)
    (by scalar_tac))
  refine ⟨n, added, h.localRun, h.inboundRun, ?_, h.received, h.required, h.bounded⟩
  exact nv.trans inc.symm

/-- The scalar checked addition is safe and leaves the exact sum of the new
in-order frontiers. A zero advance models out-of-order or repeated data. -/
theorem Counted.inbound_step (h : Counted table d finished frontier total)
    (i : Nat) (hit : i ∈ members table d.inbound) (advance : U64)
    (within : frontier i + advance.val ≤ total i) :
    ∃ n : U64, d.inbound_bytes_received.checked_add advance = some n ∧
      n.val ≤ d.inbound_predecessor_bytes.val ∧
      Counted table {d with inbound_bytes_received := n} finished
        (Function.update frontier i (frontier i + advance.val)) total := by
  let next := Function.update frontier i (frontier i + advance.val)
  have nd : (members table d.inbound).Nodup := h.inboundRun.1.imp Nat.ne_of_lt
  have within' : ∀ j ∈ members table d.inbound, next j ≤ total j := by
    intro j hj
    by_cases eq : j = i
    · subst j; simpa [next] using within
    · simpa [next, Function.update_of_ne eq] using h.bounded j hj
  have inc : ((members table d.inbound).map next).sum =
      d.inbound_bytes_received.val + advance.val := by
    rw [h.received]; exact gain nd hit frontier advance.val
  have bound := List.sum_le_sum within'
  rw [inc, ← h.required] at bound
  have spec := U64.checked_add_bv_spec d.inbound_bytes_received advance
  cases eq : d.inbound_bytes_received.checked_add advance with
  | none =>
    rw [eq] at spec
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans bound (by scalar_tac)) spec)
  | some n =>
    rw [eq] at spec
    exact ⟨n, rfl, spec.2.1.symm ▸ bound, h.localRun, h.inboundRun, h.completed,
      spec.2.1.trans inc.symm, h.required, within'⟩

/-- Ordinals refer to prefixes of the host's event order, including ties.
Zero is the incoming cut. An unfinished predecessor has no ordinal. -/
def reached (cut : Nat) (event : Option Nat) : Prop :=
  ∃ k, event = some k ∧ k ≤ cut

def latest : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some t :: rest => (latest rest).map (max t)

private theorem reached_latest (xs : List (Option Nat)) (cut : Nat) :
    reached cut (latest xs) ↔ ∀ event ∈ xs, reached cut event := by
  induction xs with
  | nil => simp [latest, reached]
  | cons x xs ih =>
    rw [List.forall_mem_cons, ← ih]
    cases x with
    | none => simp [latest, reached]
    | some t => cases e : latest xs <;> simp [latest, reached, e, max_le_iff]

/-- Applied at each event boundary this places release at precisely the last
required completion. A missing delivery keeps the gate shut at every cut. -/
theorem Counted.release_at (h : Counted table d finished frontier total)
    (cut : Nat) (doneAt deliveredAt : Nat → Option Nat)
    (hl : ∀ i ∈ members table d.local, finished i = true ↔ reached cut (doneAt i))
    (hi : ∀ i ∈ members table d.inbound, frontier i = total i ↔ reached cut (deliveredAt i)) :
    d.prerequisites_complete = ok true ↔
      reached cut (latest (((members table d.local).map doneAt) ++
        (members table d.inbound).map deliveredAt)) := by
  rw [h.release_iff, reached_latest, List.forall_mem_append]
  simp only [List.forall_mem_map]
  exact and_congr (forall_congr' fun i => forall_congr' (hl i))
    (forall_congr' fun i => forall_congr' (hi i))

end StageRelease
