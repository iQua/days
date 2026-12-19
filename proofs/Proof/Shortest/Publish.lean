import Proof.Shortest.Publication
import Proof.Shortest.Repeated

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec

variable {T N : Type} {ops : Network T} {net : T} {g : Graph} {vertex : Vertex N} {idx : N → Nat}

private theorem publish_from (lib : Library ops net g) (ids : Index vertex idx)
    (requests : Slice (N × N)) (routes : Vec (Option (Vec N))) (e w i : Usize)
    (len : requests.val.length = routes.val.length) (shape : Layout g e w)
    (done : Sent g idx requests routes i.val) :
    Publishes (publish_loop vertex ops net requests routes e w i) routes
      (Table g (pairs idx requests) (answers idx routes)) (Prepared ops net g idx requests routes) := by
  rw [publish_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases hi : i.val < requests.val.length
  · have bound := hi.trans_eq len
    obtain ⟨j, add, step⟩ := advance i requests.len (by rw [Slice.len_val]; exact hi)
    have next (row : Answer g (idx requests.val[i.val].1) (idx requests.val[i.val].2)
        (decode idx routes.val[i.val])) : Publishes
        (publish_loop vertex ops net requests routes e w j) routes
        (Table g (pairs idx requests) (answers idx routes))
        (Prepared ops net g idx requests routes) := by
      apply publish_from lib ids requests routes e w j len shape
      intro k hk hr ha
      by_cases lt : k < i.val
      · exact done k lt hr ha
      have eq : k = i.val := by omega
      subst k
      exact row
    obtain ⟨reuse, check, prior⟩ := repeated_refines ids requests routes i hi len
    simp only [hi, ↓reduceIte, read_slice _ _ hi, check, bind_ok, uncurry]
    cases reuse with
    | true =>
      obtain ⟨p, earlier, left, right, same⟩ := prior rfl
      rw [ite_eq_left rfl, add, bind_ok]
      apply next
      rw [left, right, decode, same]
      exact done p earlier (earlier.trans hi) (earlier.trans bound)
    | false =>
      obtain ⟨s, source, hs⟩ := ids.read requests.val[i.val].1
      obtain ⟨t, target, ht⟩ := ids.read requests.val[i.val].2
      obtain ⟨yes, validate, sound, enough⟩ :=
        valid_refines lib ids s t routes.val[i.val] e w shape
      rw [hs, ht] at sound enough
      simp only [Bool.false_eq_true, ↓reduceIte, source, target, bind_ok,
        Vec.index_slice_index, read_vec _ _ bound, validate]
      cases yes with
      | true =>
        rw [ite_eq_left rfl, add, bind_ok]
        exact next (sound rfl)
      | false =>
        exact ⟨none, rfl, by simp, fun ready =>
          (Bool.false_ne_true (enough (ready.row i.val hi bound))).elim⟩
  · rw [ite_eq_right hi]
    exact ⟨some routes, rfl, fun _ eq =>
      ⟨(Option.some.inj eq).symm, done.table len (Nat.le_of_not_lt hi)⟩, fun _ => rfl⟩
termination_by requests.val.length - i.val
decreasing_by omega

/-- Requests may repeat, be out of order or have no route. The caller may supply
arbitrary worker results. Every published row answers the request at that position. -/
theorem publish_refines (lib : Library ops net g) (ids : Index vertex idx)
    (requests : Slice (N × N)) (routes : Vec (Option (Vec N))) (e w : Usize) :
    Publishes (publish vertex ops net requests routes e w) routes
      (Table g (pairs idx requests) (answers idx routes)) (Prepared ops net g idx requests routes) := by
  simp only [publish, bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length,
    Vec.len_val, Vec.length]
  split
  · rename_i diff
    refine ⟨none, rfl, by simp, ?_⟩
    intro ready
    have size := List.Forall₂.length_eq ready
    exact (diff (by simpa only [pairs, answers, List.length_map] using size)).elim
  rename_i same
  obtain ⟨b, check, shape⟩ := checked_width lib e w
  have width : (if b then ok w else ok 0#usize) = ok (if b then w else 0#usize) := by
    cases b <;> rfl
  rw [check, bind_ok, width, bind_ok]
  exact publish_from lib ids requests routes e _ 0#usize (not_not.mp same) shape
    (fun _ impossible => (Nat.not_lt_zero _ impossible).elim)

/-- The compiler uses the selected switch path for data and reverses it
for feedback. Both directions have minimum hop count in the input graph.
No assumption about the search, classification or proposed distances. -/
theorem published_table (lib : Library ops net g) (ids : Index vertex idx)
    {requests : Slice (N × N)} {candidates out : Vec (Option (Vec N))} {e w : Usize}
    (run : publish vertex ops net requests candidates e w = ok (some out)) :
    out = candidates ∧ Table g (pairs idx requests) (answers idx out) ∧
      Table g ((pairs idx requests).map Prod.swap)
        ((answers idx out).map (Option.map List.reverse)) := by
  obtain ⟨result, call, sound, _⟩ := publish_refines lib ids requests candidates e w
  have published : result = some out := by simpa only [ok.injEq] using call.symm.trans run
  obtain ⟨eq, forward⟩ := sound out published
  subst out
  exact ⟨rfl, forward, forward.reverse⟩

/-- A one-off lookup flattens the two options. Any returned path is
shortest. A flattened absence alone does not establish disconnection. -/
theorem published_path (lib : Library ops net g) (ids : Index vertex idx)
    {start finish : N} {candidate : Option (Vec N)} {out : Option (Option (Vec N))}
    {e w : Usize} {path : Vec N}
    (run : publish_one vertex ops net start finish candidate e w = ok out)
    (returned : out.join = some path) :
    Shortest g (idx start) (idx finish) (path.val.map idx) := by
  obtain ⟨result, call, sound, _⟩ := publish_one_refines lib ids start finish candidate e w
  have eq : result = out := by simpa only [ok.injEq] using call.symm.trans run
  have yes : result = some (some path) := by
    rw [eq]
    cases out with
    | none => contradiction
    | some row => exact congrArg some returned
  obtain ⟨same, correct⟩ := sound _ yes
  subst candidate
  exact correct

end ShortestProof
