import Proof.Shortest.Decision
import Proof.Shortest.Reverse

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec

variable {T N : Type} {ops : Network T} {net : T} {g : Graph} {vertex : Vertex N} {idx : N → Nat}

/-- Every published value is the unchanged input and meets the route contract.
Sufficient evidence rules out refusal. The two implications are separate so
that soundness holds even for entirely incorrect proposals. -/
def Publishes {A : Type} (run : Result (Option A)) (input : A) (claim evidence : Prop) : Prop :=
  ∃ out, run = ok out ∧ (∀ v, out = some v → v = input ∧ claim) ∧ (evidence → out = some input)

theorem Publishes.accept {A : Type} {run : Result (Option A)} {input : A} {p q : Prop}
    (h : Publishes run input p q) (ready : q) : run = ok (some input) ∧ p := by
  obtain ⟨out, actual, sound, enough⟩ := h
  exact ⟨actual.trans (congrArg ok (enough ready)), (sound input (enough ready)).2⟩

theorem Publishes.refuse {A : Type} {run : Result (Option A)} {input : A} {p q : Prop}
    (h : Publishes run input p q) (invalid : ¬p) : run = ok none := by
  obtain ⟨out, actual, sound, _⟩ := h
  cases out with
  | none => exact actual
  | some value => exact (invalid (sound value rfl).2).elim

/-- One-off search, with an arbitrary candidate and layout hint. The inner
option distinguishes a route from a certified disconnected pair. -/
theorem publish_one_refines (lib : Library ops net g) (ids : Index vertex idx)
    (start finish : N) (candidate : Option (Vec N)) (e w : Usize) :
    Publishes (publish_one vertex ops net start finish candidate e w) candidate
      (Answer g (idx start) (idx finish) (decode idx candidate))
      (Ready ops net g (idx start) (idx finish) (decode idx candidate)) := by
  obtain ⟨b, check, shape⟩ := checked_width lib e w
  obtain ⟨s, source, hs⟩ := ids.read start
  obtain ⟨t, target, ht⟩ := ids.read finish
  obtain ⟨yes, call, sound, enough⟩ := valid_refines lib ids s t candidate e _ shape
  rw [hs, ht] at sound enough
  have width : (if b then ok w else ok 0#usize) = ok (if b then w else 0#usize) := by
    cases b <;> rfl
  rw [publish_one, check, bind_ok, width, bind_ok, source, bind_ok, target, bind_ok, call, bind_ok]
  cases yes with
  | false => exact ⟨none, rfl, by simp, fun ready => (Bool.false_ne_true (enough ready)).elim⟩
  | true =>
    exact ⟨some candidate, rfl, fun _ eq => ⟨(Option.some.inj eq).symm, sound rfl⟩, fun _ => rfl⟩

def pairs (idx : N → Nat) (requests : Slice (N × N)) : List (Nat × Nat) :=
  requests.val.map fun p => (idx p.1, idx p.2)

def answers (idx : N → Nat) (routes : Vec (Option (Vec N))) : List (Option (List Nat)) :=
  routes.val.map (decode idx)

def Prepared (ops : Network T) (net : T) (g : Graph) (idx : N → Nat)
    (requests : Slice (N × N)) (routes : Vec (Option (Vec N))) : Prop :=
  List.Forall₂ (fun p => Ready ops net g p.1 p.2) (pairs idx requests) (answers idx routes)

def Sent (g : Graph) (idx : N → Nat) (requests : Slice (N × N))
    (routes : Vec (Option (Vec N))) (count : Nat) : Prop :=
  ∀ j, j < count → ∀ (hr : j < requests.val.length) (ha : j < routes.val.length),
    Answer g (idx requests.val[j].1) (idx requests.val[j].2) (decode idx routes.val[j])

theorem Sent.table {requests : Slice (N × N)} {routes : Vec (Option (Vec N))} {i : Nat}
    (h : Sent g idx requests routes i) (size : requests.val.length = routes.val.length)
    (done : requests.val.length ≤ i) : Table g (pairs idx requests) (answers idx routes) := by
  rw [Table, pairs, answers, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_iff_get]
  exact ⟨size, fun j hj => h j (Nat.lt_of_lt_of_le hj done) hj⟩

theorem Prepared.row {requests : Slice (N × N)} {routes : Vec (Option (Vec N))}
    (h : Prepared ops net g idx requests routes) (j : Nat)
    (hr : j < requests.val.length) (ha : j < routes.val.length) :
    Ready ops net g (idx requests.val[j].1) (idx requests.val[j].2) (decode idx routes.val[j]) := by
  rw [Prepared, pairs, answers, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_iff_get] at h
  exact h.2 j hr ha

end ShortestProof
