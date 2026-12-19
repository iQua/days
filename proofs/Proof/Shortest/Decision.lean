import Proof.Shortest.General
import Proof.Shortest.Near
import Proof.Shortest.Pod
import Proof.Shortest.Walk

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec

variable {T N : Type} {ops : Network T} {net : T} {g : Graph} {vertex : Vertex N} {idx : N → Nat}

/-- A decision cannot fail in the Rust model. Every acceptance establishes
the claim. The last conjunct separately guarantees acceptance with evidence. -/
def Checks (run : Result Bool) (claim evidence : Prop) : Prop :=
  ∃ b, run = ok b ∧ (b = true → claim) ∧ (evidence → b = true)

/-- The labels actually supplied describe a potential on the original graph.
This is sufficient for acceptance. It is never required for soundness. -/
def Proposed (ops : Network T) (net : T) (g : Graph) (s t goal step : Nat) : Prop :=
  ∀ a d k : Usize, a.val = s → d.val = goal → k.val = step →
    ∃ ls, ops.propose net a d k = ok ls ∧ ls.val.length = g.size ∧
      Labels g s t goal step (labelAt ls.deref)

def Tight (ops : Network T) (net : T) (g : Graph) (s t hops : Nat) : Prop :=
  if hops ≤ 3 then
    Minimum g s t hops ∧ ∀ (a : Usize) ns, a.val = s → ops.neighbors net a = ok ns →
      ∀ v ∈ ns.val, g.Edge s v.val
  else Proposed ops net g s t hops 1

/-- Sufficient evidence for a result, independent of the fast pod check.
For a short path the graph itself suffices, provided the neighbor list
contains no extra vertices. For a missing path the evidence is a cut. -/
def Ready (ops : Network T) (net : T) (g : Graph) (s t : Nat)
    (answer : Option (List Nat)) : Prop :=
  s < g.size ∧ t < g.size ∧ match answer with
    | none => Proposed ops net g s t 1 0
    | some p => Walk g s t p ∧ Tight ops net g s t (p.length - 1)

/-- Positive widths can be used only after this check on the actual links. -/
def Layout (g : Graph) (e w : Usize) : Prop :=
  0 < w.val → ∀ a b, (a, b) ∈ g.links → tierEdge e.val w.val a b

theorem checked_width (lib : Library ops net g) (e w : Usize) :
    ∃ b, layout ops net e w = ok b ∧ Layout g e (if b then w else 0#usize) := by
  obtain ⟨b, run, safe⟩ := layout_refines lib e w
  refine ⟨b, run, ?_⟩
  cases b with
  | true => exact fun _ => (safe rfl).2
  | false => exact fun gt => (Nat.lt_irrefl 0 gt).elim

def decode (idx : N → Nat) (route : Option (Vec N)) : Option (List Nat) :=
  route.map fun path => path.val.map idx

private theorem proposed_ok (lib : Library ops net g) (s t d k : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size)
    (evidence : Proposed ops net g s.val t.val d.val k.val) :
    general ops net s t d k = ok true := by
  obtain ⟨ls, call, size, cert⟩ := evidence s d k rfl rfl rfl
  obtain ⟨b, check, iff⟩ := labels_ok_refines lib s t d k ls.deref hs ht
  have len : ls.deref.val.length = g.size := by simpa [Vec.deref] using size
  rw [general, call, bind_ok, check, iff.mpr ⟨len, cert⟩]

private theorem accept {run : Result Bool} {b : Bool}
    (actual : run = ok b) (yes : run = ok true) : b = true := by
  simpa only [ok.injEq] using actual.symm.trans yes

private theorem cut (lib : Library ops net g) (s t : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size) :
    Checks (general ops net s t 1#usize 0#usize) (Disconnected g s.val t.val)
      (Proposed ops net g s.val t.val 1 0) := by
  obtain ⟨b, run, correct⟩ := general_refines lib s t 1#usize 0#usize hs ht (by decide)
  refine ⟨b, run, fun yes => (correct yes).choose_spec.disconnected, ?_⟩
  exact fun good => accept run (proposed_ok lib s t 1#usize 0#usize hs ht good)

private theorem by_distance (lib : Library ops net g) (s t hops : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size) (zero : hops.val = 0 → s = t) :
    Checks (if hops ≤ 3#usize then near ops net s t hops else general ops net s t hops 1#usize)
      (Minimum g s.val t.val hops.val) (Tight ops net g s.val t.val hops.val) := by
  simp only [UScalar.le_equiv, show (3#usize).val = 3 by rfl, Tight]
  split
  · rename_i short
    obtain ⟨b, run, correct⟩ := near_refines lib s t hops hs ht short
    refine ⟨b, run, correct, ?_⟩
    rintro ⟨low, exactList⟩
    exact accept run (near_complete lib s t hops hs ht short (fun ns => exactList s ns rfl) low zero)
  · obtain ⟨b, run, correct⟩ := general_refines lib s t hops 1#usize hs ht (by decide)
    refine ⟨b, run, fun yes => (correct yes).choose_spec.minimum, ?_⟩
    exact fun good => accept run (proposed_ok lib s t hops 1#usize hs ht good)


/-- The walk supplies an upper bound. The lower bound comes from checked
tier geometry, local adjacency or a potential. An absent route requires a cut. -/
theorem valid_refines (lib : Library ops net g) (ids : Index vertex idx)
    (s t : Usize) (candidate : Option (Vec N)) (e w : Usize) (shape : Layout g e w) :
    Checks (valid vertex ops net s t candidate e w)
      (Answer g s.val t.val (decode idx candidate))
      (Ready ops net g s.val t.val (decode idx candidate)) := by
  obtain ⟨size, nodes, count⟩ := lib.nodes
  rw [valid.eq_def, nodes, bind_ok]
  split
  · rename_i bad
    have outside : ¬s.val < g.size := by rw [← count]; exact Nat.not_lt.mpr bad
    exact ⟨false, rfl, by simp, fun ready => (outside ready.1).elim⟩
  rename_i inside
  have hs : s.val < g.size := by rw [← count]; exact Nat.lt_of_not_ge inside
  split
  · rename_i bad
    have outside : ¬t.val < g.size := by rw [← count]; exact Nat.not_lt.mpr bad
    exact ⟨false, rfl, by simp, fun ready => (outside ready.2.1).elim⟩
  rename_i insideT
  have ht : t.val < g.size := by rw [← count]; exact Nat.lt_of_not_ge insideT
  cases candidate with
  | none =>
    simpa only [Ready, hs, ht, true_and, decode, Option.map_none, Answer] using cut lib s t hs ht
  | some path =>
    obtain ⟨real, check, iff⟩ := walk_refines lib ids s t path.deref hs
    have view : path.deref.val = path.val := by simp [Vec.deref]
    rw [view] at iff
    simp only [check, bind_ok, decode, Option.map_some, Ready, hs, ht, true_and, Answer,
      Shortest, List.length_map]
    cases real with
    | false =>
      exact ⟨false, rfl, by simp, fun ready => iff.mpr ready.1⟩
    | true =>
      have trace := iff.mp rfl
      have pos : 0 < path.val.length := by simpa using List.length_pos_iff.mpr trace.nonempty
      obtain ⟨hops, sub, cost, _⟩ := Protocols.success
        (Usize.sub_spec (x := path.len) (y := 1#usize) (by rw [Vec.len_val]; exact pos))
      rw [Vec.len_val] at cost
      change hops.val = path.val.length - 1 at cost
      have zero (z : hops.val = 0) : s = t :=
        (UScalar.eq_equiv _ _).mpr (zero_of_walk trace (by rw [List.length_map, ← cost, z]))
      obtain ⟨b, run, lower, complete⟩ := by_distance lib s t hops hs ht zero
      have fallback : Checks
          (if hops ≤ 3#usize then near ops net s t hops else general ops net s t hops 1#usize)
          (Walk g s.val t.val (path.val.map idx) ∧ Minimum g s.val t.val hops.val)
          (Walk g s.val t.val (path.val.map idx) ∧ Tight ops net g s.val t.val hops.val) :=
        ⟨b, run, fun yes => ⟨trace, lower yes⟩, fun h => complete h.2⟩
      simp only [↓reduceIte, sub, bind_ok, ← cost]
      split
      · rename_i width
        split
        · rename_i leaf
          obtain ⟨n, read, value⟩ := pod_label_refines e w s t width
          rw [read, bind_ok]
          split
          · rename_i tight
            have bound := (pod_labels (g := g) (t := t.val) width leaf (shape width)).minimum
            rw [← value, tight] at bound
            exact ⟨true, rfl, fun _ => ⟨trace, bound⟩, fun _ => rfl⟩
          · exact fallback
        · exact fallback
      · exact fallback

end ShortestProof
