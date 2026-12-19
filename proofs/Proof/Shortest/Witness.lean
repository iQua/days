import Proof.Shortest.Chain
import Proof.Shortest.Publish

/-! CI recovers the whole submission, switch paths and actual label vectors
from the chain case. The adjacent repeats at positions 3 and 6 exercise
certificate reuse. The two directions also exercise one-off publication. -/

namespace ShortestWitness

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec ShortestProof

structure Capture where
  size : Nat
  links : List (Nat × Nat)
  requests : List (Nat × Nat)
  paths : List (List Nat)
  labels : List (List Nat)
  deriving Repr, DecidableEq

def captured : Capture :=
  let f := [0,1,2,3,4,5,6]
  let b := [6,5,4,3,2,1,0]
  let rows := [b,f,b,b,f,b,b]
  ⟨7, g.links, [(6,0),(0,6),(6,0),(6,0),(0,6),(6,0),(6,0)], rows, rows⟩

private def f := (0#usize, 6#usize)
private def b := (6#usize, 0#usize)

def requests := Slice.from [b,f,b,b,f,b,b] (by change 7 ≤ Usize.max; scalar_tac)
def routes : Vec (Option (Vec Usize)) :=
  Vec.from [some backward, some forward, some backward, some backward,
    some forward, some backward, some backward] (by change 7 ≤ Usize.max; scalar_tac)

/-- On this particular chain the vertex sequence and the distance vector
happen to coincide in each direction. Pin both columns, including repeats. -/
def Row (p : Usize × Usize) (r : Option (Vec Usize)) : Prop :=
  Ready ops () g p.1.val p.2.val (decode (·.val) r) ∧
  publish_one vertex ops () p.1 p.2 r 0#usize 0#usize = ok (some r) ∧
  ∃ v, r = some v ∧ ops.propose () p.1 6#usize 1#usize = ok v

private theorem rows : List.Forall₂ Row requests.val routes.val := by
  have fw : Row f (some forward) :=
    ⟨forward_ready, ((publish_one_refines lib ids f.1 f.2 (some forward) 0#usize 0#usize).accept
      forward_ready).1, forward, rfl, rfl⟩
  have bw : Row b (some backward) :=
    ⟨backward_ready, ((publish_one_refines lib ids b.1 b.2 (some backward) 0#usize 0#usize).accept
      backward_ready).1, backward, rfl, rfl⟩
  rw [requests, Slice.from_val, routes, Vec.from_val]
  exact .cons bw (.cons fw (.cons bw (.cons bw (.cons fw (.cons bw (.cons bw .nil))))))

def Realized (c : Capture) : Prop :=
  Library ops () g ∧ Index vertex (·.val) ∧ g.size = c.size ∧ g.links = c.links ∧
  pairs (·.val) requests = c.requests ∧ answers (·.val) routes = c.paths.map some ∧
  c.paths = c.labels ∧ List.Forall₂ Row requests.val routes.val ∧
  publish vertex ops () requests routes 0#usize 0#usize = ok (some routes) ∧
  Table g c.requests (c.paths.map some)

theorem applies : Realized captured := by
  have inputs : pairs (·.val) requests = captured.requests := by
    rw [pairs, requests, Slice.from_val]
    rfl
  have paths : answers (·.val) routes = captured.paths.map some := by
    simp only [answers, routes, Vec.from_val, List.map_cons, List.map_nil,
      decode, Option.map_some, forward_values, backward_values]
    rfl
  have ready : Prepared ops () g (·.val) requests routes := by
    rw [Prepared, pairs, answers, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact rows.imp fun _ _ h => h.1
  obtain ⟨run, contract⟩ := (publish_refines lib ids requests routes 0#usize 0#usize).accept ready
  rw [inputs, paths] at contract
  exact ⟨lib, ids, rfl, rfl, inputs, paths, rfl, rows, run, contract⟩

end ShortestWitness
