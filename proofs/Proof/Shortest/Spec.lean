module

public import Mathlib.Data.List.Forall2

public section

/-!
# Minimum-hop switch paths

RFC 2328, §16.1, “Calculating the shortest-path tree (intra-area routes)”,
especially “Distance from root” on p. 162, defines the cost of a path by
adding its link costs and permits multiple paths at equal cost.
https://www.rfc-editor.org/rfc/rfc2328.html#section-16.1

C. Rizkallah, “An Axiomatic Characterization of the Single-Source Shortest
Path Problem”, §1 (non-negative edge costs), gives the source condition
and edge triangle inequalities behind a distance-label certificate.
https://www.isa-afp.org/browser_info/current/AFP/ShortestPath/outline.pdf#page=2

## Differences from the standard

* Days uses a fixed, undirected switch graph. Every switch link costs one.
  Parallel links induce the same adjacency. Traversing a loop costs one.
  The endpoints here are the attachment switches, excluding host links.
* The compiler picks one path for each requested pair. Any minimum-cost
  path qualifies, independent of enumeration, worker count, cache hits
  or the order in which equally distant switches were visited. There are
  no link-state advertisements, protocol areas or next-hop sets here.
* The compiler takes the first minimum-hop path in a fixed search order.
  Flows between the same switches share that path. Over all pairs of edge
  switches in different pods, the default FatTree uses only 2 of 4 cores
  at k = 4 and 2 of 9 at k = 6. Minimum cost leaves this choice open.
* Only the two endpoints need tight distance labels. A real walk supplies
  the upper bound. Other labels can be lower bounds. For disconnection a
  cut separates the endpoints with no edge crossing it.
-/

namespace ShortestSpec

structure Graph where
  size : Nat
  links : List (Nat × Nat)

def Graph.Edge (g : Graph) (a b : Nat) : Prop :=
  (a, b) ∈ g.links ∨ (b, a) ∈ g.links

/-- Vertices include both endpoints. A route to the same switch costs zero. -/
inductive Walk (g : Graph) : Nat → Nat → List Nat → Prop where
  | single {v} : v < g.size → Walk g v v [v]
  | step {u v t tail} : u < g.size → g.Edge u v → Walk g v t tail → Walk g u t (u :: tail)

def Minimum (g : Graph) (s t hops : Nat) : Prop :=
  ∀ path, Walk g s t path → hops ≤ path.length - 1

def Shortest (g : Graph) (s t : Nat) (path : List Nat) : Prop :=
  Walk g s t path ∧ Minimum g s t (path.length - 1)

def Disconnected (g : Graph) (s t : Nat) : Prop :=
  ∀ path, ¬ Walk g s t path

/-- Requests and outputs are aligned in submission order, including repeated pairs. -/
def Answer (g : Graph) (s t : Nat) : Option (List Nat) → Prop
  | some path => Shortest g s t path
  | none => Disconnected g s t

def Table (g : Graph) (requests : List (Nat × Nat)) (answers : List (Option (List Nat))) : Prop :=
  List.Forall₂ (fun p => Answer g p.1 p.2) requests answers

/-- A local inequality on each orientation of each link. With unit cost this
bounds path length from below. With zero cost the labels are constant on
each connected component. This is evidence for an answer, separate from
its definition in terms of all possible walks. -/
structure Labels (g : Graph) (s t goal cost : Nat) (label : Nat → Nat) : Prop where
  source : label s = 0
  target : label t = goal
  edge : ∀ u v, g.Edge u v → label v ≤ label u + cost

end ShortestSpec
