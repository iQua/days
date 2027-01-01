import Proof.Pfc.Control

/-!
# Static PFC dependencies in Days

IEEE Std 802.1Qbb-2011, §§8.6.8 and 36.1.3.2, concerns transmission
selection at a priority. A packet still waiting after one controlled
link can require service on the next controlled link. Taking these
two resources in order gives the channel dependency relation of
[Dally and Seitz (1987), §II and Theorem 1](https://authors.library.caltech.edu/records/vqrey-g1h07).
We use only the finite graph criterion.

The Days rule is in days-gpu `plans/mechanism-api-v1.md` lines 138–139 and
`evidence/P10c/pfc-deadlock.md`, “Dependency graph”. In a checkpoint, generic
feedback follows the reverse route at the data priority (the priorities of
acknowledgments are in `docs/content/docs/network/pfc.mdx`, “Step by step”),
with the reverse-route suffix worked out in
`executor/tests/pfc_semantics/feedback.rs`, the AB → BC → CA example.

## Differences from the standard

* Days uses controller-specific XOFF/XON assignments at threshold
  edges. There are no pause quanta, refreshes or expiry timers.
* Days refuses circular dependencies at validation. Both declared
  directions count even for a stopped source. The dedicated control
  lane carries no service dependency.
* Generic feedback already in the image uses the data priority on
  the reverse path. The hop about to be selected can still depend
  on its incoming link. Earlier services are finished.

Acyclicity is a static admission condition. The claim does not
include global losslessness, a recovery bound or eventual delivery.
-/

namespace PfcControl.Scope

/-- A controlled directed link and priority. -/
abbrev Vertex := Nat × Nat
abbrev Graph := Vertex → Vertex → Bool

structure Path where
  route : List Nat
  priority : Nat
  reverse : List Nat
  feedback : Nat
  generic : List Nat

/-- Can service at the target of this pair still be required?
The index is that of its incoming hop, starting at zero. -/
def uses (route : List Nat) (priority first : Nat) (a b : Vertex) : Bool :=
  a.2 == priority && b.2 == priority &&
    route.zipIdx.any fun (link, i) =>
      decide (first ≤ i + 1) && link == a.1 && route[i + 1]? == some b.1

def Path.edge (p : Path) (a b : Vertex) : Bool :=
  uses p.route p.priority 0 a b || uses p.reverse p.feedback 0 a b ||
    p.generic.any (fun first => uses p.reverse p.priority first a b)

def relation (paths : List Path) : Graph :=
  fun a b => paths.any fun path => path.edge a b

/-- Reference decision by finite enumeration. Only declared vertices
participate. A cycle is present exactly when a nonempty subset exists
in which every vertex has a predecessor in that subset. -/
def subsets : List Vertex → List (List Vertex)
  | [] => [[]]
  | v :: vs =>
    let rest := subsets vs
    rest ++ rest.map (v :: ·)

def accepts (controlled : List Vertex) (g : Graph) : Bool :=
  (subsets controlled).all fun xs =>
    xs.isEmpty || xs.any (fun b => !(xs.any (fun a => g a b)))

/-- A strict rank is another certificate for the same finite rule. -/
def Ranked (vs : List Vertex) (g : Graph) : Prop :=
  ∃ rank : Vertex → Nat, ∀ a ∈ vs, ∀ b ∈ vs, g a b → rank a < rank b

end PfcControl.Scope
