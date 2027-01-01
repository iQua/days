import Proof.Dispatch.PathCommit
import Proof.Dispatch.PortInventory
import Proof.Dispatch.Route
import Proof.Spray.Path

/-! # The common part of two decoded paths

A prefix of links determines all the LPs that transmit over those links.
We also retain the LP at the end of the prefix. Two routes can agree on
this LP while giving it different outgoing links. This is exactly the
distinction needed at an adaptive switch. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std RustTime SprayProof Route

abbrev Path := spray.DecodedPath
abbrev Network := image.SimulationImage

def sources (net : Network) (path : Path) : List Nat :=
  (decodedLinks path).map fun id => (sourceOf net.links.deref id).val

/-- The number of determined links. A missing node is beyond the last
    hop, as for the terminal host. -/
def span (net : Network) (path : Path) : Scope → Nat
  | .origin => 1
  | .incoming n => (sources net path).idxOf n
  | .outgoing n => (sources net path).idxOf n + 1

structure Simple (net : Network) (path : Path) : Prop where
  distinct : (sources net path).Nodup
  /-- Every named link exists at its own index. -/
  linked : ∀ id ∈ decodedLinks path, ∃ l, net.links.val[id.val]? = some l ∧ l.id = id
  /-- Only the first link may leave a host. -/
  host : ∀ n ∈ net.nodes.val, n.kind = .Host → n.id.val ∈ sources net path →
    (sources net path).idxOf n.id.val = 0

structure Prefix (net : Network) (x y : Path) (len : Nat) : Prop where
  links : (decodedLinks x).take len = (decodedLinks y).take len
  targets : (sources net x).take (len + 1) = (sources net y).take (len + 1)

structure Common (net : Network) (k : Scope) (x y : Path) : Prop where
  left : Simple net x
  right : Simple net y
  length : span net x k = span net y k
  same : Prefix net x y (span net x k)

/-- A nontrivial change is possible only for two sprayed paths under
    Adaptive. Every other route stays equal, including a static route. -/
def Shares (net : Network) (k : Scope) (u v : Option Path) : Prop :=
  Routing.adaptive net = true ∧ ∃ x y, u = some x ∧ v = some y ∧ Common net k x y

variable {net : Network} {k : Scope} {x y z : Path} {j i : Nat} {u v : Option Path}

theorem unchanged (off : Routing.adaptive net = false)
    (agree : Matches (Shares net) k u v) : u = v :=
  agree.resolve_right fun h => Bool.noConfusion (off.symm.trans h.1)

theorem Prefix.take (h : Prefix net x y j) (le : i ≤ j) : Prefix net x y i where
  links := by simpa [List.take_take, Nat.min_eq_left le] using congrArg (List.take i) h.links
  targets := by
    simpa [List.take_take, Nat.min_eq_left (Nat.succ_le_succ le)] using congrArg (List.take (i+1)) h.targets

theorem Common.trans (a : Common net k x y) (b : Common net k y z) : Common net k x z where
  left := a.left
  right := b.right
  length := a.length.trans b.length
  same := ⟨a.same.links.trans (by rw [a.length]; exact b.same.links),
    a.same.targets.trans (by rw [a.length]; exact b.same.targets)⟩

theorem extend (on : Routing.adaptive net = true) (a : Matches (Shares net) k u (some x))
    (b : Common net k x y) : Matches (Shares net) k u (some y) := by
  right
  rcases a with rfl | ⟨_, z, w, rfl, eq, prior⟩
  · exact ⟨on, x, y, rfl, rfl, b⟩
  · cases eq
    exact ⟨on, z, y, rfl, rfl, prior.trans b⟩

end DispatchProof.Trip
