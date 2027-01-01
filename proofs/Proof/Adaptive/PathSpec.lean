import Proof.Adaptive.Cut

/-! # Physical links and the part of a path already fixed by this packet -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open SprayProof (decodedLinks)
open RailSpec (Node)

abbrev EndsOf := event.LinkId → Node × Node

/-- Host identities in the fabric tables are dense slots. Unused link numbers
can be mapped to a pair of hosts. There is one cable per ordered pair. -/
structure Wiring (f : spray.SprayFabric) (ep : EndsOf) : Prop where
  shape : Shape f
  wired : SprayProof.FabricWired f ep
  unique : ∀ {a b x s}, ep a = (x, .switch s) → ep b = (x, .switch s) → a = b

/-- Ordered in the direction in which the packet travels. -/
structure Ends where
  src : Usize
  dst : Usize
  first : U32
  last : U32

def Ends.attached (e : Ends) (f : spray.SprayFabric) : Prop :=
  f.host_switch.val[e.src.val]? = some e.first ∧
  f.host_switch.val[e.dst.val]? = some e.last

/-- The origin sets rank zero. After the first cross-pod decision the low
digit is still zero and the packet visits the selected aggregation switch.
This is a history condition on a restored packet. -/
inductive Pending (f : spray.SprayFabric) (e : Ends) : U32 → U32 → Nat → Prop
  | leaf (different : e.first ≠ e.last) : Pending f e e.first 0#u32 1
  | aggregation (s r : U32) (g : Nat) (tree : f.kind = .FatTree)
      (cross : e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val)
      (digit : g < f.param_b.val)
      (here : s.val = f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + g)
      (prior : r.val = g * f.param_b.val) : Pending f e s r 2

def candidates (f : spray.SprayFabric) (s d : U32) :=
  AdaptiveSpec.nextHops (model f) s.val d.val

/-- The position refers to the ordered list of the specification. -/
def UplinkClaim : Prop :=
  ∀ {f ep} {s d p : U32}, Wiring f ep → 1 < (candidates f s d).length →
    p.val ∈ candidates f s d →
    ∃ i l, adaptive.uplink_position f s p = ok i ∧
      (candidates f s d)[i.val]? = some p.val ∧
      adaptive.uplink f s p = ok (some l) ∧ ep l = (.switch s.val, .switch p.val)

/-- Equality is on link IDs, including the host link. It is independent of
which other links the decoder would use after the deciding switch. -/
structure Refined (f : spray.SprayFabric) (ep : EndsOf) (e : Ends)
    (s r p r' : U32) (hop : Nat) : Prop where
  ran : adaptive.refine f s e.last r p = ok r'
  monotone : r.val ≤ r'.val
  links : ∃ before after l,
    spray.decode_path_links f e.src e.dst r = ok (some before) ∧
    spray.decode_path_links f e.src e.dst r' = ok (some after) ∧
    adaptive.uplink f s p = ok (some l) ∧ ep l = (.switch s.val, .switch p.val) ∧
    (decodedLinks after)[hop]? = some l ∧
    (decodedLinks after).take hop = (decodedLinks before).take hop
  next : hop = 1 → f.kind = .FatTree →
    e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val → Pending f e p r' 2

def RefineClaim : Prop :=
  ∀ {f ep e s r hop} {p : U32}, Wiring f ep → Ends.attached e f → Pending f e s r hop →
    1 < (candidates f s e.last).length → p.val ∈ candidates f s e.last →
    ∃ r', Refined f ep e s r p r' hop

end AdaptiveProof
