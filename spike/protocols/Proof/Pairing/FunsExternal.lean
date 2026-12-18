module
public import Proof.Pairing.Types
@[expose] public section

namespace RustPairing
open Aeneas.Std Result

namespace alloc.collections.btree.map

/-- Extensional BTreeMap indexing, with a panic on a missing key. On a
    valid map each borrowed key is unique, and the supplied comparator is
    pure and total. The search order is immaterial. -/
def indexBy {K Q V : Type} (borrow : core.borrow.Borrow K Q) (order : core.cmp.Ord Q) (q : Q) :
    List (K × V) → Result V
  | [] => fail .panic
  | (key, v) :: rest => do
    let k ← borrow.borrow key
    let c ← order.cmp k q
    if c == .eq then ok v else indexBy borrow order q rest

def BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index {K Q V A : Type}
    (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (map : BTreeMap K V A)
    (q : Q) : Result V := indexBy borrow order q map

end alloc.collections.btree.map
end RustPairing
