import Proof.Spray.Spec

/-!
# Worked cases of the way back under spraying

The ACK or NACK of a packet takes the path of that packet, reversed (UE 1.0.2 §§3.5.12.2 and 3.5.12.7). They are test vectors
for Days and ns.py. The numbers of the switches are worked out by hand from the topology. The values that a hash gives come
from a separate program, written from `splitmix64.c` and from the words in the header of `Spec.lean`.

**The fat tree** has k = 4: edge switches 0 to 7, aggregation switches 8 to 15, cores 16 to 19, two of each layer per pod. Edge
switch 0 is in pod 0 (aggregation switches 8 and 9), edge switch 5 in pod 2 (12 and 13). Path `2g + c` goes through aggregation
switch `g` of both pods and through core `16 + 2g + c`. With two hosts on each edge switch, host `h` is on edge switch `h mod 8`.
**The rail fabric** has leaves 0 and 1 and spines 2 to 5, and path `r` goes through spine `2 + r`. It has two servers with two GPUs
each, and GPU `h` is on leaf `h mod 2`. The seed of the scenario is 7.

If all feedback took the first path, every list for the tree would be `[5, 12, 16, 8, 0]` and every one for the rail fabric
`[1, 2, 0]`.
-/

namespace SpraySpec.Examples

open RailSpec (Node)

def tree : Fabric := .fatTree { k := 4 }
def rail : Fabric := .rail 2 4

/-- Two flows from edge switch 0 to edge switch 5: from host 0 to host 5, and from host 8 to host 13. -/
def treeA : Nat := flowKey 7 1 dirForward 0 5
def treeB : Nat := flowKey 7 2 dirForward 8 13

/-- Two flows from leaf 0 to leaf 1: from host 0 to host 1, and from host 2 to host 3. -/
def railA : Nat := flowKey 7 1 dirForward 0 1
def railB : Nat := flowKey 7 2 dirForward 2 3

/-- The switches that the ACK of send `j` passes, in the modes without memory. There are 4 paths and 8 entropy values. -/
def back (f : Fabric) (mode : SprayMode) (key dst j : Nat) : Option (List Nat) :=
  (match mode with
    | .random => selectRandom 7 key 4 j
    | .permute => selectPermute 7 key 4 j
    | .ecmp | .feedback => selectEcmp 7 key 8 j).bind fun (choice, _) => f.feedbackSwitchPath mode 7 key 0 dst choice

/-- The same in the mode `feedback`, where the sender holds back the values in `held` until 1,000 ns. It sends at 500 ns, and
ignores the holds if half of the values are held. -/
def backHeld (f : Fabric) (key dst cursor : Nat) (held : List Nat) : Option (List Nat) :=
  (selectFeedback 7 key 8 50 500 ⟨cursor, cursor, fun ev => if ev ∈ held then 1000 else 0⟩).bind fun (choice, _) =>
    f.feedbackSwitchPath .feedback 7 key 0 dst choice

/-! ## The rule -/

/-- 1. A packet from host 0 to host 5 with path 3 = 2 · 1 + 1: up through aggregation switch 9 to core 19, down through 13. Its
ACK passes 13, 19 and 9. -/
example :
    tree.packetLinks .permute 7 treeA 0 5 0 5 3 = some
      [(.host 0, .switch 0), (.switch 0, .switch 9), (.switch 9, .switch 19), (.switch 19, .switch 13),
        (.switch 13, .switch 5), (.switch 5, .host 5)] ∧
    tree.feedbackLinks .permute 7 treeA 0 5 0 5 3 = some
      [(.host 5, .switch 5), (.switch 5, .switch 13), (.switch 13, .switch 19), (.switch 19, .switch 9),
        (.switch 9, .switch 0), (.switch 0, .host 0)] := by decide

/-- 2. A packet from host 0 to host 1 of the rail fabric with path 2: through spine 4, and so does its ACK. -/
example :
    rail.packetLinks .random 7 railA 0 1 0 1 2 = some
      [(.host 0, .switch 0), (.switch 0, .switch 4), (.switch 4, .switch 1), (.switch 1, .host 1)] ∧
    rail.feedbackLinks .random 7 railA 0 1 0 1 2 = some
      [(.host 1, .switch 1), (.switch 1, .switch 4), (.switch 4, .switch 0), (.switch 0, .host 0)] := by decide

/-- 3. In all four modes and for every value, the links back are the links of the packet, in reverse order and each turned
round. -/
example : ∀ mode ∈ [SprayMode.random, .permute, .ecmp, .feedback], ∀ value < 8,
    tree.feedbackLinks mode 7 treeA 0 5 0 5 value =
      (tree.packetLinks mode 7 treeA 0 5 0 5 value).map (fun ls => (ls.map Prod.swap).reverse) ∧
    rail.feedbackLinks mode 7 railA 0 1 0 1 value =
      (rail.packetLinks mode 7 railA 0 1 0 1 value).map (fun ls => (ls.map Prod.swap).reverse) := by decide +kernel

/-! ## The ACKs of the first four packets, in each mode -/

/-- 4. Fat tree, `random`: paths 0, 3, 1, 2. -/
example : (List.range 4).map (back tree .random treeA 5) =
    [some [5, 12, 16, 8, 0], some [5, 13, 19, 9, 0], some [5, 12, 17, 8, 0], some [5, 13, 18, 9, 0]] := by decide +kernel

/-- 5. Fat tree, `permute`: paths 2, 3, 0, 1. The ACKs of one pass use every path once, as the packets do. -/
example : (List.range 4).map (back tree .permute treeA 5) =
    [some [5, 13, 18, 9, 0], some [5, 13, 19, 9, 0], some [5, 12, 16, 8, 0], some [5, 12, 17, 8, 0]] := by decide +kernel

/-- 6. Fat tree, `ecmp`: the values 6, 7, 0, 1. The switches send them over the paths 2, 3, 1, 1. -/
example : (List.range 4).map (back tree .ecmp treeA 5) =
    [some [5, 13, 18, 9, 0], some [5, 13, 19, 9, 0], some [5, 12, 17, 8, 0], some [5, 12, 17, 8, 0]] := by decide +kernel

/-- 7. Fat tree, `feedback`, no value held: as `ecmp`. -/
example : (List.range 4).map (backHeld tree treeA 5 · []) =
    [some [5, 13, 18, 9, 0], some [5, 13, 19, 9, 0], some [5, 12, 17, 8, 0], some [5, 12, 17, 8, 0]] := by decide +kernel

/-- 8. Fat tree, `feedback`, value 6 is held after a mark. The first packet takes value 7 and path 3, and its ACK comes back
through core 19. -/
example : backHeld tree treeA 5 0 [6] = some [5, 13, 19, 9, 0] := by decide +kernel

/-- 9. Rail fabric, `random`: paths 2, 0, 0, 2. -/
example : (List.range 4).map (back rail .random railA 1) =
    [some [1, 4, 0], some [1, 2, 0], some [1, 2, 0], some [1, 4, 0]] := by decide +kernel

/-- 10. Rail fabric, `permute`: paths 2, 3, 0, 1. -/
example : (List.range 4).map (back rail .permute railA 1) =
    [some [1, 4, 0], some [1, 5, 0], some [1, 2, 0], some [1, 3, 0]] := by decide +kernel

/-- 11. Rail fabric, `ecmp`: the values 2, 3, 4, 5. The leaf sends them over the paths 3, 3, 3, 1. -/
example : (List.range 4).map (back rail .ecmp railA 1) =
    [some [1, 5, 0], some [1, 5, 0], some [1, 5, 0], some [1, 3, 0]] := by decide +kernel

/-- 12. Rail fabric, `feedback`: as `ecmp` without a hold. With the values 2, 3 and 4 held, the first packet takes value 5, and
its ACK comes back through spine 3. -/
example : (List.range 4).map (backHeld rail railA 1 · []) =
      [some [1, 5, 0], some [1, 5, 0], some [1, 5, 0], some [1, 3, 0]] ∧
    backHeld rail railA 1 0 [2, 3, 4] = some [1, 3, 0] := by decide +kernel

/-! ## Two flows between the same two switches -/

/-- 13. The ACKs of the first packets of two flows come back through cores 18 and 16 of the tree, and through spines 4 and 2 of
the rail fabric. -/
example :
    back tree .permute treeA 5 0 = some [5, 13, 18, 9, 0] ∧ back tree .permute treeB 5 0 = some [5, 12, 16, 8, 0] ∧
    back rail .random railA 1 0 = some [1, 4, 0] ∧ back rail .random railB 1 0 = some [1, 2, 0] := by decide +kernel

/-- 14. The same for the third packets in the mode `ecmp`: cores 17 and 18, and spines 5 and 4. -/
example :
    back tree .ecmp treeA 5 2 = some [5, 12, 17, 8, 0] ∧ back tree .ecmp treeB 5 2 = some [5, 13, 18, 9, 0] ∧
    back rail .ecmp railA 1 2 = some [1, 5, 0] ∧ back rail .ecmp railB 1 2 = some [1, 4, 0] := by decide +kernel

/-! ## Short paths, and values that no packet carries -/

/-- 15. In one pod there are two paths, each with one aggregation switch. Under one switch there is only that switch. -/
example : tree.feedbackSwitchPath .permute 7 treeA 0 1 1 = some [1, 9, 0] ∧
    tree.feedbackSwitchPath .permute 7 treeA 0 0 0 = some [0] ∧
    rail.feedbackSwitchPath .ecmp 7 railA 1 1 6 = some [1] := by decide

/-- 16. A path number that does not exist gives no way back. -/
example : tree.feedbackSwitchPath .random 7 treeA 0 5 4 = none ∧
    rail.feedbackSwitchPath .permute 7 railA 0 1 4 = none := by decide

/-! ## The channels of a flow -/

/-- 17. A flow with feedback can use every candidate path in both directions. On the rail fabric these are 4 paths with 4 links
each way. So the declared channels must contain the ones of every ACK. -/
example : (rail.flowUnionChannels 0 1 0 1 false).length = 16 ∧ (rail.flowUnionChannels 0 1 0 1 true).length = 32 ∧
    ∀ path < 4, (rail.feedbackLinks .permute 7 railA 0 1 0 1 path).map
      (fun ls => decide (∀ channel ∈ routeChannels 0 ls, channel ∈ rail.flowUnionChannels 0 1 0 1 true)) = some true := by
  decide +kernel

/-- 18. The same on the fat tree: 4 paths with 6 links each way. -/
example : (tree.flowUnionChannels 0 5 0 5 true).length = 48 ∧
    ∀ path < 4, (tree.feedbackLinks .permute 7 treeA 0 5 0 5 path).map
      (fun ls => decide (∀ channel ∈ routeChannels 0 ls, channel ∈ tree.flowUnionChannels 0 5 0 5 true)) = some true := by
  decide +kernel

end SpraySpec.Examples
