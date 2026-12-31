import Proof.FatTree.Builder
import Proof.FatTree.Hash

/-! CI lowers `tests/fixtures/fat_tree_witness.toml`, a fresh k = 4 FatTree with two hosts per edge
switch and every flow on `FatTreeEcmp`: explicit flows on one edge switch, within a pod and across
pods with each transport (constant, TCP Reno and CUBIC, RoCE with DCQCN and a variable
window, line-rate RoCE with a fixed window), byte and duration termination and a duplicate; flow
sets with random, SwitchOffsetHalf and SameSwitchNext pairing; a two-channel ring AllGather across
pods after a compute stage; and a line-rate RoCE SendRecv. The test reads the builder's cables and
hosts, every flow's semantic key fields and the image's forward and feedback links. This instance
proves the theorems' premises for exactly these inputs and invokes them: the builder's admission,
cables and hosts; the classifier's acceptance; the shipped seed of every routed flow's key; and the
shipped router over every flow. -/

namespace FatTreeWitness

open Aeneas Aeneas.Std Result FatTreeSpec FatTreeProof RailProof
open RailSpec (Node)

structure Capture where
  config : List Nat
  nodes : Nat
  hosts : List (List Nat)
  cables : List (List Nat)
  flows : List (List Nat)
  traffic : List (List Nat)
  routes : List (List (List (List Nat)))
  deriving Repr, DecidableEq

def captured : Capture where
  config := [4, 2, 23]
  nodes := 20
  hosts := [[0, 0],
          [1, 1],
          [2, 2],
          [3, 3],
          [4, 4],
          [5, 5],
          [6, 6],
          [7, 7],
          [8, 0],
          [9, 1],
          [10, 2],
          [11, 3],
          [12, 4],
          [13, 5],
          [14, 6],
          [15, 7]]
  cables := [[0, 8],
           [0, 9],
           [1, 8],
           [1, 9],
           [2, 10],
           [2, 11],
           [3, 10],
           [3, 11],
           [4, 12],
           [4, 13],
           [5, 12],
           [5, 13],
           [6, 14],
           [6, 15],
           [7, 14],
           [7, 15],
           [8, 16],
           [8, 17],
           [9, 18],
           [9, 19],
           [10, 16],
           [10, 17],
           [11, 18],
           [11, 19],
           [12, 16],
           [12, 17],
           [13, 18],
           [13, 19],
           [14, 16],
           [14, 17],
           [15, 18],
           [15, 19]]
  flows := [[1, 0, 1, 1, 2, 0],
          [1, 0, 1, 1, 2, 1],
          [1, 0, 8, 1, 0, 0],
          [1, 2, 13, 1, 1, 0],
          [1, 7, 15, 1, 3, 0],
          [1, 9, 6, 1, 0, 0],
          [1, 11, 4, 1, 3, 0],
          [1, 10, 15, 2, 4, 0, 0, 0, 0],
          [1, 9, 0, 2, 4, 0, 0, 0, 1],
          [1, 13, 5, 2, 4, 0, 0, 0, 2],
          [1, 3, 6, 2, 4, 0, 0, 0, 3],
          [1, 0, 8, 2, 16, 0, 2, 0, 0],
          [1, 1, 9, 2, 16, 0, 2, 0, 1],
          [1, 2, 10, 2, 16, 0, 2, 0, 2],
          [1, 3, 11, 2, 16, 0, 2, 0, 3],
          [1, 4, 12, 2, 16, 0, 2, 0, 4],
          [1, 5, 13, 2, 16, 0, 2, 0, 5],
          [1, 6, 14, 2, 16, 0, 2, 0, 6],
          [1, 7, 15, 2, 16, 0, 2, 0, 7],
          [1, 8, 0, 2, 16, 0, 2, 0, 8],
          [1, 9, 1, 2, 16, 0, 2, 0, 9],
          [1, 10, 2, 2, 16, 0, 2, 0, 10],
          [1, 11, 3, 2, 16, 0, 2, 0, 11],
          [1, 12, 4, 2, 16, 0, 2, 0, 12],
          [1, 13, 5, 2, 16, 0, 2, 0, 13],
          [1, 14, 6, 2, 16, 0, 2, 0, 14],
          [1, 15, 7, 2, 16, 0, 2, 0, 15],
          [1, 0, 4, 2, 16, 1, 1, 0, 0],
          [1, 1, 5, 2, 16, 1, 1, 0, 1],
          [1, 2, 6, 2, 16, 1, 1, 0, 2],
          [1, 3, 7, 2, 16, 1, 1, 0, 3],
          [1, 4, 0, 2, 16, 1, 1, 0, 4],
          [1, 5, 1, 2, 16, 1, 1, 0, 5],
          [1, 6, 2, 2, 16, 1, 1, 0, 6],
          [1, 7, 3, 2, 16, 1, 1, 0, 7],
          [1, 8, 12, 2, 16, 1, 1, 0, 8],
          [1, 9, 13, 2, 16, 1, 1, 0, 9],
          [1, 10, 14, 2, 16, 1, 1, 0, 10],
          [1, 11, 15, 2, 16, 1, 1, 0, 11],
          [1, 12, 8, 2, 16, 1, 1, 0, 12],
          [1, 13, 9, 2, 16, 1, 1, 0, 13],
          [1, 14, 10, 2, 16, 1, 1, 0, 14],
          [1, 15, 11, 2, 16, 1, 1, 0, 15],
          [1, 0, 5, 3, 4, 0, 1, 0, 0, 1],
          [1, 0, 5, 3, 4, 0, 1, 0, 0, 2],
          [1, 0, 5, 3, 4, 0, 1, 0, 0, 3],
          [1, 5, 10, 3, 4, 0, 1, 0, 1, 1],
          [1, 5, 10, 3, 4, 0, 1, 0, 1, 2],
          [1, 5, 10, 3, 4, 0, 1, 0, 1, 3],
          [1, 10, 15, 3, 4, 0, 1, 0, 2, 1],
          [1, 10, 15, 3, 4, 0, 1, 0, 2, 2],
          [1, 10, 15, 3, 4, 0, 1, 0, 2, 3],
          [1, 15, 0, 3, 4, 0, 1, 0, 3, 1],
          [1, 15, 0, 3, 4, 0, 1, 0, 3, 2],
          [1, 15, 0, 3, 4, 0, 1, 0, 3, 3],
          [1, 0, 15, 3, 4, 0, 1, 1, 0, 1],
          [1, 0, 15, 3, 4, 0, 1, 1, 0, 2],
          [1, 0, 15, 3, 4, 0, 1, 1, 0, 3],
          [1, 5, 0, 3, 4, 0, 1, 1, 1, 1],
          [1, 5, 0, 3, 4, 0, 1, 1, 1, 2],
          [1, 5, 0, 3, 4, 0, 1, 1, 1, 3],
          [1, 10, 5, 3, 4, 0, 1, 1, 2, 1],
          [1, 10, 5, 3, 4, 0, 1, 1, 2, 2],
          [1, 10, 5, 3, 4, 0, 1, 1, 2, 3],
          [1, 15, 10, 3, 4, 0, 1, 1, 3, 1],
          [1, 15, 10, 3, 4, 0, 1, 1, 3, 2],
          [1, 15, 10, 3, 4, 0, 1, 1, 3, 3],
          [1, 3, 12, 3, 2, 0, 3, 0, 0, 1],
          [0, 0, 0, 0],
          [0, 5, 5, 0],
          [0, 10, 10, 0],
          [0, 15, 15, 0]]
  traffic := [[0, 0, 1000, 0, 3000, 1],
            [0, 0, 1000, 0, 3000, 1],
            [0, 1000, 1000, 1, 5000, 0],
            [0, 80, 1000, 0, 4000, 4, 2000000000, 100000000, 100000000000, 50000000, 100000000, 36028797018963968, 1000, 4000, 900000, 1, 0, 0, 80, 6, 0, 1, 500000, 1, 64, 0, 0],
            [0, 0, 1000, 0, 4000, 5, 3, 0, 1, 500000, 1, 64, 16000, 0],
            [1000, 0, 1000, 0, 5000, 2],
            [0, 80, 1000, 0, 4000, 4, 2000000000, 100000000, 100000000000, 50000000, 100000000, 36028797018963968, 1000, 4000, 900000, 2, 1, 0, 80, 5, 1000000, 1, 50000, 1, 64, 32000, 1],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 1000, 1000, 0, 2000, 0],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 16000, 1],
            [0, 0, 1000, 0, 4000, 5, 4, 2000000, 1, 500000, 1, 64, 0, 0],
            [],
            [],
            [],
            []]
  routes := [[[[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 1], [1, 1, 0, 1]], [[0, 1, 1, 1], [1, 1, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 1], [1, 1, 0, 1]], [[0, 1, 1, 1], [1, 1, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 0, 8]], [[0, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 2, 1, 2], [1, 2, 1, 11], [1, 11, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 13]], [[0, 13, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 11], [1, 11, 1, 2], [1, 2, 0, 2]]],
           [[[0, 7, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 0, 7]]],
           [[[0, 9, 1, 1], [1, 1, 1, 8], [1, 8, 1, 16], [1, 16, 1, 14], [1, 14, 1, 6], [1, 6, 0, 6]], [[0, 6, 1, 6], [1, 6, 1, 14], [1, 14, 1, 16], [1, 16, 1, 8], [1, 8, 1, 1], [1, 1, 0, 9]]],
           [[[0, 11, 1, 3], [1, 3, 1, 11], [1, 11, 1, 19], [1, 19, 1, 13], [1, 13, 1, 4], [1, 4, 0, 4]], [[0, 4, 1, 4], [1, 4, 1, 13], [1, 13, 1, 19], [1, 19, 1, 11], [1, 11, 1, 3], [1, 3, 0, 11]]],
           [[[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]]],
           [[[0, 9, 1, 1], [1, 1, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 1], [1, 1, 0, 9]]],
           [[[0, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 0, 13]]],
           [[[0, 3, 1, 3], [1, 3, 1, 11], [1, 11, 1, 19], [1, 19, 1, 15], [1, 15, 1, 6], [1, 6, 0, 6]], [[0, 6, 1, 6], [1, 6, 1, 15], [1, 15, 1, 19], [1, 19, 1, 11], [1, 11, 1, 3], [1, 3, 0, 3]]],
           [[[0, 0, 1, 0], [1, 0, 0, 8]], [[0, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 1, 1, 1], [1, 1, 0, 9]], [[0, 9, 1, 1], [1, 1, 0, 1]]],
           [[[0, 2, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 0, 2]]],
           [[[0, 3, 1, 3], [1, 3, 0, 11]], [[0, 11, 1, 3], [1, 3, 0, 3]]],
           [[[0, 4, 1, 4], [1, 4, 0, 12]], [[0, 12, 1, 4], [1, 4, 0, 4]]],
           [[[0, 5, 1, 5], [1, 5, 0, 13]], [[0, 13, 1, 5], [1, 5, 0, 5]]],
           [[[0, 6, 1, 6], [1, 6, 0, 14]], [[0, 14, 1, 6], [1, 6, 0, 6]]],
           [[[0, 7, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 0, 7]]],
           [[[0, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 0, 8]]],
           [[[0, 9, 1, 1], [1, 1, 0, 1]], [[0, 1, 1, 1], [1, 1, 0, 9]]],
           [[[0, 10, 1, 2], [1, 2, 0, 2]], [[0, 2, 1, 2], [1, 2, 0, 10]]],
           [[[0, 11, 1, 3], [1, 3, 0, 3]], [[0, 3, 1, 3], [1, 3, 0, 11]]],
           [[[0, 12, 1, 4], [1, 4, 0, 4]], [[0, 4, 1, 4], [1, 4, 0, 12]]],
           [[[0, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 0, 13]]],
           [[[0, 14, 1, 6], [1, 6, 0, 6]], [[0, 6, 1, 6], [1, 6, 0, 14]]],
           [[[0, 15, 1, 7], [1, 7, 0, 7]], [[0, 7, 1, 7], [1, 7, 0, 15]]],
           [[[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 12], [1, 12, 1, 4], [1, 4, 0, 4]], [[0, 4, 1, 4], [1, 4, 1, 12], [1, 12, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 1, 1, 1], [1, 1, 1, 9], [1, 9, 1, 18], [1, 18, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 18], [1, 18, 1, 9], [1, 9, 1, 1], [1, 1, 0, 1]]],
           [[[0, 2, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 6], [1, 6, 0, 6]], [[0, 6, 1, 6], [1, 6, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 2]]],
           [[[0, 3, 1, 3], [1, 3, 1, 11], [1, 11, 1, 19], [1, 19, 1, 15], [1, 15, 1, 7], [1, 7, 0, 7]], [[0, 7, 1, 7], [1, 7, 1, 15], [1, 15, 1, 19], [1, 19, 1, 11], [1, 11, 1, 3], [1, 3, 0, 3]]],
           [[[0, 4, 1, 4], [1, 4, 1, 12], [1, 12, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 12], [1, 12, 1, 4], [1, 4, 0, 4]]],
           [[[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 18], [1, 18, 1, 9], [1, 9, 1, 1], [1, 1, 0, 1]], [[0, 1, 1, 1], [1, 1, 1, 9], [1, 9, 1, 18], [1, 18, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]]],
           [[[0, 6, 1, 6], [1, 6, 1, 14], [1, 14, 1, 16], [1, 16, 1, 10], [1, 10, 1, 2], [1, 2, 0, 2]], [[0, 2, 1, 2], [1, 2, 1, 10], [1, 10, 1, 16], [1, 16, 1, 14], [1, 14, 1, 6], [1, 6, 0, 6]]],
           [[[0, 7, 1, 7], [1, 7, 1, 15], [1, 15, 1, 19], [1, 19, 1, 11], [1, 11, 1, 3], [1, 3, 0, 3]], [[0, 3, 1, 3], [1, 3, 1, 11], [1, 11, 1, 19], [1, 19, 1, 15], [1, 15, 1, 7], [1, 7, 0, 7]]],
           [[[0, 8, 1, 0], [1, 0, 1, 9], [1, 9, 1, 18], [1, 18, 1, 13], [1, 13, 1, 4], [1, 4, 0, 12]], [[0, 12, 1, 4], [1, 4, 1, 13], [1, 13, 1, 18], [1, 18, 1, 9], [1, 9, 1, 0], [1, 0, 0, 8]]],
           [[[0, 9, 1, 1], [1, 1, 1, 9], [1, 9, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 13]], [[0, 13, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 9], [1, 9, 1, 1], [1, 1, 0, 9]]],
           [[[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 17], [1, 17, 1, 14], [1, 14, 1, 6], [1, 6, 0, 14]], [[0, 14, 1, 6], [1, 6, 1, 14], [1, 14, 1, 17], [1, 17, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]]],
           [[[0, 11, 1, 3], [1, 3, 1, 11], [1, 11, 1, 19], [1, 19, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 19], [1, 19, 1, 11], [1, 11, 1, 3], [1, 3, 0, 11]]],
           [[[0, 12, 1, 4], [1, 4, 1, 13], [1, 13, 1, 19], [1, 19, 1, 9], [1, 9, 1, 0], [1, 0, 0, 8]], [[0, 8, 1, 0], [1, 0, 1, 9], [1, 9, 1, 19], [1, 19, 1, 13], [1, 13, 1, 4], [1, 4, 0, 12]]],
           [[[0, 13, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 9], [1, 9, 1, 1], [1, 1, 0, 9]], [[0, 9, 1, 1], [1, 1, 1, 9], [1, 9, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 13]]],
           [[[0, 14, 1, 6], [1, 6, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 6], [1, 6, 0, 14]]],
           [[[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 3], [1, 3, 0, 11]], [[0, 11, 1, 3], [1, 3, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]]],
           [[[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]]],
           [[[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]]],
           [[[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 17], [1, 17, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 17], [1, 17, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]]],
           [[[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 16], [1, 16, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 16], [1, 16, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]]],
           [[[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 17], [1, 17, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 17], [1, 17, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]]],
           [[[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]]],
           [[[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]]],
           [[[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 19], [1, 19, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 19], [1, 19, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]]],
           [[[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]]],
           [[[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]]],
           [[[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]], [[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]]],
           [[[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 17], [1, 17, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 17], [1, 17, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]]],
           [[[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 16], [1, 16, 1, 8], [1, 8, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 8], [1, 8, 1, 16], [1, 16, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]]],
           [[[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 9], [1, 9, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 9], [1, 9, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]]],
           [[[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]]],
           [[[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 16], [1, 16, 1, 12], [1, 12, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 12], [1, 12, 1, 16], [1, 16, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]]],
           [[[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 19], [1, 19, 1, 13], [1, 13, 1, 5], [1, 5, 0, 5]], [[0, 5, 1, 5], [1, 5, 1, 13], [1, 13, 1, 19], [1, 19, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]]],
           [[[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]]],
           [[[0, 15, 1, 7], [1, 7, 1, 14], [1, 14, 1, 17], [1, 17, 1, 10], [1, 10, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 10], [1, 10, 1, 17], [1, 17, 1, 14], [1, 14, 1, 7], [1, 7, 0, 15]]],
           [[[0, 15, 1, 7], [1, 7, 1, 15], [1, 15, 1, 18], [1, 18, 1, 11], [1, 11, 1, 2], [1, 2, 0, 10]], [[0, 10, 1, 2], [1, 2, 1, 11], [1, 11, 1, 18], [1, 18, 1, 15], [1, 15, 1, 7], [1, 7, 0, 15]]],
           [[[0, 3, 1, 3], [1, 3, 1, 10], [1, 10, 1, 17], [1, 17, 1, 12], [1, 12, 1, 4], [1, 4, 0, 12]], [[0, 12, 1, 4], [1, 4, 1, 12], [1, 12, 1, 17], [1, 17, 1, 10], [1, 10, 1, 3], [1, 3, 0, 3]]],
           [[], []],
           [[], []],
           [[], []],
           [[], []]]


deriving instance DecidableEq for FatTreeSpec.Dcqcn
deriving instance DecidableEq for FatTreeSpec.Swift
deriving instance DecidableEq for FatTreeSpec.Falcon
deriving instance DecidableEq for FatTreeSpec.Control
deriving instance DecidableEq for FatTreeSpec.Recovery
deriving instance DecidableEq for FatTreeSpec.Roce
deriving instance DecidableEq for FatTreeSpec.Termination
deriving instance DecidableEq for FatTreeSpec.Kind
deriving instance DecidableEq for FatTreeSpec.Traffic
deriving instance DecidableEq for FatTreeSpec.Pairing
deriving instance DecidableEq for FatTreeSpec.Key

def pair (xs : List Nat) : Nat × Nat := (xs[0]!, xs[1]!)

def endpoint (kind id : Nat) : Node := if kind = 0 then .host id else .switch id

def link (xs : List Nat) : Node × Node := (endpoint xs[0]! xs[1]!, endpoint xs[2]! xs[3]!)

def routesOf (c : Capture) : List (List (Node × Node) × List (Node × Node)) :=
  c.routes.map fun r => (r[0]!.map link, r[1]!.map link)

/-! ## The specification's keys, decoded from the captured fields -/

def dcqcnOf (w : List Nat) : Dcqcn :=
  ⟨w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, w[8]!, w[9]!, w[10]! = 1,
    w[12]!, w[13]!⟩

def trafficOf (t : List Nat) : Option Traffic :=
  match t with
  | d :: i :: s :: term :: v :: kind :: rest =>
    let termination : FatTreeSpec.Termination := if term = 0 then .bytes v else .duration v
    let k : Option Kind :=
      match kind with
      | 0 => some .constant
      | 1 => some (.reno false)
      | 2 => some (.cubic false)
      | 6 => some (.dctcp false)
      | 4 => some (.roce ⟨.dcqcn (dcqcnOf rest), rest[14]!, rest[15]!, rest[16]!, rest[17]! = 1,
          rest[18]!, rest[19]!, rest[20]! = 1, .goBackN⟩)
      | 5 => some (.roce ⟨.lineRate rest[0]!, rest[1]!, rest[2]!, rest[3]!, rest[4]! = 1, rest[5]!,
          rest[6]!, rest[7]! = 1, .goBackN⟩)
      | _ => none
    k.map fun k => ⟨d, i, s, termination, k⟩
  | _ => none

def pairingOf : Nat → Pairing
  | 1 => .switchOffsetHalf
  | 2 => .sameSwitchNext
  | _ => .random

def specKey (f t : List Nat) : Option Key :=
  (trafficOf t).bind fun T =>
    match f.drop 3 with
    | [1, p, dup] => some (.explicit f[1]! f[2]! p T dup)
    | [2, fc, p, pairing, dup, m] => some (.member fc p (pairingOf pairing) T dup m f[1]! f[2]!)
    | [3, fc, dup, phase, ch, rank, step] => some (.stage fc T dup phase ch rank step)
    | _ => none

def hashOf (c : Capture) (i : Nat) : Nat :=
  ((specKey (c.flows[i]!) (c.traffic[i]!)).map (·.hash c.config[2]!)).getD 0

/-! ## The shipped keys, rebuilt from the same fields -/

def w64 (n : Nat) : U64 :=
  UScalar.ofNatCore (n % 2 ^ 64) (by simp only [UScalarTy.U64_numBits_eq]; exact Nat.mod_lt _ (by decide))

def w32 (n : Nat) : U32 :=
  UScalar.ofNatCore (n % 2 ^ 32) (by simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_lt _ (by decide))

def w8 (n : Nat) : U8 :=
  UScalar.ofNatCore (n % 2 ^ 8) (by simp only [UScalarTy.U8_numBits_eq]; exact Nat.mod_lt _ (by decide))

open RustEndpoints.scenario.compile in
def rDcqcn (w : List Nat) : DcqcnTrafficKey where
  initial_rate_bps := w64 w[0]!
  minimum_rate_bps := w64 w[1]!
  maximum_rate_bps := w64 w[2]!
  additive_rate_bps := w64 w[3]!
  hyper_rate_bps := w64 w[4]!
  g_q63 := w64 w[5]!
  alpha_interval_ns := w64 w[6]!
  decrease_interval_ns := w64 w[7]!
  increase_interval_ns := w64 w[8]!
  fast_recovery_steps := w32 w[9]!
  clamp_target_rate := w[10]! = 1
  pacing_interval_ns := w64 w[12]!
  feedback_priority := w8 w[13]!

open RustEndpoints.scenario.compile in
/-- Flow `i`'s RoCE key, or a line-rate stand-in for a flow without one. -/
def rRoce (t : List Nat) : RoceTrafficKey :=
  match t.drop 5 with
  | 4 :: rest => ⟨.Dcqcn (rDcqcn rest), w64 rest[14]!, w64 rest[15]!, w64 rest[16]!, rest[17]! = 1,
      w64 rest[18]!, w64 rest[19]!, rest[20]! = 1, .GoBackN⟩
  | 5 :: rest => ⟨.LineRate (w8 rest[0]!), w64 rest[1]!, w64 rest[2]!, w64 rest[3]!, rest[4]! = 1,
      w64 rest[5]!, w64 rest[6]!, rest[7]! = 1, .GoBackN⟩
  | _ => ⟨.LineRate 0#u8, 0#u64, 0#u64, 0#u64, false, 0#u64, 0#u64, false, .GoBackN⟩

open RustEndpoints.scenario.compile in
/-- Flow `i`'s traffic key; a RoCE kind names entry `i` of the RoCE table. -/
def rTraffic (t : List Nat) (i : Nat) : TrafficKey where
  initial_delay_ns := w64 t[0]!
  interval_ns := w64 t[1]!
  packet_size_bytes := w64 t[2]!
  termination := if t[3]! = 0 then .Bytes (w64 t[4]!) else .DurationNs (w64 t[4]!)
  kind :=
    match t[5]! with
    | 0 => .Constant
    | 1 => .Tcp .Reno false
    | 2 => .Tcp .Cubic false
    | 6 => .Tcp .Dctcp false
    | _ => .Roce (w64 i)

def rPhase : Nat → RustEndpoints.days_executor.image.CollectivePhase
  | 0 => .ReduceScatter
  | 1 => .AllGather
  | 2 => .AllToAll
  | 4 => .Reduce
  | 5 => .Broadcast
  | _ => .SendRecv

def rPairing : Nat → RustEndpoints.topos.build.PairingPolicy
  | 1 => .SwitchOffsetHalf
  | 2 => .SameSwitchNext
  | _ => .Random

open RustEndpoints.scenario.compile in
/-- Flow `i`'s collective: its flow count and traffic, the rest unread by the seed. -/
def rCollective (f t : List Nat) (i : Nat) : CollectiveKey where
  issue_order := 0#u32
  algorithm := .AllGather
  flow_count := w64 f[4]!
  sources := alloc.vec.Vec.with_capacity _ 0#usize
  sinks := alloc.vec.Vec.with_capacity _ 0#usize
  priority := 0#u8
  traffic := rTraffic t i
  «name» := none
  after := none
  shape := none
  chunk := .EqualRemainderLast
  rendezvous := none

open RustEndpoints.scenario.compile in
def rKey (f t : List Nat) (i : Nat) : FlowKey :=
  match f.drop 3 with
  | [1, p, dup] => .Explicit ⟨w64 f[1]!, w64 f[2]!, w8 p, rTraffic t i⟩ (w64 dup)
  | [2, fc, p, pairing, dup, m] =>
    .SetMember ⟨w64 fc, w8 p, rTraffic t i, rPairing pairing⟩ (w64 dup) (w64 m) (w64 f[1]!)
      (w64 f[2]!)
  | [3, _, dup, phase, ch, rank, step] =>
    .CollectiveStage (w64 i) (w64 dup) (.Message {
      phase := rPhase phase, channel := w32 ch, rank := w32 rank, step := w32 step })
  | _ => .ComputeStage (w64 i) 0#u32

open RustEndpoints.scenario.compile in
def rCollectives : Slice CollectiveKey :=
  Slice.from ((List.range 72).map fun i => rCollective captured.flows[i]! captured.traffic[i]! i)
    (by simp only [List.length_map, List.length_range]; scalar_tac)

open RustEndpoints.scenario.compile in
def rRoces : Slice RoceTrafficKey :=
  Slice.from ((List.range 72).map fun i => rRoce captured.traffic[i]!)
    (by simp only [List.length_map, List.length_range]; scalar_tac)

open RustEndpoints.scenario.compile in
def names : ComputeNames Unit where
  «name» _ _ := ok (Slice.from [] (by simp))
  duration_ns _ _ := ok 0#u64

def routed (c : Capture) (i : Nat) : Bool := (c.flows[i]!)[0]! = 1

set_option maxRecDepth 100000 in
theorem keys_resolve : (List.range 72).all (fun i =>
    !routed captured i ||
      ((specKey captured.flows[i]! captured.traffic[i]!).isSome &&
        keyOf rCollectives.val rRoces.val (rKey captured.flows[i]! captured.traffic[i]! i) ==
          specKey captured.flows[i]! captured.traffic[i]!)) = true := by
  decide

theorem w64_val (n : Nat) : (w64 n).val = n % 2 ^ 64 := UScalar.ofNatCore_val_eq _

/-- The shipped seed of every routed flow's key, under the scenario's ECMP-tagged seed, is the
specification's hash: the hash the router reads. -/
theorem seeds_match (i : Nat) (hi : i < 72) (hr : routed captured i = true) :
    ∃ r, RustEndpoints.scenario.compile.generator_seed names
      (w64 captured.config[2]! ^^^ 4990917819647934803#u64)
      (rKey captured.flows[i]! captured.traffic[i]! i) rCollectives () rRoces = ok r ∧
      r.val = hashOf captured i := by
  have all := List.all_eq_true.mp keys_resolve i (by simp; omega)
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at all
  obtain ⟨some, eq⟩ := all
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp some
  rw [hK] at eq
  obtain ⟨r, hrun, rv⟩ := hash_val names () (w64 captured.config[2]!) _ rCollectives rRoces K eq
  refine ⟨r, hrun, ?_⟩
  rw [rv, hashOf, hK]
  simp only [Option.map_some, Option.getD_some]
  congr 1

/-! ## The router's boundaries, modelled by plain Lean data -/

open RustRail

def cablesN : List (Nat × Nat) := captured.cables.map pair

def graphModel : topos.route.fat_tree.Graph Unit where
  node_count _ := ok 20#usize
  edge_count _ := ok 32#usize
  linked _ a b := ok (decide (undirected (a.val, b.val) ∈ cablesN.map undirected))

def ep (i : Nat) : U64 × U64 := (w64 (captured.flows[i]!)[1]!, w64 (captured.flows[i]!)[2]!)

def flowsModel : scenario.compile.routes.Flows Unit where
  count _ := ok 72#usize
  routed _ i := ok (routed captured i.val)
  source _ i := ok (ep i.val).1
  target _ i := ok (ep i.val).2

/-- Host `o · 8 + e` attaches to edge switch `e`. -/
def attach (h : Nat) : Nat := h % 8

def wsz (n : Nat) : Usize :=
  UScalar.ofNatCore (n % 2 ^ 32) (by
    rcases System.Platform.numBits_eq with p | p <;>
      simp only [UScalarTy.Usize_numBits_eq, p] <;> exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

def hashW (i : Nat) : U64 := w64 (hashOf captured i)

def hashesModel : scenario.compile.routes.Hashes Unit where
  switch _ h := ok (wsz (attach h.val))
  hash _ i := ok (hashW i.val)

def keys : scenario.compile.routes.Links Unit scenario.ids.LinkKey where
  link _ key := ok key

/-- The descriptors' route slots, as the list of (flow, forward, feedback) handed over. -/
def slots : scenario.compile.routes.Routed (List (Nat × List scenario.ids.LinkKey ×
    List scenario.ids.LinkKey)) scenario.ids.LinkKey where
  set r i a b := ok (r ++ [(i.val, a.val, b.val)])

theorem tree_is : (⟨4⟩ : Tree).Is 20 cablesN := by
  have : cablesN = (⟨4⟩ : Tree).cables := by decide
  rw [this]
  exact cables_qualify ⟨4⟩ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem spec_routes : FatTreeSpec.routes 20 cablesN attach
    (flowsOf 72 (routed captured) ep hashW) = .ok (routesOf captured) := by
  rw [routes_of_is tree_is]
  decide

/-- Everything the row's theorems say about the captured workload. -/
def Realized (c : Capture) : Prop :=
  c.config = [4, 2, 23] ∧ c.nodes = 20 ∧
  Config.accept ⟨4, some 2⟩ = .ok (⟨4⟩, c.hosts.map pair) ∧
  (∃ L C N, topos.build.fat_tree.admission 4#usize 2#usize = ok (.Ok (L, C, N)) ∧
    ∃ v, topos.build.fat_tree.cables L 2#u32 32#usize = ok v ∧ v.val.map pairVal = c.cables.map pair) ∧
  (∃ v, topos.build.fat_tree.attachments (alloc.vec.Vec.with_capacity _ 16#usize) 8#usize 2#usize =
    ok v ∧ v.val.map hostVal = c.hosts.map pair) ∧
  (⟨4⟩ : Tree).Is c.nodes (c.cables.map pair) ∧
  (∃ L W k : Usize, topos.route.fat_tree.shape graphModel () = ok (some (L, W, k)) ∧ k.val = 4) ∧
  (∀ i < c.flows.length, routed c i = true →
    ∃ r, RustEndpoints.scenario.compile.generator_seed names
      (w64 c.config[2]! ^^^ 4990917819647934803#u64)
      (rKey c.flows[i]! c.traffic[i]! i) rCollectives () rRoces = ok r ∧ r.val = hashOf c i) ∧
  ∃ calls r', scenario.compile.routes.fat_tree graphModel flowsModel hashesModel keys slots ()
    () () () [] = ok (.Ok (), r') ∧ run slots [] calls = ok r' ∧
    List.Forall₂ (Call fun k => k) calls (callsOf 0 (flowsOf 72 (routed captured) ep hashW)
      (routesOf c))

theorem reads : FatTreeProof.Reads graphModel () 20 cablesN :=
  ⟨⟨20#usize, rfl, rfl⟩, ⟨32#usize, rfl, by decide⟩, fun _ _ _ _ => rfl⟩

theorem wsz_val (n : Nat) (h : n < 2 ^ 32) : (wsz n).val = n := by
  rw [wsz, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h]

theorem hashed : Hashed hashesModel () 72#usize (routed captured) ep attach hashW where
  source _ _ _ := ⟨_, rfl, wsz_val _ (by simp [attach]; omega)⟩
  target _ _ _ := ⟨_, rfl, wsz_val _ (by simp [attach]; omega)⟩
  hash _ _ _ := rfl

theorem lt72 (i : Nat) (h : i < captured.flows.length) : i < 72 := by
  have : captured.flows.length = 72 := by decide
  omega

theorem applies : Realized captured := by
  obtain ⟨r, hr, rv⟩ := admission_refines 4#usize 2#usize
  have acc : Config.accept ⟨4, some 2⟩ = .ok (⟨4⟩, captured.hosts.map pair) := by decide
  have e4 : (4#usize).val = 4 := by decide
  have e2 : (2#usize).val = 2 := by decide
  have e8 : (8#usize).val = 8 := by decide
  have e72 : (72#usize).val = 72 := by decide
  cases r with
  | Err e =>
    simp only [e4, e2] at rv
    rw [acc] at rv; cases rv
  | Ok res =>
  obtain ⟨L, C, N⟩ := res
  obtain ⟨v, hv, vv, -⟩ := build_refines 4#usize 2#usize L C N hr 32#usize 2#u32 rfl
  obtain ⟨hv', hvv⟩ := attachments_refines (alloc.vec.Vec.with_capacity _ 16#usize) 8#usize 2#usize
    (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  obtain ⟨o, ho, some_case, none_case⟩ := shape_spec graphModel () 20 cablesN reads
  have view : View flowsModel () 72#usize (routed captured) ep :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have router := fat_tree_refines graphModel flowsModel hashesModel keys slots () 20 cablesN reads ()
    72#usize (fun _ _ _ _ _ => ⟨_, rfl⟩) _ _ view attach hashW () hashed () (fun k => k)
    (fun _ _ _ _ => rfl) []
  rw [e72, spec_routes] at router
  obtain ⟨calls, r', hrun, hcalls, fw⟩ := router
  refine ⟨rfl, rfl, acc, ⟨L, C, N, hr, v, hv, by rw [vv, e4]; decide⟩, ⟨_, hvv.1, by rw [hvv.2, e8, e2]; decide⟩,
    tree_is, ?_, fun i hi hrt => seeds_match i (lt72 i hi) hrt, calls, r', hrun, hcalls, fw⟩
  cases o with
  | none => exact absurd tree_is (none_case rfl _)
  | some lwk =>
    obtain ⟨L', W', k'⟩ := lwk
    obtain ⟨is, -, -⟩ := some_case L' W' k' rfl
    refine ⟨L', W', k', ho, ?_⟩
    have := is_unique is tree_is
    simp only [Tree.mk.injEq] at this
    exact this

end FatTreeWitness
