import Proof.Trees.Spec

/-! Independent reconstruction of the two ordered schedules in the real-run check.
Compute and collective IDs have separate spaces. Flow IDs index the sorted union.
All joins use the actual ID order, including the cross-group and final receiver waits. -/

namespace TreeWitness

open TreeSpec

structure Row where
  role : List Nat
  flow : List Nat
  carrier : List Nat
  acks : List Nat
  inbound : List Nat
  progress : List Nat
  deriving DecidableEq, Repr

structure Capture where
  groups : List String
  rows : List Row
  deriving DecidableEq, Repr

private def order (p : Profile) (e : Edge) : Nat :=
  (((e.down.toNat * p.channels + e.channel) * p.ranks + e.source p) * p.ranks + e.step p)

def sorted (p : Profile) : List Edge :=
  (edges p).mergeSort (fun a b => decide (order p a ≤ order p b))

private def ids (p : Profile) (base : Nat) (es : List Edge) : List Nat :=
  (es.map (fun e => base + (sorted p).idxOf e)).mergeSort

private def delivered (p : Profile) (es : List Edge) :=
  (es.map fun e => (e.stripe p).2).sum

private def descriptor (id src dst fabric : Nat) : List Nat :=
  [id, src, dst, src, dst, 0, 0, fabric]

private def transfers (first p : Profile) (hosts : List Nat) (group base timers : Nat) :
    List Row :=
  (sorted p).mapIdx fun i e =>
    let r := e.source p
    let src := hosts.getD r 0
    let dst := hosts.getD (e.target p) 0
    let (off, size) := e.stripe p
    -- The second group waits on both 'finish' (reverse rank order) and 'odd'.
    let acks := if !e.entry p then [] else if group = 0 then [timers + 5 + src]
      else ids first 0 (sent first src) ++ [timers + 4 - src]
    let prior := if e.entry p && group == 1 then received first src else []
    let inner := e.waits p
    ⟨[0, group, p.ranks, r, 5, p.total, if e.down then 5 else 4, e.channel, e.step p,
       0, 4, off, size],
      descriptor (base + i) src dst 1, [group, size, 500], acks,
      ids first 0 prior ++ ids p base inner,
      [delivered first prior + delivered p inner, 0, 0, 0]⟩

private def computes (p : Profile) (timers : Nat) (finish start : List Nat) : List Row :=
  (finish.mapIdx fun r src =>
    let inbound := received p src
    ⟨[1, 0, 5, r, 1000], descriptor (timers + r) src src 0, [2,0,0],
      ids p 0 (sent p src), ids p 0 inbound, [delivered p inbound,0,0,0]⟩) ++
  (start.mapIdx fun r src =>
    ⟨[1, 1, 5, r, 2000], descriptor (timers + 5 + r) src src 0, [2,0,0],
      [], [], [0,0,0,1]⟩)

private def hostsText (hs : List Nat) := String.intercalate ";" (hs.map toString)

def observe (a b : Profile) (xs ys finish start : List Nat) : Capture :=
  let n := (edges a).length
  let timers := n + (edges b).length
  let groups := [
    s!"collective,0,0x6f6464,0x7374617274,{hostsText xs},,{a.channels},tree_allreduce,equal_remainder_last,tcp,0,1,0,0,{a.total},500,",
    s!"collective,1,,0x66696e697368;0x6f6464,{hostsText ys},,{b.channels},tree_allreduce,equal_remainder_last,roce,1,0,0,0,{b.total},500,",
    s!"compute,0,0x66696e697368,0x6f6464,{hostsText finish},,,,,compute,,0,0,1000,0,0,",
    s!"compute,1,0x7374617274,,{hostsText start},,,,,compute,,0,0,2000,0,0,"]
  ⟨groups, transfers a a xs 0 0 timers ++ transfers a b ys 1 n timers ++
    computes a timers finish start⟩

theorem observe_length (a b : Profile) (xs ys finish start : List Nat) :
    (observe a b xs ys finish start).rows.length =
      (edges a).length + (edges b).length + (finish.length + start.length) := by
  simp [observe, transfers, computes, sorted, Nat.add_assoc]

end TreeWitness
