import Proof.Hierarchy.Guard
import Proof.Hierarchy.Placement
import Proof.Nvlink.Spec
import Proof.Recursive.GuardWitness

/-!
The declaration checker expands the group in flow order. For each first
send it calls the real predecessor lookup. Preserve the prefix and the
first failed lookup. On a rectangle its physical carrier test agrees with
the schedule, including a dimension of one. Local delays use C4 with one
message on the port.
-/

namespace HierarchyGuard

open LeanGuard.Days.Collective HierarchySpec
open private RecursiveGuard.accumulate from Proof.Recursive.GuardWitness
open private GroupDecl StagePos DerivedStage hierarchyStages hierarchyPos exchangeLast
  GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu
  GroupDecl.hierarchy GroupDecl.transport StagePos.collective DerivedStage.mk
  Rail Rail.gpusPerServer Rail.nvlinkRateBps Rail.nvlinkDelayNs Rail.loadModel
  sameServer nvlinkMessageDelay ceilDiv from LeanGuard.Days.CollectiveWitness

def fabric (r : Rail) (n : Nat) : NvlinkSpec.Rail :=
  ⟨n, Rail.gpusPerServer r, Rail.nvlinkRateBps r, Rail.nvlinkDelayNs r, Rail.loadModel r⟩

theorem delay (r : Rail) (n bytes mtu : Nat) :
    nvlinkMessageDelay r bytes 1 mtu = (fabric r n).portDelay bytes 1 mtu := by
  simp [nvlinkMessageDelay, NvlinkSpec.Rail.portDelay, NvlinkSpec.fits,
    NvlinkSpec.Rail.delay, NvlinkSpec.Rail.serialize, fabric, NvlinkSpec.word,
    maxU64, Nat.le_sub_one_iff_lt (by decide : 0 < 2^64), NvlinkSpec.scale,
    ceilDiv, NvlinkSpec.ceilDiv, Nat.mul_comm]

variable {p : Profile} {stride : Nat}

theorem carrier {e : Edge} (r : Rail) (hs : Array Nat)
    (hr : Rail.gpusPerServer r = stride) (hp : profile p stride hs.toList = some p)
    (he : e ∈ edges p) :
    sameServer r hs[e.rank]! hs[e.target p]! = !e.rail p := by
  obtain ⟨h,len,rect⟩ := profile_iff.mp hp
  have src : e.rank < hs.toList.length := len ▸ (mem_edges.mp he).1
  have dst : e.target p < hs.toList.length := len ▸ target_lt h he
  have ne : hostAt hs.toList e.rank ≠ hostAt hs.toList (e.target p) :=
    fun eq => target_ne h he (rect.injective dst src eq.symm)
  have same := (target_locality hp he).1
  simp only [hostAt, Array.getElem?_toList] at ne same
  rw [Array.length_toList] at src dst
  simp only [sameServer, hr, getElem!_pos hs e.rank src, getElem!_pos hs (e.target p) dst]
  simp only [Array.getElem?_eq_getElem src, Array.getElem?_eq_getElem dst, Option.getD_some]
    at ne same
  cases axis : e.rail p <;> simp [ne, same, axis]

def position (p : Profile) (g : GroupDecl) (stride : Nat) (e : Edge) : StagePos :=
  StagePos.collective (GroupDecl.id g) (phase e.gather) (p.channel stride) e.rank e.step

theorem exit (g : GroupDecl) (r : Nat) (hr : r < p.ranks)
    (hl : GroupDecl.hierarchy g = layout p stride) :
    exchangeLast g .hierarchicalAllReduce r =
      (last p r).map fun (s,t) =>
        (position p g stride s, position p g stride t, (t.chunk p).2) := by
  rw [exchangeLast, ite_eq_left (show (Algorithm.hierarchicalAllReduce == .hierarchicalAllReduce) = true from rfl), hl, terminal hr, Option.map_map]
  cases last p r with
  | none => simp only [Option.map_none]
  | some pair =>
    obtain ⟨s,t⟩ := pair
    simp only [Option.map_some, Function.comp_apply, hierarchyPos, hl]
    rfl

def expectedStage (p : Profile) (stride : Nat) (g : GroupDecl)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (e : Edge) :
    Except String DerivedStage := do
  let src := (GroupDecl.hosts g)[e.rank]!
  let dst := (GroupDecl.hosts g)[e.target p]!
  let entry ← if e.round p = 1 then lookup src else pure ([],[],0)
  let pos := position p g stride
  let w := required p e pos entry
  let car := if e.rail p then GroupDecl.transport g else "notify"
  return DerivedStage.mk (pos e) src dst car (e.chunk p).1 (e.chunk p).2
    0 0 (GroupDecl.startNs g) p.total (GroupDecl.mtu g) w.1 w.2.1 w.2.2

theorem derive (p : Profile) (stride : Nat) (g : GroupDecl) (r : Rail)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage)
    (hp : profile p stride (GroupDecl.hosts g).toList = some p)
    (hr : Rail.gpusPerServer r = stride) (hl : GroupDecl.hierarchy g = layout p stride)
    (ht : GroupDecl.totalBytes g = p.total) :
    hierarchyStages g (fun s t => if sameServer r s t then "notify" else GroupDecl.transport g)
      lookup prior =
      (fun more => prior ++ more.toArray) <$> (edges p).mapM (expectedStage p stride g lookup) := by
  simp only [hierarchyStages, hl, ht, stages, bind_pure]
  apply RecursiveGuard.accumulate
  intro e he before
  simp only [expectedStage, chunk, target, gate he, previous, Option.isNone_map,
    Option.isNone_iff_eq_none, previous_none he, show (wire e).rank = e.rank from rfl,
    carrier r _ hr hp he]
  have key : hierarchyPos g ∘ wire = position p g stride := by
    funext f
    simp only [Function.comp_apply, hierarchyPos, hl]
    rfl
  rw [key, ← Function.comp_apply (f := hierarchyPos g) (g := wire), key]
  split
  · cases lookup (GroupDecl.hosts g)[e.rank]! <;> cases e.rail p <;> rfl
  · cases e.rail p <;> rfl

end HierarchyGuard
