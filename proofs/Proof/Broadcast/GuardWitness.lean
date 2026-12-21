import Proof.Broadcast.Guard
import Proof.Recursive.GuardWitness

/-! Compare the declaration interpreter's actual append loop to one
specification traversal. Only the root performs the predecessor lookup,
including a failed lookup. Keep any rows already in the output. -/

namespace BroadcastGuard

open LeanGuard.Days.Collective BroadcastSpec
open private RecursiveGuard.accumulate from Proof.Recursive.GuardWitness
open private GroupDecl StagePos DerivedStage broadcastStages broadcastPos
  GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu
  GroupDecl.broadcast StagePos.collective DerivedStage.mk from LeanGuard.Days.CollectiveWitness

def position (g : GroupDecl) (e : Edge) : StagePos :=
  StagePos.collective (GroupDecl.id g) .broadcast e.channel e.rank e.step

def expectedStage (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (e : Edge) :
    Except String DerivedStage := do
  let src := (GroupDecl.hosts g)[e.rank]!
  let dst := (GroupDecl.hosts g)[e.target p]!
  let entry ← if e.wait p = none then lookup src else pure ([],[],0)
  let w := required p e (position g) entry
  return DerivedStage.mk (position g e) src dst (carrier src dst) (e.chunk p).1 (e.chunk p).2
    0 0 (GroupDecl.startNs g) p.total (GroupDecl.mtu g) w.1 w.2.1 w.2.2

theorem derive (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage)
    (h : p.valid = true) (hl : GroupDecl.broadcast g = layout p)
    (ht : GroupDecl.totalBytes g = p.total) :
    broadcastStages g carrier lookup prior =
      (fun more => prior ++ more.toArray) <$> (edges p).mapM (expectedStage p g carrier lookup) := by
  simp only [broadcastStages, hl, ht, stages h, bind_pure]
  apply RecursiveGuard.accumulate
  intro e he before
  have root : e.wait p = none ↔ e.rank = p.root := received_none
  simp only [expectedStage, chunk, target h he, gate h he, root,
    show (wire e).rank = e.rank from rfl, show (layout p).root = p.root from rfl,
    beq_iff_eq, show broadcastPos g ∘ wire = position g from rfl]
  split
  · cases lookup (GroupDecl.hosts g)[e.rank]! <;> rfl
  · rfl

theorem exit {p : Profile} {r : Nat} (g : GroupDecl) (h : p.valid = true) (hr : r < p.ranks)
    (hl : GroupDecl.broadcast g = layout p) :
    ((GroupDecl.broadcast g).sends r).map (broadcastPos g) = (sends p r).map (position g) ∧
    ((GroupDecl.broadcast g).receipts r).map
      (fun e => (broadcastPos g e, ((GroupDecl.broadcast g).chunk e).2)) =
      (receipts p r).map (fun e => (position g e, (e.chunk p).2)) := by
  rw [hl, sends_eq h hr, receipts_eq h hr, List.map_map, List.map_map]
  exact ⟨rfl, List.map_congr_left fun e _ => by simp only [Function.comp_apply, chunk]; rfl⟩

end BroadcastGuard
