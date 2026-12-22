import Proof.Nvls.Guard
import Proof.Recursive.GuardWitness

/-!
The manifest checker appends a private timer to the otherwise empty slot
at each head. It preserves the incoming rows and the first lookup or
counter failure. Its dependency exits expose only results of the reduction.
-/

namespace NvlsGuard

open LeanGuard.Shared LeanGuard.Days.Collective NvlsSpec
open private RecursiveGuard.accumulate from Proof.Recursive.GuardWitness
open private GroupDecl StagePos DerivedStage nvlsStages nvlsPos posOrdKey
  GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu
  GroupDecl.line GroupDecl.nvls StagePos.collective StagePos.compute DerivedStage.mk
  from LeanGuard.Days.CollectiveWitness

def position (p : Profile) (width gid : Nat) : Action → StagePos
  | .send j r => StagePos.collective gid .reduce (channel width j) r (step (p.head j) r)
  | .reduce j => StagePos.compute (timerId gid j) 0
  | .deliver j r => StagePos.collective gid .broadcast (channel width j) (p.head j)
      (step (p.head j) r)

variable {p : Profile} {w : Nat}

theorem position_eq (g : GroupDecl) (hl : GroupDecl.nvls g = layout p w) :
    nvlsPos g ∘ wire = position p w (GroupDecl.id g) := by
  funext e
  cases e <;> simp only [Function.comp_apply, nvlsPos, hl, head] <;> rfl

/-- Although a reduction uses the compute carrier, its sort key is in
the collective block at the head's gather slot. -/
theorem timer_key {gid j : Nat} (groups : Array GroupDecl)
    (hg : gid < 2^30) (hj : j < 2^32)
    (hl : GroupDecl.nvls (groups.getD gid default) = layout p w) :
    posOrdKey groups (position p w gid (.reduce j)) = [0,gid,4,channel w j,p.head j,1] := by
  rw [position, posOrdKey, (timer_group hg hj).1]
  simp only [hl, (timer_group hg hj).2, head]
  rfl

theorem exit (g : GroupDecl) (r : Nat) (hl : GroupDecl.nvls g = layout p w) :
    ((GroupDecl.nvls g).sends r).map (nvlsPos g) =
        (p.sends r).map (position p w (GroupDecl.id g)) ∧
    ((GroupDecl.nvls g).receipts r).map
      (fun e => (nvlsPos g e, ((GroupDecl.nvls g).bounds e.stripe).2)) =
      (p.receipts r).map (fun e => (position p w (GroupDecl.id g) e, (p.range e.index).2)) := by
  rw [hl, sends, receipts, List.map_map, List.map_map, position_eq g hl]
  refine ⟨rfl, List.map_congr_left fun e _ => ?_⟩
  simp only [Function.comp_apply, index, bounds]
  exact congrArg (fun k => (k,(p.range e.index).2)) (congrFun (position_eq g hl) e)

def expectedStage (p : Profile) (a : NvlsSpec.Rail) (g : GroupDecl)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (e : Action) :
    Except String DerivedStage := do
  let src := (GroupDecl.hosts g)[e.source p]!
  let dst := (GroupDecl.hosts g)[e.target p]!
  let pos := position p a.width (GroupDecl.id g)
  let start ← if e.entry then lookup src else pure ([],[],0)
  let w := required p e pos start
  require (GroupDecl.line g) (w.1.length ≤ maxU32 && w.2.1.length ≤ maxU32 && w.2.2 ≤ maxU64)
    "NVLS dependency counter overflow"
  match e with
  | .reduce j =>
    let delay := p.duration a j
    require (GroupDecl.line g) (delay ≤ maxU64) "NVLS sender timer overflow"
    return DerivedStage.mk (pos e) src dst "compute" 0 0 delay 0 0 0 0 w.1 w.2.1 w.2.2
  | _ =>
    let pair := p.range e.index
    return DerivedStage.mk (pos e) src dst "notify" pair.1 pair.2 0 0
      (GroupDecl.startNs g) p.total (GroupDecl.mtu g) w.1 w.2.1 w.2.2

theorem derive (p : Profile) (a : NvlsSpec.Rail) (g : GroupDecl)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage)
    (h : p.valid = true) (hl : GroupDecl.nvls g = layout p a.width)
    (ht : GroupDecl.totalBytes g = p.total) :
    nvlsStages g a.rate lookup prior =
      (fun more => prior ++ more.toArray) <$> p.actions.mapM (expectedStage p a g lookup) := by
  simp only [nvlsStages, hl, ht, stages, bind_pure]
  apply RecursiveGuard.accumulate
  intro e _ before
  have key := congrFun (position_eq g hl) e
  simp only [Function.comp_apply] at key
  simp only [expectedStage, source, target, entry, gate h, position_eq g hl, key]
  cases e <;> simp only [wire, Nvls.Stage.stripe, bounds, duration, Action.index,
    Action.entry, ↓reduceIte, Bool.false_eq_true, bind_pure_comp, map_bind, Functor.map_map]
  all_goals rfl

end NvlsGuard
