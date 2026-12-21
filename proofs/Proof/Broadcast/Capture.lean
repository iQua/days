import Proof.Broadcast.GuardReplay
import Proof.Broadcast.GuardWitness
import Proof.Broadcast.Observe
import Proof.Hierarchy.Capture

/-!
Bind the declaration and progress checkers to the two ordered channels.
The terminal timer uses two external join words. The root gates and all
internal relays use only inline prerequisites.
-/

namespace BroadcastWitness

open BroadcastSpec LeanGuard.Days.Collective
open BroadcastGuard (layout wire ordinal ordinal_eq gate_ids)

def replay (p : Profile) (hosts : List Nat) (entry : Nat → Waits)
    (e : Broadcast.Edge) : Row :=
  let l := layout p
  transfer p hosts (ordinal p e) e.rank (l.target e) e.channel e.step (l.chunk e)
    (l.gate e (ordinal p) (entry (hosts.getD e.rank 0)))

theorem replay_eq {p : Profile} {e : Edge} (h : p.valid = true) (he : e ∈ edges p)
    (hosts : List Nat) (entry : Nat → Waits) :
    replay p hosts entry (wire e) = sent p hosts entry e := by
  have keys := gate_ids h he 0 (entry (hosts.getD e.rank 0))
  simp only [Nat.zero_add] at keys
  simp only [replay, ordinal_eq h he, BroadcastGuard.target h he, BroadcastGuard.chunk,
    show (wire e).rank = e.rank from rfl, keys, sent, flowId, BroadcastGuard.required, waits]
  cases e.wait p <;> rfl

def Release (p : Profile) (entry : Waits) (e : Edge) (row : Row) : Prop :=
  Broadcast.matchesLog p.root e.rank 0 p.count (e.chunk p).2 (some entry)
    ((e.wait p).map (flowId p)) (row.acks, row.inbound, row.progress.headD 0) = true

theorem release {p : Profile} {e : Edge} (h : p.valid = true) (he : e ∈ edges p)
    (hosts : List Nat) (entry : Nat → Waits)
    (ext : e.wait p = none → BroadcastGuard.Outside 0 p.count (entry (hosts.getD e.rank 0))) :
    Release p (entry (hosts.getD e.rank 0)) e (sent p hosts entry e) := by
  have check := BroadcastGuard.matches_iff h he 0
  simp only [Nat.zero_add] at check
  unfold Release flowId
  rw [check]
  exact ⟨by cases hw : e.wait p <;>
    simp [sent, transfer, waits, BroadcastGuard.required, flowId, hw], ext⟩

structure Checked (x : Capture) : Prop where
  data : x = captured
  count : x.rows.length = 10
  valid : p.valid = true
  decoded : Broadcast.decode hosts.length p.total ([p.root] :: p.rings) = some (layout p)
  accepted : (layout p).fits = true
  order : (layout p).stages.map (replay p hosts enter) = transfers p hosts enter
  lookup : ∀ e ∈ edges p, x.rows[flowId p e]? = some (replay p hosts enter (wire e))
  release : ∀ e ∈ edges p, ∃ r, x.rows[flowId p e]? = some r ∧
    Release p (enter (hosts.getD e.rank 0)) e r
  initial : TimerTable x.rows [1] 0 2000 8 (fun _ => ([],[],0))
  final : TimerTable x.rows [3] 1 1000 9 (finish p hosts)
  lanes : HierarchyWitness.Lanes x 8 2

theorem lanes : HierarchyWitness.Lanes captured 8 2 := by
  unfold HierarchyWitness.Lanes
  exact ⟨rfl, by decide +kernel⟩

theorem checked : Checked captured := by
  refine ⟨rfl,size,valid,rfl,(BroadcastGuard.admission p).mpr valid,?_,?_,?_,
    begin_table,out_table,lanes⟩
  · rw [BroadcastGuard.stages valid, List.map_map]
    exact List.map_congr_left fun _ he => replay_eq valid he hosts enter
  · intro e he
    rw [replay_eq valid he]
    exact table e he
  · intro e he
    refine ⟨_,table e he,release valid he hosts enter ?_⟩
    intro hw
    have root : e.rank = p.root := received_none.mp hw
    rw [root, BroadcastGuard.Outside]
    decide

end BroadcastWitness
