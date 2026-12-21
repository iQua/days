import Proof.Nvls.GuardReplay
import Proof.Nvls.GuardWitness
import Proof.Nvls.Observe
import Proof.Hierarchy.Capture

/-!
Connect the private head timers and their receiver notifications to the
actual checker. The raw log splits external dependencies from the entries
in each reduction. The ordered declarations also determine timing, lane
minima and the 36 non-inline dependency words.
-/

namespace NvlsWitness

open NvlsSpec LeanGuard.Days.Collective
open NvlsGuard (layout wire)

def replay (p : Profile) (a : Rail) (hosts : List Nat) (entry : Nat → Waits)
    (e : Nvls.Stage) : Row :=
  let l := layout p a.width
  let j := e.stripe
  let r := l.source e
  let t := l.target e
  let src := hosts.getD r 0
  let dst := hosts.getD t 0
  let w := l.gate e l.ordinal (entry src)
  let pair := l.bounds j
  let d := lane p a r t
  let msg (phase peer : Nat) :=
    [0,0,l.ranks,r,11,l.total,phase,l.width + j,Nvls.step (l.head j) peer,0,8,pair.1,pair.2]
  let car := [3,pair.2,a.service pair.2 - d,d]
  let (key,vehicle) := match e with
    | .gather _ peer => (msg 4 peer, car)
    | .timer _ => ([1,Nvls.timerId 0 j,1,0,l.duration a.rate j], [2,0,0])
    | .multicast _ peer => (msg 5 peer, car)
  ⟨key,[l.ordinal e,src,dst,src,dst,0,0,0],vehicle,
    w.1,w.2.1,[w.2.2,0,0,(w.1.isEmpty && w.2.1.isEmpty).toNat]⟩

theorem replay_eq {p : Profile} {e : Action} (h : p.valid = true) (he : e ∈ p.actions)
    (a : Rail) (hosts : List Nat) (entry : Nat → Waits) :
    replay p a hosts entry (wire e) = stage p a hosts entry e := by
  have keys := NvlsGuard.gate_ids h he a.width 0 (entry (hosts.getD (e.source p) 0))
  simp only [Nat.zero_add] at keys
  simp only [replay, NvlsGuard.ordinal h he, NvlsGuard.source, NvlsGuard.target,
    NvlsGuard.index, NvlsGuard.bounds, NvlsGuard.head, NvlsGuard.duration, keys, stage,
    flowId, NvlsGuard.required, waits]
  cases e <;> simp only [wire, role, carrier, Action.index, Action.isTimer, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

/-- The entry test used on real releases recovers precisely the external
waits. In particular it removes all three contributions from each timer. -/
def Release (e : Action) (r : Row) : Prop :=
  (NvlsGuard.inferred p a.width).entry? (wire e) 0 (r.acks,r.inbound,r.progress.headD 0) =
    some (if e.entry then enter (hosts.getD (e.source p) 0) else ([],[],0))

theorem release : ∀ e ∈ p.actions, Release e (stage p a hosts enter e) := by
  unfold Release
  decide +kernel

theorem release_split (e : Action) (he : e ∈ p.actions) :
    let r := stage p a hosts enter e
    NvlsGuard.Split p e 0 (r.acks,r.inbound,r.progress.headD 0)
      (if e.entry then enter (hosts.getD (e.source p) 0) else ([],[],0)) :=
  (NvlsGuard.inferred_entry valid he a.width 0 _ _).mp (release e he)

theorem ordered : ∀ r ∈ captured.rows,
    r.acks.Pairwise (· < ·) ∧ r.inbound.Pairwise (· < ·) := by decide +kernel

/-- The sender's part and the reserved minimum lane sum to the delay
computed by the C4 plan for every direction and stripe size. -/
def Lanes (x : Capture) : Prop :=
  let fs := x.rows.map fun r => (HierarchyWitness.message r).map fun m => {m with mtu := a.mtu}
  let ds := x.rows.map HierarchyWitness.delayOf
  (HierarchyWitness.fabric a.gpus a.width).plan fs = .ok ds ∧
    ∀ r ∈ x.rows, r.carrier.head? = some 3 →
      let d := r.carrier.getD 2 0 + r.carrier.getD 3 0
      let l := r.carrier.getD 3 0
      NvlinkSpec.lane fs ds (r.flow.getD 1 0, r.flow.getD 2 0) = some l ∧
      NvlinkSpec.lead d l = r.carrier.getD 2 0

theorem lanes : Lanes captured := by
  unfold Lanes
  exact ⟨rfl, by decide +kernel⟩

def storedWords (xs : List Nat) := if xs.length ≤ 1 then [] else xs

def rowWords (r : Row) := storedWords r.acks ++ storedWords r.inbound

def expectedJoins : List Nat :=
  [0,1,3,5,6,7,8,9,11,13,14,15,16,17,18,22,23,24,20,26,17,19,23,25,
    18,21,24,27,19,20,21,25,26,27,16,22]

theorem joins : captured.rows.flatMap rowWords = expectedJoins := by decide +kernel

structure Checked (x : Capture) : Prop where
  data : x = captured
  count : x.rows.length = 36
  accepted : p.admitted a hosts = true
  decoded : Nvls.decode hosts.length p.total a.width [p.heads,[p.chunk],[p.reduceNs]] =
    some (layout p a.width)
  fits : (layout p a.width).fits = true
  placed : (layout p a.width).placed hosts.toArray = true
  order : (layout p a.width).stages.map (replay p a hosts enter) = stages p a hosts enter
  lookup : ∀ e ∈ p.actions, x.rows[flowId p e]? = some (replay p a hosts enter (wire e))
  release : ∀ e ∈ p.actions, ∃ r, x.rows[flowId p e]? = some r ∧ Release e r
  sorted : ∀ r ∈ x.rows, r.acks.Pairwise (· < ·) ∧ r.inbound.Pairwise (· < ·)
  initial : TimerTable x.rows timerHosts 0 2000 28 (fun _ => ([],[],0))
  final : TimerTable x.rows timerHosts 1 1000 32 (finish p hosts)
  lanes : Lanes x
  joins : x.rows.flatMap rowWords = expectedJoins

theorem checked : Checked captured := by
  refine ⟨rfl,size,admitted,rfl,(NvlsGuard.admission p a.width).mpr valid,
    (NvlsGuard.placement p a.width hosts).mpr (by decide),?_,?_,?_,ordered,begin_table,out_table,lanes,joins⟩
  · rw [NvlsGuard.stages, List.map_map]
    exact List.map_congr_left fun _ he => replay_eq valid he a hosts enter
  · intro e he
    rw [replay_eq valid he]
    exact table e he
  · exact fun e he => ⟨_,table e he,release e he⟩

end NvlsWitness
