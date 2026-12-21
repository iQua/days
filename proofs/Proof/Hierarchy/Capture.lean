import Proof.Hierarchy.GuardReplay
import Proof.Hierarchy.GuardWitness
import Proof.Hierarchy.Observe

/-!
Both captures begin with a timer on each host. The named 2×4 group gates
a second timer via the two final notifications. The anonymous 3×1 group
uses only local messages. All waits in these two images fit inline.
-/

namespace HierarchyWitness

open HierarchySpec LeanGuard.Days.Collective

def wideProfile : Profile := ⟨2,4,8000⟩
def singleProfile : Profile := ⟨3,1,6000⟩
def wideHosts := [0,1,2,3,4,5,6,7]
def singleHosts := [0,1,2]

def wideEntry := entry wideProfile wideHosts
def singleEntry := entry singleProfile singleHosts
def wide := observe wideProfile 2 wideHosts true
def single := observe singleProfile 3 singleHosts false

theorem wide_table : Table wide.rows wideProfile 2 wideHosts wideEntry :=
  transfer_table wideProfile 2 wideHosts true

theorem single_table : Table single.rows singleProfile 3 singleHosts singleEntry :=
  transfer_table singleProfile 3 singleHosts false

theorem wide_begin : TimerTable wide.rows wideHosts 0 2000 64 (fun _ => ([],[],0)) :=
  begin_table wideProfile 2 wideHosts true

theorem single_begin : TimerTable single.rows singleHosts 0 2000 12 (fun _ => ([],[],0)) :=
  begin_table singleProfile 3 singleHosts false

theorem wide_out : TimerTable wide.rows wideHosts 1 1000 72 (finish wideProfile wideHosts) :=
  out_table wideProfile 2 wideHosts

open HierarchyGuard
open RecursiveGuard (External)

/-- Replay the live checker's stage coordinates, dimensions and waits with
the witness's host and flow numbering. -/
def replay (p : Profile) (stride : Nat) (hosts : List Nat) (enter : Nat → Waits)
    (e : Recursive.Edge) : Row :=
  let l := layout p stride
  transfer p stride hosts (l.ordinal e) e.rank (l.target e) e.step (e.phase == .allGather)
    (l.rail e) (l.chunk e) (l.gate e l.ordinal (enter (hosts.getD e.rank 0)))

theorem replay_eq {p : Profile} {e : Edge} (h : p.fits = true) (he : e ∈ edges p)
    (stride : Nat) (hosts : List Nat) (enter : Nat → Waits) :
    replay p stride hosts enter (wire e) = sent p stride hosts enter e := by
  have ph : ((wire e).phase == .allGather) = e.gather := by
    cases e with | mk g r i => cases g <;> rfl
  have keys := gate_ids (stride := stride) h he 0 (enter (hosts.getD e.rank 0))
  simp only [Nat.zero_add] at keys
  simp only [replay, ordinal he, target, ph, rail, chunk, show (wire e).rank = e.rank from rfl,
    keys, sent, flowId, required, waits]
  cases e.waits p <;> rfl

structure Checked (rows : List Row) (p : Profile) (stride : Nat)
    (hosts : List Nat) (enter : Nat → Waits) : Prop where
  declared : profile p stride hosts = some p
  accepted : ((layout p stride).fits hosts.length &&
    (layout p stride).placement hosts.toArray) = true
  order : (layout p stride).stages.map (replay p stride hosts enter) =
    transfers p stride hosts enter
  lookup : ∀ e ∈ edges p, rows[flowId p e]? = some (replay p stride hosts enter (wire e))
  release : ∀ e ∈ edges p,
    let row := sent p stride hosts enter e
    (layout p stride).matchesLog (wire e) (flowId p e)
      (row.acks, row.inbound, row.progress.headD 0) = true

theorem check_table {rows : List Row} {p : Profile} {stride : Nat} {hosts : List Nat}
    (table : Table rows p stride hosts (entry p hosts))
    (hp : profile p stride hosts = some p) :
    Checked rows p stride hosts (entry p hosts) := by
  obtain ⟨h,_,_⟩ := profile_iff.mp hp
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · simpa using (declared p stride hosts.toArray).mpr (by simpa using hp)
  · rw [stages, List.map_map]
    exact List.map_congr_left fun e he => replay_eq h he _ _ _
  · intro e he
    rw [replay_eq h he]
    exact table e he
  · intro e he
    change (layout p stride).matchesLog (wire e) (flowId p e)
      (waits p e (entry p hosts (hosts.getD e.rank 0))) = true
    rw [matches_iff h he, LogWaits, flowId, Nat.sub_self, Nat.zero_add]
    have count := ((fits_iff p).mp h).2.2.2.2.2.2
    refine ⟨Nat.le_refl _, by omega, ?_⟩
    split
    · rename_i first
      rw [waits, (waits_none he).mpr first]
      simp [External, entry]
    · unfold waits required
      simp only [Nat.zero_add]
      cases e.waits p <;> rfl

/-- C4 sees every transfer, including the routed ones. Only the compute
rows are absent. The physical endpoint IDs, collective ID, rank and
chunk come from the captured role and flow, independently of the carrier. -/
def message (r : Row) : Option NvlinkSpec.Message :=
  if r.role.head? = some 0 then
    some ⟨r.flow.getD 1 0, r.flow.getD 2 0, false, r.role.getD 1 0, r.role.getD 3 0,
      r.role.getD 12 0, 500⟩
  else none

def delayOf (r : Row) : Option Nat :=
  if r.carrier.head? = some 3 then some (r.carrier.getD 2 0 + r.carrier.getD 3 0) else none

/-- The captured lead and lane sum to the port-model delay on every
local hop. The lane is the pair minimum over the entire image minus one. -/
def Lanes (x : Capture) (n stride : Nat) : Prop :=
  let fs := x.rows.map message
  let ds := x.rows.map delayOf
  (fabric n stride).plan fs = .ok ds ∧
  ∀ r ∈ x.rows, r.carrier.head? = some 3 →
    let d := r.carrier.getD 2 0 + r.carrier.getD 3 0
    let l := r.carrier.getD 3 0
    NvlinkSpec.lane fs ds (r.flow.getD 1 0, r.flow.getD 2 0) = some l ∧
    NvlinkSpec.lead d l = r.carrier.getD 2 0

set_option maxRecDepth 2048 in
theorem wide_lanes : Lanes wide 8 2 := by
  unfold Lanes
  exact ⟨rfl, by decide +kernel⟩

theorem single_lanes : Lanes single 6 3 := by
  unfold Lanes
  exact ⟨rfl, by decide +kernel⟩

structure Verified (x y : Capture) : Prop where
  exactWide : x = wide
  exactSingle : y = single
  wideSize : x.rows.length = 80
  singleSize : y.rows.length = 15
  wideTransfers : Checked x.rows wideProfile 2 wideHosts wideEntry
  singleTransfers : Checked y.rows singleProfile 3 singleHosts singleEntry
  start : TimerTable x.rows wideHosts 0 2000 64 (fun _ => ([],[],0))
  finish : TimerTable x.rows wideHosts 1 1000 72 (HierarchyWitness.finish wideProfile wideHosts)
  startSingle : TimerTable y.rows singleHosts 0 2000 12 (fun _ => ([],[],0))
  wideLanes : Lanes x 8 2
  singleLanes : Lanes y 6 3

theorem verified : Verified wide single := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,wide_begin,wide_out,single_begin,wide_lanes,single_lanes⟩
  · rw [wide, observe_length]
    rfl
  · rw [single, observe_length]
    rfl
  · exact check_table wide_table (by decide +kernel)
  · exact check_table single_table (by decide +kernel)

end HierarchyWitness
