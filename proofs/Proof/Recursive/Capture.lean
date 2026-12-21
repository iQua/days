import Proof.Recursive.Observe
import Proof.Recursive.GuardReplay
import Proof.Recursive.GuardWitness

/-!
The six fixture declarations. Resolve every observed flow by absolute ID,
and relate every transfer to the declaration and progress checkers.
-/

namespace RecursiveWitness

open RecursiveSpec LeanGuard.Days.Collective

def globalProfile : Profile := ⟨.allReduce, 8, 8000⟩
def shardProfile : Profile := ⟨.reduceScatter, 8, 4008⟩
def gatherProfile : Profile := ⟨.allGather, 8, 4008⟩

def xs := [0,1,2,3,4,5,6,7]
def ys := [5,0,7,3,1,6,4,2]
def middleHosts := [7,6,5,4,3,2,1,0]

def captured := observe globalProfile shardProfile gatherProfile xs ys xs middleHosts ys

def globalEntry (h : Nat) : Waits := withTimer 96 xs h ([],[],0)
def shardEntry (h : Nat) : Waits :=
  withTimer 104 middleHosts h (finish globalProfile 0 xs h)
def gatherEntry (h : Nat) : Waits :=
  withTimer 112 ys h (finish shardProfile 48 ys h)

private def a := transfers globalProfile xs 0 0 0 globalEntry
private def b := transfers shardProfile ys 1 1 48 shardEntry
private def c := transfers gatherProfile ys 2 0 72 gatherEntry
private def d := computes xs 0 2000 96 (fun _ => ([],[],0))
private def f := computes middleHosts 1 1000 104 (finish globalProfile 0 xs)
private def g := computes ys 2 1500 112 (finish shardProfile 48 ys)

private theorem split_rows : captured.rows = a ++ b ++ c ++ d ++ f ++ g := by
  simp only [captured, observe, edges_length]
  rfl

theorem global_table : Table captured.rows globalProfile xs 0 0 0 globalEntry := by
  apply table_of_slice [] (b ++ c ++ d ++ f ++ g) rfl
  rw [split_rows]
  simp only [List.nil_append, List.append_assoc]
  rfl

theorem shard_table : Table captured.rows shardProfile ys 1 1 48 shardEntry := by
  apply table_of_slice a (c ++ d ++ f ++ g)
  · simp only [a, transfers, List.length_map, edges_length]; rfl
  · rw [split_rows]
    simp only [List.append_assoc]
    rfl

theorem gather_table : Table captured.rows gatherProfile ys 2 0 72 gatherEntry := by
  apply table_of_slice (a ++ b) (d ++ f ++ g)
  · simp only [a,b, transfers, List.length_map, List.length_append, edges_length]; rfl
  · rw [split_rows]
    simp only [List.append_assoc]
    rfl

theorem begin_table : TimerTable captured.rows xs 0 2000 96 (fun _ => ([],[],0)) := by
  apply timers_of_slice (a ++ b ++ c) (f ++ g)
  · simp only [a,b,c, transfers, List.length_map, List.length_append, edges_length]; rfl
  · rw [split_rows]
    simp only [List.append_assoc]
    rfl

theorem middle_table : TimerTable captured.rows middleHosts 1 1000 104
    (finish globalProfile 0 xs) := by
  apply timers_of_slice (a ++ b ++ c ++ d) g
  · simp only [a,b,c,d, transfers, computes, List.length_map, List.length_mapIdx,
      List.length_append, edges_length]; rfl
  · rw [split_rows]
    rfl

theorem out_table : TimerTable captured.rows ys 2 1500 112 (finish shardProfile 48 ys) := by
  apply timers_of_slice (a ++ b ++ c ++ d ++ f) []
  · simp only [a,b,c,d,f, transfers, computes, List.length_map, List.length_mapIdx,
      List.length_append, edges_length]; rfl
  · rw [split_rows, List.append_nil]
    rfl

open RecursiveGuard

/-- Project a checker stage into the same image columns using the checker's
own flow ordinal, interval and gate computation. -/
def replay (p : Profile) (hosts : List Nat) (group carrier base : Nat)
    (entry : Nat → Waits) (e : Recursive.Edge) : Row :=
  let id := fun x : Recursive.Edge => base + x.ordinal (algorithm p.op) p.ranks
  transfer p hosts group carrier (id e) e.rank (e.peer p.ranks) e.step (e.phase == .allGather)
    (e.chunk p.ranks p.total)
    (e.gate (algorithm p.op) p.ranks p.total id (entry (hosts.getD e.rank 0)))

theorem replay_eq {p : Profile} {e : Edge} (h : p.fits = true) (he : e ∈ edges p)
    (hosts : List Nat) (group carrier base : Nat) (entry : Nat → Waits) :
    replay p hosts group carrier base entry (wire e) = sent p hosts group carrier base entry e := by
  have label : ((wire e).phase == .allGather) = e.gather := by
    cases e with | mk gather r step => cases gather <;> rfl
  simp only [replay, label, gate_ids h he, ordinal he, RecursiveGuard.peer, chunk h he,
    sent, flowId, required, waits]
  cases hw : e.waits p <;> rfl

structure Checked (rows : List Row) (p : Profile) (hosts : List Nat) (group carrier base : Nat)
    (entry : Nat → Waits) : Prop where
  admitted : profile p.op hosts p.total = some p
  valid : Recursive.fits (algorithm p.op) p.ranks p.total = true
  schedule : (Recursive.stages (algorithm p.op) p.ranks).map
    (replay p hosts group carrier base entry) = transfers p hosts group carrier base entry
  lookup : ∀ e ∈ edges p,
    rows[flowId p base e]? = some (replay p hosts group carrier base entry (wire e))
  release : ∀ e ∈ edges p,
    let row := sent p hosts group carrier base entry e
    (wire e).matchesLog (algorithm p.op) p.ranks p.total (flowId p base e)
      (row.acks, row.inbound, row.progress.headD 0) = true

theorem check_table {rows : List Row} {p : Profile} {hosts : List Nat}
    {group carrier base : Nat} {entry : Nat → Waits}
    (table : Table rows p hosts group carrier base entry)
    (accepted : profile p.op hosts p.total = some p) (h : p.fits = true)
    (room : base + p.count ≤ 2^64) (len : hosts.length = p.ranks)
    (external : ∀ src ∈ hosts, External base p.count (entry src)) :
    Checked rows p hosts group carrier base entry := by
  refine ⟨accepted, (admission p).mpr h, ?_, ?_, ?_⟩
  · rw [stages, List.map_map]
    exact List.map_congr_left fun e he => replay_eq h he _ _ _ _ _
  · intro e he
    rw [replay_eq h he]
    exact table e he
  · intro e he
    change (wire e).matchesLog _ _ _ _ (waits p base e (entry (hosts.getD e.rank 0))) = true
    rw [matches_iff h he, LogWaits, flowId, Nat.add_sub_cancel_right]
    refine ⟨Nat.le_add_left _ _, room, ?_⟩
    split
    · rename_i first
      rw [waits, (waits_none he).mpr first]
      apply external
      have hr := (mem_edges.mp he).2.1
      rw [List.getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · unfold waits required
      cases hw : e.waits p <;> rfl

structure Verified (x : Capture) : Prop where
  exactRows : x = captured
  size : x.rows.length = 120
  globalTransfers : Checked x.rows globalProfile xs 0 0 0 globalEntry
  scatterTransfers : Checked x.rows shardProfile ys 1 1 48 shardEntry
  gatherTransfers : Checked x.rows gatherProfile ys 2 0 72 gatherEntry
  initial : TimerTable x.rows xs 0 2000 96 (fun _ => ([],[],0))
  middle : TimerTable x.rows middleHosts 1 1000 104 (finish globalProfile 0 xs)
  final : TimerTable x.rows ys 2 1500 112 (finish shardProfile 48 ys)

theorem verified : Verified captured := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, begin_table, middle_table, out_table⟩
  · rw [captured, observe_length, edges_length, edges_length, edges_length]
    rfl
  · apply check_table global_table (by decide +kernel) (by decide) (by decide) rfl
    unfold External
    decide +kernel
  · apply check_table shard_table (by decide +kernel) (by decide) (by decide) rfl
    unfold External
    decide +kernel
  · apply check_table gather_table (by decide +kernel) (by decide) (by decide) rfl
    unfold External
    decide +kernel

end RecursiveWitness
