import Proof.Hierarchy.Observe
import Proof.Broadcast.Volume

/-!
The CI witness orders transfers by channel then source rank, followed by
two one-host timers. The root and terminal both differ from rank zero.
The rail topology maps each physical host to its own node. Every local
message uses a distinct directed lane and C4's port model with a 500-byte MSS.
-/

namespace BroadcastWitness

open BroadcastSpec

abbrev Row := RecursiveWitness.Row
abbrev Capture := RecursiveWitness.Capture
abbrev Waits := RecursiveWitness.Waits
abbrev TimerTable := RecursiveWitness.TimerTable

def p : Profile := ⟨5,5003,2,[[0,1,2,3,4],[3,1,2,4,0]]⟩
def hosts := [2,3,1,5,0]
def enter (h : Nat) : Waits := if h = 1 then ([8],[],0) else ([],[],0)

def flowId (p : Profile) (e : Edge) := (edges p).idxOf e

def waits (p : Profile) (e : Edge) (entry : Waits) : Waits :=
  match e.wait p with
  | none => entry
  | some prior => ([],[flowId p prior],(prior.chunk p).2)

def finish (p : Profile) (hosts : List Nat) (h : Nat) : Waits :=
  let r := hosts.idxOf h
  let ins := receipts p r
  ((sends p r).map (flowId p), ins.map (flowId p), (ins.map fun e => (e.chunk p).2).sum)

def transfer (p : Profile) (hosts : List Nat) (id r dst channel step : Nat)
    (chunk : Nat × Nat) (w : Waits) : Row :=
  let src := hosts.getD r 0
  let target := hosts.getD dst 0
  let routed := src / 2 != target / 2
  let car := if routed then [0,chunk.2,500] else [3,chunk.2,1,HierarchyWitness.lane chunk.2]
  ⟨[0,0,p.ranks,r,10,p.total,5,channel,step,0,7,chunk.1,chunk.2],
    [id,src,target,src,target,0,0,routed.toNat], car, w.1, w.2.1, [w.2.2,0,0,0]⟩

def sent (p : Profile) (hosts : List Nat) (entry : Nat → Waits) (e : Edge) : Row :=
  transfer p hosts (flowId p e) e.rank (e.target p) e.channel e.step
    (e.chunk p) (waits p e (entry (hosts.getD e.rank 0)))

def transfers (p : Profile) (hosts : List Nat) (entry : Nat → Waits) : List Row :=
  (edges p).map (sent p hosts entry)

def captured : Capture :=
  let channels := String.intercalate "|" (toString p.root ::
    p.rings.map fun ring => String.intercalate ";" (ring.map toString))
  let hs := String.intercalate ";" (hosts.map toString)
  let group := s!"collective,0,0x63617374,0x626567696e,{hs},,{channels},broadcast,equal_remainder_last,tcp,,0,0,0,{p.total},500,"
  let initial := "compute,0,0x626567696e,,1,,,,,compute,,0,0,2000,0,0,"
  let final := "compute,1,0x6f7574,0x63617374,3,,,,,compute,,0,0,1000,0,0,"
  ⟨[group,initial,final], transfers p hosts enter ++
    RecursiveWitness.computes [1] 0 2000 p.count (fun _ => ([],[],0)) ++
    RecursiveWitness.computes [3] 1 1000 (p.count + 1) (finish p hosts)⟩

theorem valid : p.valid = true := by decide

theorem size : captured.rows.length = 10 := by
  simp only [captured, List.length_append, transfers, List.length_map, edges_length valid]
  rfl

def Table (rows : List Row) (p : Profile) (hosts : List Nat) (entry : Nat → Waits) : Prop :=
  ∀ e ∈ edges p, rows[flowId p e]? = some (sent p hosts entry e)

theorem table : Table captured.rows p hosts enter := by
  intro e he
  have lt := List.idxOf_lt_length_of_mem he
  simp only [captured, List.append_assoc, flowId]
  rw [List.getElem?_append_left (by simpa [transfers] using lt), transfers,
    List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  rfl

theorem begin_table : TimerTable captured.rows [1] 0 2000 8 (fun _ => ([],[],0)) := by
  apply RecursiveWitness.timers_of_slice (transfers p hosts enter)
    (RecursiveWitness.computes [3] 1 1000 9 (finish p hosts))
  · simp only [transfers, List.length_map, edges_length valid]; rfl
  · rfl

theorem out_table : TimerTable captured.rows [3] 1 1000 9 (finish p hosts) := by
  apply RecursiveWitness.timers_of_slice
    (transfers p hosts enter ++ RecursiveWitness.computes [1] 0 2000 8 (fun _ => ([],[],0))) []
  · simp only [List.length_append, transfers, List.length_map, edges_length valid]; rfl
  · rw [List.append_nil]; rfl

/-- Both terminal waits refer to incoming messages; neither is an ACK. -/
theorem terminal : finish p hosts 3 = ([],[0,6],5003) := by decide +kernel

end BroadcastWitness
