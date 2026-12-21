import Proof.Recursive.Observe
import Proof.Hierarchy.Volume
import Proof.Nvlink.Spec

/-!
Each witness image contains a single hierarchy followed in canonical order
by its timers. The rail fabric assigns each GPU its own node of the same ID.
Both examples use a 500-byte MSS and C4's 2.4 Tbit/s, 25 ns port model.
Every message using a given local lane has the same size in each image.
-/

namespace HierarchyWitness

open HierarchySpec

abbrev Row := RecursiveWitness.Row
abbrev Capture := RecursiveWitness.Capture
abbrev Waits := RecursiveWitness.Waits
abbrev TimerTable := RecursiveWitness.TimerTable

def fabric (n stride : Nat) : NvlinkSpec.Rail :=
  ⟨n, stride, 2400000000000, 25, false⟩

def localDelay (bytes : Nat) : Nat :=
  2 * 25 + NvlinkSpec.ceilDiv (NvlinkSpec.scale * bytes) 2400000000000 +
    NvlinkSpec.ceilDiv (NvlinkSpec.scale * min bytes 500) 2400000000000

def lane (bytes : Nat) := localDelay bytes - 1

theorem delay_eq (n stride bytes : Nat) (positive : 0 < bytes) :
    (fabric n stride).portDelay bytes 1 500 = NvlinkSpec.fits (localDelay bytes) := by
  simp [NvlinkSpec.Rail.portDelay, Nat.ne_of_gt positive]
  rfl

theorem lead_eq (bytes : Nat) : NvlinkSpec.lead (localDelay bytes) (lane bytes) = 1 := by
  unfold NvlinkSpec.lead lane localDelay
  omega

def flowId (p : Profile) (e : Edge) := (edges p).idxOf e

def pair (p : Profile) (s t : Edge) : Waits :=
  ([flowId p s], [flowId p t], (t.chunk p).2)

def finish (p : Profile) (hosts : List Nat) (src : Nat) : Waits :=
  match last p (hosts.idxOf src) with
  | none => ([],[],0)
  | some (s,t) => pair p s t

def waits (p : Profile) (e : Edge) (entry : Waits) : Waits :=
  match e.waits p with
  | none => entry
  | some (s,t) => pair p s t

def transfer (p : Profile) (stride : Nat) (hosts : List Nat) (id r dst step : Nat)
    (gather rail : Bool) (chunk : Nat × Nat) (w : Waits) : Row :=
  let src := hosts.getD r 0
  let target := hosts.getD dst 0
  let car := if rail then [0,chunk.2,500] else [3,chunk.2,1,lane chunk.2]
  ⟨[0,0,p.ranks,r,9,p.total,gather.toNat,p.channel stride,step,0,6,chunk.1,chunk.2],
    [id,src,target,src,target,0,0,rail.toNat], car, w.1, w.2.1, [w.2.2,0,0,0]⟩

def sent (p : Profile) (stride : Nat) (hosts : List Nat)
    (entry : Nat → Waits) (e : Edge) : Row :=
  transfer p stride hosts (flowId p e) e.rank (e.target p) e.step e.gather (e.rail p)
    (e.chunk p) (waits p e (entry (hosts.getD e.rank 0)))

def transfers (p : Profile) (stride : Nat) (hosts : List Nat) (entry : Nat → Waits) : List Row :=
  (edges p).map (sent p stride hosts entry)

def entry (p : Profile) (hosts : List Nat) (h : Nat) : Waits :=
  ([p.count + hosts.idxOf h],[],0)

def observe (p : Profile) (stride : Nat) (hosts : List Nat) (named : Bool) : Capture :=
  let hs := String.intercalate ";" (hosts.map toString)
  let nm := if named then "0x77696465" else ""
  let group := s!"collective,0,{nm},0x626567696e,{hs},,{p.localRanks};{p.servers},hierarchical_allreduce,equal_remainder_last,tcp,,0,0,0,{p.total},500,"
  let initial := s!"compute,0,0x626567696e,,{hs},,,,,compute,,0,0,2000,0,0,"
  let final := s!"compute,1,0x6f7574,0x77696465,{hs},,,,,compute,,0,0,1000,0,0,"
  let rows := transfers p stride hosts (entry p hosts) ++
    RecursiveWitness.computes hosts 0 2000 p.count (fun _ => ([],[],0))
  if named then
    ⟨[group,initial,final], rows ++
      RecursiveWitness.computes hosts 1 1000 (p.count + hosts.length) (finish p hosts)⟩
  else ⟨[group,initial], rows⟩

theorem observe_length (p : Profile) (stride : Nat) (hosts : List Nat) (named : Bool) :
    (observe p stride hosts named).rows.length =
      p.count + hosts.length + (if named then hosts.length else 0) := by
  cases named <;> simp [observe, transfers, RecursiveWitness.computes, edges_length, Nat.add_assoc]

def Table (rows : List Row) (p : Profile) (stride : Nat) (hosts : List Nat)
    (enter : Nat → Waits) : Prop :=
  ∀ e ∈ edges p, rows[flowId p e]? = some (sent p stride hosts enter e)

theorem transfer_table (p : Profile) (stride : Nat) (hosts : List Nat) (named : Bool) :
    Table (observe p stride hosts named).rows p stride hosts (entry p hosts) := by
  intro e he
  have lt := List.idxOf_lt_length_of_mem he
  cases named <;>
    simp only [observe, Bool.false_eq_true, ↓reduceIte, List.append_assoc, flowId] <;>
    rw [List.getElem?_append_left (by simpa [transfers] using lt), transfers,
      List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf lt] <;> rfl

theorem begin_table (p : Profile) (stride : Nat) (hosts : List Nat) (named : Bool) :
    TimerTable (observe p stride hosts named).rows hosts 0 2000 p.count (fun _ => ([],[],0)) := by
  apply RecursiveWitness.timers_of_slice (transfers p stride hosts (entry p hosts))
    (if named then RecursiveWitness.computes hosts 1 1000 (p.count + hosts.length) (finish p hosts)
      else [])
  · simp [transfers, edges_length]
  · cases named <;> simp [observe]

theorem out_table (p : Profile) (stride : Nat) (hosts : List Nat) :
    TimerTable (observe p stride hosts true).rows hosts 1 1000 (p.count + hosts.length)
      (finish p hosts) := by
  apply RecursiveWitness.timers_of_slice
    (transfers p stride hosts (entry p hosts) ++
      RecursiveWitness.computes hosts 0 2000 p.count (fun _ => ([],[],0))) []
  · simp [transfers, edges_length, RecursiveWitness.computes]
  · simp [observe]

end HierarchyWitness
