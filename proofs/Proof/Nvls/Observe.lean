import Proof.Recursive.Observe
import Proof.Nvls.Volume

/-!
The witness observes one NVLS group on a permuted rail, between two compute
groups. The first sixteen slots interleave contributions and reductions. The
next twelve are per-receiver deliveries. Hosts and LPs coincide. The
independent schedule fixes the ID, endpoints, delay split, role, progress
counters and both ordered lists of dependencies of every action.
-/

namespace NvlsWitness

open NvlsSpec

abbrev Row := RecursiveWitness.Row
abbrev Capture := RecursiveWitness.Capture
abbrev Waits := RecursiveWitness.Waits
abbrev TimerTable := RecursiveWitness.TimerTable

def p : Profile := ⟨4,151073,[2,0],65536,37⟩
def a : Rail := ⟨8,4,2400000000000,25,1500⟩
def hosts := [3,1,0,2]
def timerHosts := [0,1,2,3]

def enter (h : Nat) : Waits := ([28+h],[],0)

def flowId (p : Profile) (e : Action) := p.actions.idxOf e

def waits (p : Profile) (e : Action) (entry : Waits) : Waits :=
  let w := if e.entry then entry else ([],[],0)
  ((w.1 ++ e.localWaits.map (flowId p)),
    (w.2.1 ++ (e.inbound p).map (flowId p)),
    w.2.2 + payload p (e.inbound p))

def finish (p : Profile) (hosts : List Nat) (h : Nat) : Waits :=
  let r := hosts.idxOf h
  ((p.sends r).map (flowId p), (p.receipts r).map (flowId p), payload p (p.receipts r))

/-- Every stripe whose head is either endpoint has a message in this
    direction. C4 reserves one nanosecond for the sender's local timer. -/
def lane (p : Profile) (a : Rail) (src dst : Nat) : Nat :=
  let stripes := (List.range p.stripes).filter fun j => p.head j == src || p.head j == dst
  ((stripes.map fun j => a.service (p.range j).2 - 1).min?).getD 0

def role (p : Profile) (a : Rail) (e : Action) : List Nat :=
  let j := e.index
  let msg (phase r : Nat) :=
    [0,0,p.ranks,e.source p,11,p.total,phase,channel a.width j,
     step (p.head j) r,0,8,(p.range j).1,(p.range j).2]
  match e with
  | .send _ r => msg 4 r
  | .reduce _ => [1,timerId 0 j,1,0,p.duration a j]
  | .deliver _ r => msg 5 r

def carrier (p : Profile) (a : Rail) (e : Action) : List Nat :=
  if e.isTimer then [2,0,0] else
  let d := lane p a (e.source p) (e.target p)
  let bytes := (p.range e.index).2
  [3,bytes,a.service bytes - d,d]

def stage (p : Profile) (a : Rail) (hosts : List Nat) (entry : Nat → Waits) (e : Action) : Row :=
  let src := hosts.getD (e.source p) 0
  let dst := hosts.getD (e.target p) 0
  let w := waits p e (entry src)
  ⟨role p a e, [flowId p e,src,dst,src,dst,0,0,0], carrier p a e,
    w.1,w.2.1,[w.2.2,0,0,(w.1.isEmpty && w.2.1.isEmpty).toNat]⟩

def stages (p : Profile) (a : Rail) (hosts : List Nat) (entry : Nat → Waits) : List Row :=
  p.actions.map (stage p a hosts entry)

def captured : Capture :=
  let heads := String.intercalate ";" (p.heads.map toString)
  let hs := String.intercalate ";" (hosts.map toString)
  let channels := s!"{heads}|{p.chunk}|{p.reduceNs}"
  let group := s!"collective,0,0x6e766c73,0x626567696e,{hs},,{channels},nvls_allreduce,equal_remainder_last,tcp,,0,0,0,{p.total},{a.mtu},"
  let initial := "compute,0,0x626567696e,,0;1;2;3,,,,,compute,,0,0,2000,0,0,"
  let final := "compute,1,0x6f7574,0x6e766c73,0;1;2;3,,,,,compute,,0,0,1000,0,0,"
  ⟨[group,initial,final], stages p a hosts enter ++
    RecursiveWitness.computes timerHosts 0 2000 28 (fun _ => ([],[],0)) ++
    RecursiveWitness.computes timerHosts 1 1000 32 (finish p hosts)⟩

theorem valid : p.valid = true := by decide

theorem admitted : p.admitted a hosts = true := by decide

theorem size : captured.rows.length = 36 := by
  simp only [captured, List.length_append, stages, List.length_map, actions_length valid]
  rfl

def Table (rows : List Row) (p : Profile) (a : Rail) (hosts : List Nat) (entry : Nat → Waits) : Prop :=
  ∀ e ∈ p.actions, rows[flowId p e]? = some (stage p a hosts entry e)

theorem table : Table captured.rows p a hosts enter := by
  intro e he
  have lt := List.idxOf_lt_length_of_mem he
  simp only [captured, List.append_assoc, flowId]
  rw [List.getElem?_append_left (by simpa [stages] using lt), stages,
    List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  rfl

theorem begin_table : TimerTable captured.rows timerHosts 0 2000 28 (fun _ => ([],[],0)) := by
  apply RecursiveWitness.timers_of_slice (stages p a hosts enter)
    (RecursiveWitness.computes timerHosts 1 1000 32 (finish p hosts))
  · simp only [stages, List.length_map, actions_length valid]; rfl
  · rfl

theorem out_table : TimerTable captured.rows timerHosts 1 1000 32 (finish p hosts) := by
  apply RecursiveWitness.timers_of_slice
    (stages p a hosts enter ++ RecursiveWitness.computes timerHosts 0 2000 28 (fun _ => ([],[],0))) []
  · simp only [List.length_append, stages, List.length_map, actions_length valid]; rfl
  · rw [List.append_nil]; rfl

end NvlsWitness
