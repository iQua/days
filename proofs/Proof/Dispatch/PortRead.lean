import Proof.Dispatch.TimerBuffer
import Proof.Dispatch.InRun

/-! # The port named by the parent event

A ready event names a queue, even when that queue serves a different
packet. On a link arrival the routing choice precedes the queue lookup.
The two successful reads below use the same state as the dispatcher.
Clearing the borrowed timer buffer is immaterial. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live EventProof Completion

/-- Read the port through the shipped lookup. Only calls that succeed
    enter a run. The value outside the successful branch is unused. -/
def readSlot (x : Rust) (n : image.NodeDescriptor) (a : Raw) : Nat :=
  match (scalar.TransitionState.switch_port x n a.payload).match with
  | .ok (.Ok (_, j)) => j.val
  | _ => 0

def portRead (spray : Bool) (net : image.SimulationImage) (x : Rust) (a : Raw) : Nat :=
  let x := Into.emptied x
  match net.nodes.val.find? (fun n => n.id == a.target) with
  | none => 0
  | some n =>
    match a.kind with
    | .TxReady => readSlot x n a
    | .RemoteArrival =>
      if spray then
        match (scalar.adaptive.TransitionState.adaptive_choice x n a.payload).match with
        | .ok (.Ok _, y) => readSlot y n a
        | _ => 0
      else readSlot x n a
    | _ => 0

variable {net : image.SimulationImage} {x y : Rust} {n : image.NodeDescriptor}
  {a : Raw} {spray : Bool} {s j : Usize}

private theorem found_node {S : StateFamily} {im : SimulationImage S}
    (ids : UniqueNodeIds im) (nodes : net.nodes.val.map descriptor = im.nodes)
    (mem : descriptor n ∈ im.nodes) (owns : n.id = a.target) :
    net.nodes.val.find? (fun m => m.id == a.target) = some n := by
  have present : n ∈ net.nodes.val := by
    rw [← nodes] at mem
    obtain ⟨m, present, same⟩ := List.mem_map.mp mem
    exact descriptor_injective same ▸ present
  obtain ⟨m, hit⟩ : ∃ m, net.nodes.val.find? (fun m => m.id == a.target) = some m :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨n, present, by simp [owns]⟩)
  have same : m.id = n.id := by simpa [owns] using List.find?_some hit
  have here : descriptor m ∈ im.nodes := by rw [← nodes]; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hit)
  have eq := List.inj_on_of_nodup_map ids here mem (show (descriptor m).id = (descriptor n).id from congrArg UScalar.val same)
  rw [hit, descriptor_injective eq]

variable {S : StateFamily} {im : SimulationImage S}

theorem portRead_ready (ids : UniqueNodeIds im) (nodes : net.nodes.val.map descriptor = im.nodes)
    (mem : descriptor n ∈ im.nodes) (owns : n.id = a.target) (idle : Into.held x = [])
    (kind : a.kind = .TxReady)
    (got : scalar.TransitionState.switch_port x n a.payload = ok (.Ok (s, j))) :
    portRead spray net x a = j.val := by
  simp only [portRead, Into.idle idle, found_node ids nodes mem owns, kind, readSlot, got, Result.match.ok]

theorem portRead_arrival (ids : UniqueNodeIds im) (nodes : net.nodes.val.map descriptor = im.nodes)
    (mem : descriptor n ∈ im.nodes) (owns : n.id = a.target) (idle : Into.held x = [])
    (kind : a.kind = .RemoteArrival)
    (choose : if spray then scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), y) else y = x)
    (got : scalar.TransitionState.switch_port y n a.payload = ok (.Ok (s, j))) :
    portRead spray net x a = j.val := by
  cases spray
  · change y = x at choose
    subst y
    simp [portRead, Into.idle idle, found_node ids nodes mem owns, kind, readSlot, got, Result.match.ok]
  · change scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), y) at choose
    simp [portRead, Into.idle idle, found_node ids nodes mem owns, kind, choose, readSlot, got, Result.match.ok]

end DispatchProof.SwitchArm
