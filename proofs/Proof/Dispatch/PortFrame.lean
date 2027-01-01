import Proof.Dispatch.PortCompletion
import Proof.Dispatch.CompletionArm

/-! # The frame around a completion of one port -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model Completion

variable {bits : SentBits} {x y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {old out : alloc.vec.Vec event.Event} {slot i : Nat} {s u : image.SwitchState}
    {q q' : image.SwitchQueueState} {next : Option event.PayloadId}
    {e : StoreSpec.Entry image.PacketDescriptor} {rate : U64}
    (E : Effect x y node a old out slot i s u q q' next e rate)

include E in
theorem Effect.controls :
    u.queues.val.head?.bind (·.pfc) = s.queues.val.head?.bind (·.pfc) := by
  rw [E.queues, List.head?_eq_getElem?, List.head?_eq_getElem?]
  cases i with
  | zero =>
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp E.found).1, E.found]
    exact (advanced_keeps E.step).2.2.2
  | succ j => rw [List.getElem?_set_ne (Nat.succ_ne_zero j)]

include E in
theorem Effect.kept :
    let R := row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s
    let N := row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot u
    N.rest = { R.rest with queues := R.rest.queues.set i (erase q') } := by
  obtain ⟨queue, _, _, control⟩ := advanced_keeps E.step
  have wait : u.queues.val.head?.map (fun q => (waitingPackets q).map (·.val)) =
      s.queues.val.head?.map (fun q => (waitingPackets q).map (·.val)) := by
    rw [E.queues, List.head?_eq_getElem?, List.head?_eq_getElem?]
    cases i with
    | zero =>
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp E.found).1, E.found]
      simp only [Option.map_some, waitingPackets, freed, control, queue]
    | succ j => rw [List.getElem?_set_ne (Nat.succ_ne_zero j)]
  have reply : replies u = replies s := congrArg optionsOf E.controls
  have tail : u.queues.val.tail.mapIdx (fun j => portInfo x.switch_pfc_orders slot (replies u) (j+1)) =
      s.queues.val.tail.mapIdx (fun j => portInfo x.switch_pfc_orders slot (replies s) (j+1)) := by
    rw [reply]
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_tail, List.getElem?_tail, E.queues]
    by_cases at_j : i = j+1
    · subst i
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp E.found).1, E.found]
      simp only [Option.map_some, portInfo, waitingPackets, freed, control, queue]
    · rw [List.getElem?_set_ne at_j]
  simp only [row, wait, E.controls, tail, E.physical, E.arrived, E.dropped]
  rw [E.queues, List.map_set]
  rfl

include E in
theorem Effect.wires : HostArm.wires y.switch_states.val = HostArm.wires x.switch_states.val := by
  rw [HostArm.wires, E.states]
  refine HostArm.set_view E.read _ ?_
  rw [E.queues]
  refine HostArm.set_view E.found _ ?_
  rw [show tuningOf (freed q' next) = tuningOf q from
    (show tuningOf (freed q' next) = tuningOf q' from rfl).trans (advanced_tuning E.step)]
  simp only [freed, advanced_link E.step, (advanced_keeps E.step).2.2.2]

variable {R N : Row Kept} {p : PortRow} {id : Nat} {reserve : Bool}

theorem atPort_write {v : image.SwitchQueueState}
    (at_i : R.ports[i]? = some p) (busy : p.busy = some id)
    (ports : N.ports = R.ports.set i (p.finish reserve))
    (length : R.rest.queues.length = R.ports.length)
    (done : N.rest = { R.rest with queues := R.rest.queues.set i v }) :
    atPort N i = { atPort R i with queues := [v] } := by
  have h : R.Releases N id reserve := ⟨i, p, at_i, busy, ports⟩
  have inside : i < R.rest.queues.length := length ▸ (List.getElem?_eq_some_iff.mp at_i).1
  by_cases one : R.layout = none
  · obtain ⟨q, shape⟩ := List.length_eq_one_iff.mp (length.trans (R.layout_length.mp one))
    have : i = 0 := by rw [shape] at inside; simp at inside; exact inside
    rw [atPort_one one, atPort_one (h.single.mpr one), done, shape, this]
    rfl
  · simp only [atPort, Row.layout_some one, Row.layout_some (mt h.single.mp one), Kept.focus, done,
      List.getElem?_set_self inside, Option.toList_some]
    cases i <;> rfl

theorem port_mem {j : Nat} (at_j : R.ports[j]? = some p) {a : Nat} (wait : a ∈ p.queue) :
    a ∈ R.queue := by
  rw [Row.queue, PortRow.waiting_eq]
  exact List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? at_j, wait⟩

end DispatchProof.SwitchArm
