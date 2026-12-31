import Proof.Accept.NsccValidation
import Proof.Dispatch.OnSpec.NsccWhole

/-! # Transferring the empty history to the first state of the run

The synchronized host rows, queues and live arrivals are projections of
the actual scalar state. The packet table in that state came from the
initial image. A waiting packet may have its ECN bit erased. -/

namespace DispatchProof.Accept.NsccSource

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective DaysExecutor DispatchSpec
open Model Completion SwitchArm HostArm Assembly OnSpec
open OnSpec.Nscc (history Travels Waits)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}
  {e : NsccSource r.net} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
  {x : Rust} {m : MachineState Rows} {mode : scalar.ObservationMode}

/-- A queue entry for either kind of LP names a resident of the image. -/
theorem waiting_from (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x m)
    {node : NodeDescriptor} (mem : node ∈ r.image.nodes) {time : Option Nat} {d : image.PacketDescriptor}
    (waiting : some (time, d) ∈ (m.localState node).privateState.waiting) :
    ∃ q ∈ r.net.initial_packets.val, d.id = q.id ∧ d.flow = q.flow ∧ d.kind = q.kind := by
  have row := sync.arena _ mem
  change (((hostStorage r.values.sent).rows x node.kind).map (decode ((hostStorage r.values.sent).table x)))[node.stateSlot]? = _ at row
  obtain ⟨R, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ row)
  rw [← eq] at waiting
  change some (time, d) ∈ R.queue.map _ at waiting
  obtain ⟨k, _, here⟩ := List.mem_map.mp waiting
  obtain ⟨u, table, is⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨entry, stored, rfl⟩ := Option.map_eq_some_iff.mp (show (packets x k).map resident = some u from table)
  change Start.packets x k = some entry at stored
  rw [start.table] at stored
  obtain ⟨q, look, rfl⟩ := Option.map_eq_some_iff.mp stored
  cases is
  exact ⟨q, Start.image_packet (List.mem_of_find?_eq_some look), rfl, rfl, rfl⟩

theorem waiting_packet (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x m)
    {node : NodeDescriptor} (mem : node ∈ r.image.nodes) {time : Option Nat} {d : image.PacketDescriptor}
    (waiting : some (time, d) ∈ (m.localState node).privateState.waiting) :
    ∃ q ∈ r.net.initial_packets.val, d.flow = q.flow ∧ d.kind = q.kind :=
  let ⟨q, mq, _, flow, kind⟩ := waiting_from start sync mem waiting
  ⟨q, mq, flow, kind⟩

/-- A live arrival carries the corresponding entry of the same table. -/
theorem pending_from (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x m)
    {b : DaysExecutor.Event} (mem : b ∈ m.pending) (remote : b.kind = .remoteArrival)
    {d : image.PacketDescriptor} (carries : Carries r b d) : d ∈ r.net.initial_packets.val ∧ d.id.val = b.payload := by
  have during : r.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨c, here, next, _⟩ := during.comes _ mem (.inl remote)
  obtain ⟨_, sent⟩ := carries
  obtain rfl := Option.some.inj (next.symm.trans sent)
  obtain ⟨entry, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets x b.payload).bind _ = _ from here)
  change Start.packets x b.payload = some entry at stored
  rw [start.table] at stored
  obtain ⟨q, look, rfl⟩ := Option.map_eq_some_iff.mp stored
  split at is
  · cases is
  · cases is; exact ⟨Start.image_packet (List.mem_of_find?_eq_some look), by simpa using List.find?_some look⟩

theorem pending_packet (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x m)
    {b : DaysExecutor.Event} (mem : b ∈ m.pending) (remote : b.kind = .remoteArrival)
    {d : image.PacketDescriptor} (carries : Carries r b d) : d ∈ r.net.initial_packets.val :=
  (pending_from start sync mem remote carries).1

/-- The initial state read by every arm has the same two tables, the
    same generators and the same stage records as its image. -/
theorem Fresh.initial (a : e.Fresh s n) (start : Start.Starts r.net mode x)
    (sync : Synced r.image r.shape x m) : (history r (e.pair s n)).At m (e.first s n) := by
  have quiet {node : NodeDescriptor} (mem : node ∈ r.image.nodes) {time : Option Nat} {d : image.PacketDescriptor}
      (waiting : some (time, d) ∈ (m.localState node).privateState.waiting) :
      d.flow = e.generator.flow → ¬ Nscc.Watched d.kind := by
    obtain ⟨q, mq, flow, kind⟩ := waiting_packet start sync mem waiting
    rw [flow, kind]
    exact a.quiet q mq
  constructor
  · rintro ⟨id, k, slot⟩ mem
    cases k with
    | switch => exact fun _ _ waiting flow => Nscc.irrelevant (quiet mem waiting flow)
    | host =>
      obtain ⟨h, here, state, _⟩ := host_at sync mem
      obtain ⟨len, copies⟩ := List.forall₂_iff_get.mp start.hosts
      have inside := (List.getElem?_eq_some_iff.mp here).1
      have low : slot < r.net.host_states.val.length := by rw [len]; exact inside
      have copy := copies slot low inside
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp here).2] at copy
      let initial := r.net.host_states.val[slot]
      have gens : h.generators = initial.generators := by rw [copy.1]
      have stages : h.stages = initial.stages := by rw [copy.1]
      have sel : h.roce_selective = initial.roce_selective := by rw [copy.1]
      refine ⟨fun atSource => ?_, ?_, fun _ _ waiting flow => Nscc.irrelevant (quiet mem waiting flow)⟩
      · have eq : slot = e.node.state_slot.val := congrArg NodeDescriptor.stateSlot atSource
        have own : initial = e.host := Option.some.inj ((List.getElem?_eq_getElem low).symm.trans (by rw [eq]; exact e.slot))
        rw [state]
        change Nscc.Sender _ _ _ _ h.roce_selective h.generators.val h.stages.val
        rw [sel, gens, stages, own]
        exact a.sender m
      · rw [state, first_empty]
        change Nscc.Peer _ _ h.roce_selective
        rw [sel]
        exact a.peer initial (List.getElem_mem low)
  · intro b mem remote d carries flow
    exact Nscc.irrelevant (a.quiet _ (pending_packet start sync mem remote carries) flow)

end DispatchProof.Accept.NsccSource
