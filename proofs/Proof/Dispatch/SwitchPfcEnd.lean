import Proof.Dispatch.SwitchEnds
import Proof.Dispatch.AdmissionWrite

/-! # Finishing a control frame at a selected port

The store retires the frame. The switch updates a controller set, its
FIFO order and possibly a wake-up. Its queue contents and byte counters
stay put, as do the orders and side records of the other ports. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchArrive
open scoped HostArm

/-- The queue tag is recorded, but neither the controller-set operation
    nor the decision to release the class reads it. -/
theorem apply_tag {tag : U64} {a : Raw} {header : image.PfcHeader}
    {row : alloc.vec.Vec event.NodeId} {bits : Array Bool 8#usize} {change : scalar.pfc.Change}
    (run : scalar.pfc.apply row bits tag a header = ok change) :
    change.record.queue_id = tag ∧ change.record.priority = header.priority ∧
    scalar.pfc.apply row bits 0#u64 a header =
      ok { change with record := { change.record with queue_id := 0#u64 } } := by
  unfold scalar.pfc.apply at run ⊢
  obtain ⟨_, assign, run⟩ := bound run
  obtain ⟨_, empty, run⟩ := bound run
  obtain ⟨_, release, run⟩ := bound run
  obtain ⟨_, next, run⟩ := bound run
  obtain ⟨_, priority, run⟩ := bound run
  obtain ⟨⟨_, _⟩, index, run⟩ := bound run
  simp only [assign, bind_ok, empty, release]
  simp only [next, bind_ok, priority, index, uncurry]
  simp only [uncurry] at run
  split at run <;> rename_i h <;> cases same run <;> simp [h]

theorem ended_at {HPCC : Bool} {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {good : Kept → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {x y : Rust} {a : Raw} {slot j : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {s s' : RustTime.image.SwitchState} {q q' : RustTime.image.SwitchQueueState} {next : Option event.PayloadId}
    {blank out : Children} {last : U64} {wake : Bool} {control : Option RustTime.image.SwitchLinkControl}
    (faces : FacingAt HPCC fix x a slot j s q e)
    (single : Routing.Inventory x.image x.switch_states.val)
    (read : x.switch_states.val[slot]? = some s) (found : s.queues.val[j]? = some q)
    (states : y.switch_states.val = x.switch_states.val.set slot s')
    (shape : s' = { s with queues := s'.queues, next_origin_seq := last })
    (write : s'.queues.val = s.queues.val.set j q')
    (port : q' = { q with pfc := control, tx_ready_pending := wake })
    (records : recordsOf control = recordsOf q.pfc) (options : optionsOf control = optionsOf q.pfc)
    (fifo : high control = high q.pfc) (tuned : tuningOf q' = tuningOf q) (mix : SwitchArm.Compatible control)
    (waits : ∀ id, next = some id → id.val ∈ (waitingPackets q).map (·.val)) (stay : control.isSome = q.pfc.isSome)
    (bytes : y.switch_queue_bytes = x.switch_queue_bytes)
    (orders : ∀ i k, ¬(i = slot ∧ k = j) → orderAt y.switch_pfc_orders i k = orderAt x.switch_pfc_orders i k)
    (others : y.hosts = x.hosts ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧ y.superseded_timers = x.superseded_timers ∧
      y.local_node = x.local_node ∧ y.image = x.image ∧ y.spray = x.spray ∧ y.has_selective_roce = x.has_selective_roce)
    (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    (lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p)
    (drops : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y))
    (sends : scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq blank = ok (.Ok (), last, out))
    (control' : ∃ h, HostArm.kindOf e.descriptor.kind = .pfc h) (silent : ledger y = ledger x)
    (stays : good { (localPort fix.sent x slot j s) with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot j })
    (lines : SwitchArm.Classes { (localPort fix.sent x slot j s) with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot j }
      last.val (seenIn x ((waitingPackets q).map (·.val)))) :
    ∃ N, TouchedAt image course fits fix.sent good x y ⟨a.target.val, .switch, slot⟩ a
      (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s)
      N j (portRow fix.sent slot q) e
      (rung { (localPort fix.sent x slot j s) with
        queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot j }
        wake next a s.next_origin_seq) s.next_origin_seq blank out := by
  obtain ⟨hosts', segments, timers, whole, net, spray, flag⟩ := others
  obtain ⟨counts, batch⟩ := HostArm.token_sent sends
  have M := moved_ports_at (bits := fix.sent) read states (fun i _ => by rw [bytes])
    (fun i ne k => orders i k (fun h => ne h.1)) (same_links found write (by rw [port]))
    single hosts' timers whole net (.of net spray) ⟨flag, segments, congrArg _ hosts'⟩
  have line : waitingPackets q' = waitingPackets q := by rw [port]; simp only [waitingPackets, fifo]
  have physical : s'.physical_switch = s.physical_switch := by rw [shape]
  have arrived : s'.arrived_packets = s.arrived_packets := by rw [shape]
  have dropped : s'.dropped_packets = s.dropped_packets := by rw [shape]
  have cursor : s'.next_origin_seq = last := by rw [shape]
  have same : q'.pfc = control := by rw [port]
  obtain ⟨recordsN, optionsN⟩ := side_same found write (same ▸ records) (same ▸ options)
  let part := { (localPort fix.sent x slot j s) with
    queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot j }
  have picked : atPort (row fix.sent y.switch_queue_bytes y.switch_pfc_orders x.image slot s') j = part := by
    have size : s'.queues.val.length = s.queues.val.length := by simp [write]
    simp only [part, localPort, atPort_eq found, atPort_eq (next_port found write), counter, size, bytes,
      physical, arrived, dropped, line, optionsN, same, records]
    rw [port]; rfl
  have installed := row_replace_at (orders := x.switch_pfc_orders) (bytes := x.switch_queue_bytes)
    found write physical optionsN (fun k ne => orders slot k (fun h => ne h.2.symm)) (.inl (by rw [bytes])) picked
  have queues : (localPort fix.sent x slot j s).queues = [erase q] := (atPort_read found).1
  have wfq : wfqOf part = wfqOf (localPort fix.sent x slot j s) := by simp [wfqOf, part, queues]
  refine ⟨_, { old := faces.before.old, own := M.new, single := M.single, hosts := hosts', segments := segments, timers := timers
               whole := whole, net := net, paths := .of net spray, calm := M.calm, records := fun n p =>
                 .inl (HostArm.held_switch read states hosts' (fun _ _ => congrArg (recordIn · p) recordsN)
                   (fun _ _ => congrArg (replyIn · p) optionsN))
               store := store, start := rfl, batch := ⟨last, batch⟩
               ports := landing_ports (bytes := x.switch_queue_bytes) write (by rw [port]) (by rw [port]; rfl)
                 (by rw [line]; rfl)
               departed := by change s'.departed_packets.val = s.departed_packets.val; rw [shape]
               cursor := by change s'.next_origin_seq.val = _; rw [cursor, counts]; simp [rung]
               bounded := ⟨_, rfl⟩, rest := installed, picked := picked
               within := by simp [rung], marking := by simp [rung], waits := by simp [rung], joins := by simp [rung]
               cutting := by simp [rung], saves := by simp [rung], names := ?_
               lengths := fun p _ stays => lengths p stays
               ends := fun _ => ⟨_, drops, rfl⟩
               other := fun p other _ => drop_other drops other
               sends := ?_, alone := ?_, good := stays, clock := ?_, behind := ?_, lines := ?_, wires := ?_
               noted := by
                 obtain ⟨h, k⟩ := control'
                 simp only [Landing.notes, k]; exact .silent silent }⟩
  · intro c inside
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp inside
    exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · intro c inside _
    obtain ⟨id, mem, rfl⟩ := List.mem_map.mp inside
    exact .inl (waits id (Option.mem_toList.mp mem))
  · intro c inside d _ arrives
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp inside
    rcases arrives with k | k <;> cases k
  · change HostArm.wiresOf [{ erase q with pfc := unrecorded control }] =
      HostArm.wiresOf (localPort fix.sent x slot j s).queues
    have tuned' : tuningOf { erase q with pfc := unrecorded control } = tuningOf (erase q) := by
      rw [show ({ erase q with pfc := unrecorded control } : RustTime.image.SwitchQueueState) =
        erase { q with pfc := control } from rfl, tuningOf_erase, tuningOf_erase, ← tuned, port]; rfl
    rw [queues]
    simp only [HostArm.wiresOf, List.map_cons, List.map_nil, tuned']
    simp [erase, stay]
  · have c := faces.clock
    exact ⟨c.named, fun w eq => c.valid w (wfq ▸ eq), fun w eq => c.tagged w (wfq ▸ eq),
      fun w eq => c.counted w (wfq ▸ eq)⟩
  · intro w eq
    exact faces.behind w (wfq ▸ eq)
  · change Lines part s'.next_origin_seq.val (seenIn x ((waitingPackets q).map (·.val)))
    rw [cursor]
    refine ⟨lines, ?_, fun r eq => ?_⟩
    · have same : SwitchArm.headers part = SwitchArm.headers (localPort fix.sent x slot j s) := by
        rw [headers_erase (q := { q with pfc := control }) rfl, headers_erase queues, fifo]
      rw [behind_same same]
      refine faces.lines.order.leave (.refl _) (.of ?_ _)
      change [(erase q).scheduler] = _
      rw [queues]; rfl
    · obtain rfl := List.singleton_inj.mp eq
      exact (compatible_unrecorded _).mpr mix

end DispatchProof.SwitchReady
