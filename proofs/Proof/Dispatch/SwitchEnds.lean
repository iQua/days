import Proof.Dispatch.SwitchLanding
import Proof.Dispatch.CreditChoice
import Proof.Dispatch.HostArm
import Proof.Dispatch.SwitchGate

/-! # A frame that ends at a switch

A pause frame or a credit return changes the link control of the port and may wake the
transmitter. It joins no queue. `ended` gives `Touched` for every such call, from the
switch row that it writes, the class order, the end of the packet and the wake-up. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm


/-- The packet of a wake-up, by its number. -/
def tokenOf (p : Nat) : event.PayloadId := ⟨BitVec.ofNat _ p⟩

theorem token_val (id : event.PayloadId) : tokenOf id.val = id := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt id.bv.isLt

/-- What a frame leaves at the port of an LP. -/
def rung (rest : Kept) (wake : Bool) (next : Option event.PayloadId) (a : Raw) (seq : U64) : Landing Kept :=
  { rest := rest, wake := wake, place := none, seen := none, mark := false
    rows := next.toList.map fun id => Host.wake { a with payload := id } seq }

/-- **A call that ends its packet and changes the link control of one port.** `order` is
    the class order of the port after the call. -/
theorem ended {SPRAY : Bool} {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {good : Kept → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {x y : Rust} {a : Raw} {slot : Nat} {R : Row Kept} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {s s' : RustTime.image.SwitchState} {q q' : RustTime.image.SwitchQueueState} {next : Option event.PayloadId}
    {blank out : Children} {last : U64} {wake : Bool} {control : Option RustTime.image.SwitchLinkControl}
    {sentBits : SentBits} (sent : sentBits = fix.sent)
    (faces : Facing SPRAY x.image good fix x a slot R e)
    (single : Routing.Inventory x.image x.switch_states.val) (ordinary : Routing.adaptive x.image = false)
    (at' : x.switch_states.val[slot]? = some s) (one : s.queues.val = [q])
    (states : y.switch_states.val = x.switch_states.val.set slot s')
    (shape : s' = { s with queues := s'.queues, next_origin_seq := last }) (one' : s'.queues.val = [q'])
    (port : q' = { q with pfc := control, tx_ready_pending := wake })
    (records : recordsOf control = recordsOf q.pfc) (options : optionsOf control = optionsOf q.pfc)
    (fifo : high control = high q.pfc) (tuned : tuningOf q' = tuningOf q) (mix : SwitchArm.Compatible control)
    (waits : ∀ id, next = some id → id.val ∈ R.queue) (stay : control.isSome = q.pfc.isSome)
    (bytes : y.switch_queue_bytes = x.switch_queue_bytes)
    (orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i)
    (others : y.hosts = x.hosts ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧ y.superseded_timers = x.superseded_timers ∧
      y.local_node = x.local_node ∧ y.image = x.image ∧ y.spray = x.spray ∧ y.has_selective_roce = x.has_selective_roce)
    (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    (lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p)
    (drops : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y))
    (sends : scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq blank = ok (.Ok (), last, out))
    (control' : ∃ h, HostArm.kindOf e.descriptor.kind = .pfc h) (silent : ledger y = ledger x)
    (stays : good { R.rest with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot })
    (lines : Classes { R.rest with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot }
      last.val (seenIn x R.queue)) :
    ∃ N, Touched image course fits sentBits good x y ⟨a.target.val, .switch, slot⟩ a R N e
      (rung { R.rest with
        queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } wake next a
        s.next_origin_seq) s.next_origin_seq blank out := by
  subst sent
  obtain ⟨hosts', segments, timers, whole, net, spray, flag⟩ := others
  obtain ⟨counts, batch⟩ := HostArm.token_sent sends
  have old := row_at (sentBits := fix.sent) (hosts := HostArm.hosts fix.sent) at'
  obtain rfl := Option.some.inj (old.symm.trans faces.old)
  have M := moved_of (sentBits := fix.sent) at' states (fun i _ => by rw [bytes]) orders (by rw [one']; rfl)
    single ordinary hosts' timers whole net (.of net spray) ⟨flag, segments, congrArg _ hosts'⟩
  have line : waitingPackets q' = waitingPackets q := by rw [port]; simp only [waitingPackets, fifo]
  have kept : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').rest =
      { (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
        queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } := by
    rw [shape]; simp only [row, one, one', Row.one, Row.busy, Row.sent, Row.queue, Row.wake, Row.committed, portRow, PortRow.waiting_one,
      List.map_cons, List.map_nil, List.tail_cons, List.mapIdx_nil, bytes, net, List.map_cons, List.map_nil, List.head?_cons, Option.map_some,
      Option.bind_some, line]
    simp only [port, records, options, erase]
  have wfq : wfqOf { (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } =
        wfqOf (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest := by
    simp only [wfqOf, row, one, List.map_cons, List.map_nil, erase]
  refine ⟨_, { old := faces.old, own := M.new, single := M.single, hosts := hosts', segments := segments, timers := timers
               whole := whole, net := net, paths := .of net spray, calm := M.calm, records := fun n p => .inl (HostArm.held_switch at' states hosts' (fun _ _ => by
                 rw [one', one, port]; simp only [List.head?_cons, Option.bind_some, records]) (fun _ _ => by
                 rw [one', one, port]; simp only [List.head?_cons, Option.bind_some, options]))
               store := store, start := rfl, row := ?_, batch := ⟨last, batch⟩
               within := by simp [rung], marking := by simp [rung], waits := by simp [rung], joins := by simp [rung]
               cutting := by simp [rung], saves := by simp [rung], names := ?_
               lengths := fun p _ stays => lengths p stays
               ends := fun _ => ⟨_, drops, rfl⟩
               other := fun p other _ => SwitchArrive.drop_other drops other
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
  · change HostArm.wiresOf [{ erase q with pfc := unrecorded control }] = _
    have tuned' : tuningOf { erase q with pfc := unrecorded control } = tuningOf (erase q) := by
      rw [show ({ erase q with pfc := unrecorded control } : RustTime.image.SwitchQueueState) = erase { q with pfc := control } from rfl,
        tuningOf_erase, tuningOf_erase, ← tuned, port]; rfl
    simp only [HostArm.wiresOf, List.map_cons, List.map_nil, tuned']
    simp [row, one, erase, stay]
  · rw [← kept]
    rw [shape]
    simp only [row, one, one', Row.one, Row.busy, Row.sent, Row.queue, Row.wake, Row.committed, portRow, PortRow.waiting_one,
      List.map_cons, List.map_nil, List.tail_cons, List.mapIdx_nil, line, rung, Landing.queue, List.head?_cons, Option.map_some, Option.bind_some,
      Option.getD_some, Option.any_some, List.length_map, counts]
    simp only [port]
  · have wire : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').wire =
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).wire := by
      rw [shape]; simp only [Row.wire, row, one, one', Row.one, Row.busy, Row.sent, Row.queue, Row.wake, Row.committed, portRow, PortRow.waiting_one,
      List.map_cons, List.map_nil, List.tail_cons, List.mapIdx_nil, line, List.head?_cons, Option.map_some, Option.bind_some]
      simp only [port]
    rw [wire]
    simp only [rung, Landing.waiting, Landing.queue]
    have c := faces.clock
    exact { named := c.named, valid := fun w eq => c.valid w (wfq ▸ eq), tagged := fun w eq => c.tagged w (wfq ▸ eq)
            counted := fun w eq => c.counted w (wfq ▸ eq) }
  · intro w eq
    exact faces.behind w (wfq ▸ eq)
  · have cursor : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').cursor = last.val := by
      rw [shape]; rfl
    rw [cursor]
    refine ⟨lines, ?_, fun r eq => ?_⟩
    · have same : SwitchArm.headers { (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
          queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } =
            SwitchArm.headers (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest := by
        rw [SwitchArrive.headers_erase (q := { q with pfc := control }) rfl, SwitchArrive.headers_erase (q := q) (by simp [row, one]), fifo]
      simp only [rung, Landing.waiting]
      rw [behind_same same]
      refine faces.lines.order.leave (.refl _) (.of ?_ _)
      change [(erase q).scheduler] = _
      simp [row, one]
    · obtain rfl := List.singleton_inj.mp eq
      exact (compatible_unrecorded _).mpr mix

end DispatchProof.SwitchReady
