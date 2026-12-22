import Proof.Dispatch.SwitchLanding
import Proof.Dispatch.CreditChoice
import Proof.Dispatch.HostArm
import Proof.Dispatch.HostCase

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

/-- The wake-up as it is sent. -/
theorem rang {a : Raw} {next : Option event.PayloadId} {seq last : U64} {before out : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Wake next) a seq before = ok (.Ok (), last, out)) :
    last.val = seq.val + next.toList.length ∧
      Batch a seq before (next.toList.map fun id => Host.wake { a with payload := id } seq) last out := by
  cases next with
  | none => cases same run; exact ⟨rfl, .nil ..⟩
  | some id =>
    simp only [scalar.pfc.egress.Suffix.emit] at run
    obtain ⟨phase, named, wrote⟩ := HostArm.emitted_one rfl run
    have two : phase = 2#u16 := UScalar.eq_of_val_eq named
    subst two
    exact ⟨(wrote_spec wrote).2.1, .cons wrote (.nil ..)⟩

/-- **A call that ends its packet and changes the link control of one port.** `order` is
    the class order of the port after the call. -/
theorem ended {SPRAY : Bool} {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {good : Kept → Prop} {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {x y : Rust} {a : Raw} {slot : Nat} {R : Row Kept} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {s s' : RustTime.image.SwitchState} {q q' : RustTime.image.SwitchQueueState} {next : Option event.PayloadId}
    {blank out : Children} {last : U64} {wake : Bool} {control : Option RustTime.image.SwitchLinkControl}
    {sentBits : SentBits} (sent : sentBits = fix.sent)
    (faces : Facing SPRAY good fix x a slot R e)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (at' : x.switch_states.val[slot]? = some s) (one : s.queues.val = [q])
    (states : y.switch_states.val = x.switch_states.val.set slot s')
    (shape : s' = { s with queues := s'.queues, next_origin_seq := last }) (one' : s'.queues.val = [q'])
    (port : q' = { q with pfc := control, tx_ready_pending := wake })
    (records : recordsOf control = recordsOf q.pfc) (stay : control.isSome = q.pfc.isSome)
    (bytes : y.switch_queue_bytes = x.switch_queue_bytes)
    (orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i)
    (others : y.hosts = x.hosts ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧ y.superseded_timers = x.superseded_timers ∧
      y.local_node = x.local_node ∧ y.image = x.image ∧ y.spray = x.spray ∧ y.has_selective_roce = x.has_selective_roce)
    (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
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
  obtain ⟨counts, batch⟩ := rang sends
  have old := row_at (sentBits := fix.sent) (hosts := HostArm.hosts fix.sent) at'
  obtain rfl := Option.some.inj (old.symm.trans faces.old)
  have M := moved_of (sentBits := fix.sent) at' states (fun i _ => by rw [bytes]) orders (by rw [one']; rfl)
    single hosts' timers whole net (.of net spray) ⟨flag, segments, congrArg _ hosts'⟩
  have kept : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').rest =
      { (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
        queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } := by
    rw [shape]; simp only [row, one, one', bytes, net, List.map_cons, List.map_nil, List.head?_cons, Option.map_some,
      Option.bind_some, port, records, erase]
  have wfq : wfqOf { (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest with
      queues := [{ erase q with pfc := unrecorded control }], order := orderAt y.switch_pfc_orders slot } =
        wfqOf (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest := by
    simp only [wfqOf, row, one, List.map_cons, List.map_nil, erase]
  refine ⟨_, { old := faces.old, own := M.new, single := M.single, hosts := hosts', segments := segments, timers := timers
               whole := whole, net := net, paths := .of net spray, calm := M.calm, records := fun n p => .inl (HostArm.held_switch at' states hosts' fun _ _ => by
                 rw [one', one, port]; simp only [List.head?_cons, Option.bind_some, records])
               store := store, start := rfl, row := ?_, batch := ⟨last, batch⟩
               within := by simp [rung], marking := by simp [rung], waits := by simp [rung], joins := by simp [rung]
               ends := fun _ => ⟨_, drops, rfl⟩
               other := fun p other _ => HostArm.drop_other drops other
               sends := ?_, alone := ?_, good := stays, clock := ?_, behind := ?_, lines := ?_, wires := ?_
               noted := by
                 obtain ⟨h, k⟩ := control'
                 simp only [Landing.notes, k]; exact .silent silent }⟩
  · rw [← kept]
    rw [shape]
    simp only [row, one, one', port, rung, Landing.queue, List.head?_cons, Option.map_some, Option.bind_some,
      Option.getD_some, Option.any_some, List.length_map, counts]
  · intro c inside
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp inside
    exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · intro c inside d _ arrives
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp inside
    rcases arrives with k | k <;> cases k
  · have wire : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').wire =
        (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s).wire := by
      rw [shape]; simp only [Row.wire, row, one, one', port, List.head?_cons, Option.map_some, Option.bind_some]
    rw [wire]
    simp only [rung, Landing.waiting, Landing.queue]
    have c := faces.clock
    rw [show seenIn x (Row.wire _) = seenIn x _ ++ seenIn x _ from List.map_append] at c
    exact { named := c.named, valid := fun w eq => c.valid w (wfq ▸ eq), tagged := fun w eq => c.tagged w (wfq ▸ eq)
            counted := fun w eq => c.counted w (wfq ▸ eq) }
  · intro w eq
    exact faces.behind w (wfq ▸ eq)
  · have cursor : (row fix.sent y.switch_queue_bytes y.switch_pfc_orders y.image slot s').cursor = last.val := by
      rw [shape]; rfl
    rw [cursor]
    refine ⟨lines, faces.lines.order.leave (.refl _) (.of ?_ _)⟩
    change [(erase q).scheduler] = _
    simp [row, one]
  · change HostArm.wiresOf [{ erase q with pfc := unrecorded control }] = _
    simp [HostArm.wiresOf, row, one, erase, stay]

end DispatchProof.SwitchReady
