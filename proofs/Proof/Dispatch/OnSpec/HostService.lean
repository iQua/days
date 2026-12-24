import Proof.Dispatch.OnSpec.HostLink
import Proof.Dispatch.OnSpec.Service

/-! # The queue of a host, and the steps that are no protocol step

The card of a host takes the first packet of the queue whose class is not paused, or a sender that has a packet to send
(`takes`). `HostSends` is the step that takes the packet of the queue. The turn of a sender is in `HostTurn`. The steps in
`Rests` do no protocol work: each case says why no protocol has work at this event, and fixes the whole step. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type}

/-- **What a host sends from its queue**, for every kind of link: the card has taken the queue, and the packet that leaves is
    the first one whose class is not paused. `LinkStep` says what becomes of the round and of the credits. No sender changes. An
    acknowledgment or a NACK of HPCC arrives at the next LP with the telemetry that it had here. -/
def HostSends (r : Setting HeapT M A Y) (port : Model.Port (Role HostArm.Kept)) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ i stamp packet link, takes k.net k.state waiting = some .queue ∧ firstOf k.net k.state.pfc waiting = some i ∧
    waiting[i]? = some (some (stamp, packet)) ∧
    LinkStep k.net k.state.generators.val (if control packet.kind then none else some 0) (some packet.size_bytes.val) k.state.pfc link ∧
    Departs r.image port a seq input i
      { k with state := { k.state with pfc := link }, records := without k.records (some (stamp, packet)) } res ∧
    (r.HPCC = true → reply packet.kind = true → ∃ child ∈ res.children, child.kind = .remoteArrival ∧
      res.nextState.committedService = [child.payload] ∧ r.values.carried child.payload child.target = k.records child.payload)

/-- **The steps of a host that do no protocol work.** -/
inductive Rests (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop
  /-- A wake-up that finds nobody for the card. -/
  | wake (kind : a.kind = .TxReady) (none' : takes input.privateState.rest.net input.privateState.rest.state
      input.privateState.waiting = none) (dozes : Dozes input res)
  /-- The last bit of a packet has left. The next wake-up has the name of this packet, if the card takes somebody now. -/
  | sent (kind : a.kind = .TxComplete) (ends : ServiceEnds a seq input
      (if (takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting).isSome
        then some a.payload.val else none) input.privateState.rest res)
  /-- A timer that is not one of a queue pair, and that no TCP sender of the host waits for. -/
  | stale (kind : a.kind = .RetransmissionTimeout) (unpaired : ¬Ticks r.image a)
      (none' : ∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false)
      (follows : Follows input a mark seq (still input input.privateState.rest) res)
  /-- Data without a transport arrives, and no notification point of DCQCN has its flow. The host counts it. In a run without Swift or without
      HPCC this holds for data of these transports too. -/
  | delivered (kind : a.kind = .RemoteArrival) (packet : image.PacketDescriptor) (count : U64) (brought : Brings r.values.content a packet)
      (plain : PlainKind r.HPCC packet.kind)
      (unwatched : packet.kind = .Data → Unwatched input.privateState.rest.state.dcqcn_receivers packet.flow)
      (counts : count.val = input.privateState.rest.state.received_packets.val + 1)
      (follows : Follows input a mark seq (still input { input.privateState.rest with
        state := { input.privateState.rest.state with received_packets := count } }) res)
  /-- A packet of the image enters the queue of its source, and no sender of the host has its flow. The host counts it. -/
  | preloaded (kind : a.kind = .PacketArrival) (time : Option Nat) (packet : image.PacketDescriptor) (count : U64)
      (brought : r.brings a = some (time, packet)) (alone : input.privateState.rest.finds packet.flow none)
      (counts : count.val = input.privateState.rest.state.sourced_packets.val + 1)
      (follows : Follows input a mark seq (inject input a { packet with ecn_marked := r.values.marks a }
        (r.values.carried a.payload.val a.target.val) ⟨{ input.privateState.rest.state with sourced_packets := count },
          input.privateState.rest.segments, [], [], sourceWake input a⟩) res)

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- **The end of a service at a host does no protocol work.** -/
theorem host_finishes (call : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Rests r a mark seq input res :=
  .sent (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) (ends_of call)

/-- **If the card takes the queue, a packet may leave.** Each place at the card is the place of a sender. -/
theorem queue_first {net : image.SimulationImage} {s : image.HostState} {seen : List Seen}
    (seats : Attended net s.generators.val (waitingOf s.pfc)) (queue : takes net s seen = some .queue) :
    ∃ i, firstOf net s.pfc seen = some i := by
  by_contra none'
  have none' : firstOf net s.pfc seen = none := by simpa [Option.eq_none_iff_forall_not_mem] using none'
  unfold takes at queue
  simp only [none', frontOf, Option.map_none] at queue
  have chosen := (CardSpec.Card.sends_eq_some.mp queue).1
  have mem := (CardSpec.Card.first_eq_some.mp (CardSpec.Card.choose_eq_some (by simp) chosen)).1
  rcases CardSpec.Card.mem_ready.mp mem with ⟨k, _, inside⟩ | ⟨plain, _⟩
  · cases port : s.pfc with
    | none => simp [cardOf, port] at inside
    | some link =>
      rw [port] at seats inside
      obtain ⟨g, at', _⟩ := (seats.2 k _).mp (by simpa [cardOf, card] using inside)
      exact absurd (List.getElem?_eq_some_iff.mp at').1 (Nat.lt_irrefl _)
  · cases plain

/-- **A wake-up at a host whose card takes no sender**, for any stamp that the packet gets as it leaves. -/
theorem sends_of {write} {net : image.SimulationImage} (now : OccursAt net slot input.privateState.rest)
    (queue : ∀ p, takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting ≠ some (.sender p))
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSends r (writing write r.port) a seq input res ∨ Rests r a mark seq input res := by
  have ready := serves_ready call
  have seats := now.attended
  rw [← now.occurs.image] at seats
  rcases departs_or_dozes call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
  · refine .inr (.wake ready ?_ dozes)
    have none' : picked input.privateState.rest input.privateState.waiting = none := none'
    unfold picked at none'
    cases takes' : takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting with
    | none => rfl
    | some choice =>
      cases choice with
      | sender p => exact absurd takes' (queue p)
      | queue =>
        obtain ⟨i, first⟩ := queue_first seats takes'
        rw [ite_eq_left takes', first] at none'
        cases none'
  have picks : picked input.privateState.rest input.privateState.waiting = some i := picks
  unfold picked at picks
  split at picks
  case isFalse => cases picks
  rename_i takes'
  have departs : Departs r.image (writing write r.port) a seq input i (spend input.privateState.rest input.privateState.waiting[i]?.join) res := departs
  obtain ⟨s, d, arr, next, leaves, state, sent, _⟩ := _root_.id departs
  obtain ⟨stamp, packet, waits, _, _⟩ := leaves.packet
  rw [waits, Option.join_some] at departs
  have fits : ∀ c, creditOf input.privateState.rest.state.pfc = some c →
      packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val := by
    intro c credit
    have afford := (CardSpec.Card.sends_eq_some.mp takes').2
    unfold covers at afford
    rw [credit, picks] at afford
    simpa [waits, affords] using afford
  refine .inl ⟨i, stamp, packet, _, takes', picks, waits, .leaves seats fits, departs, fun on brings => ?_⟩
  have hands : r.HPCC = true → ∀ x, input.privateState.waiting[i]?.join = some x → reply x.2.kind = true →
      r.values.carried s.payload.val s.target.val = input.privateState.rest.records s.payload.val := leaves.handed
  refine ⟨(s.arrival arr next).wire, ?_, rfl, by rw [state]; rfl, hands on (stamp, packet) (by rw [waits]; rfl) brings⟩
  rw [sent]
  change _ ∈ (_ ++ servicePair s d arr next).map Recorded.wire
  simp [servicePair]

theorem host_sends {net : image.SimulationImage} (now : OccursAt net slot input.privateState.rest)
    (queue : ∀ p, takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting ≠ some (.sender p))
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    HostSends r r.port a seq input res ∨ Rests r a mark seq input res := by
  have := sends_of (write := fun _ d => d) now queue (by rw [writing_none rfl]; exact call)
  rwa [writing_none rfl] at this

end DispatchProof.OnSpec
