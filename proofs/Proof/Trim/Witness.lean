import Proof.Trim.Adapter
import Proof.Trim.Service
import Proof.Departure.Service
import Proof.Selective.Trim
import Proof.Queue.TrimRecord

/-! A scalar run of the three-flow example with a two-packet byte limit
and the departure ramp. At the last switch the three data packets arrive
in one nanosecond. The header wins the port. The first data packet then
sees exactly the marking threshold behind it. -/

namespace TrimWitness

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce_selective
open TrimProof QueueRole SelectiveProof

structure Capture where
  seed : Nat
  policy : List Nat
  limits : List Nat
  facts : List Nat
  origin : List Nat
  rows : List (List Nat)
  waiting : List (List Nat)
  high : List Nat
  data : List Nat
  header : List Nat
  peer : List Nat
  bits : List Nat
  nack : List Nat
  deriving DecidableEq, Repr

def captured : Capture where
  seed := 7
  policy := [8192, 4096, 4096, 1, 1]
  limits := [64, 4096, 4096]
  facts := [0, 0, 0, 0, 8192, 4096, 4096, 64]
  origin := [13, 2]
  rows := [[1656, 0, 6, 0, 17, 8192, 4096, 0, 0],
           [1662, 2, 6, 0, 14, 4096, 4096, 0, 1],
           [828, 2, 5, 0, 14, 0, 4096, 0, 0]]
  waiting := [[14, 4096, 0], [16, 4096, 0]]
  high := [0, 1, 2, 2162]
  data := [2, 4096, 0, 0, 0, 0]
  header := [2, 64, 0, 0, 0, 0, 1]
  peer := [16384, 4096, 8, 64, 0, 0, 0]
  bits := [0]
  nack := [0, 0, 4096, 0, 0, 1]

def limits : trim.TrimConfig where
  size_bytes := 64#u64
  trimmed_capacity_bytes := 4096#u64
  control_capacity_bytes := 4096#u64

def policy : model.EcnRampPolicy where
  capacity_bytes := 8192#u64
  kmin_bytes := 4096#u64
  kmax_bytes := 4096#u64
  pmax_numerator := 1#u64
  pmax_denominator := 1#u64

def ramp := QueueProof.ramp (EcnProof.cfg policy)

def facts : trim.TrimScenario where
  lossless := false
  weighted_fair := false
  dcqcn := false
  unlimited_data := false
  ramp_capacity_bytes := some 8192#u64
  smallest_trimmable_bytes := some 4096#u64
  largest_data_bytes := 4096#u64
  largest_control_bytes := 64#u64

def scenario : TrimSpec.Scenario :=
  ⟨false, false, false, .ramp ramp, [4096, 4096, 4096], 4096, 64⟩

/-- The live image supplies all eight inputs of the refusal check. -/
theorem image_admitted :
    Facts facts scenario ∧ TrimSpec.refusal scenario (configOf limits) = none ∧
      trim.refusal facts limits = ok none := by
  have holds : Facts facts scenario := by constructor <;> rfl
  have allowed : TrimSpec.refusal scenario (configOf limits) = none := by decide +kernel
  obtain ⟨r, check, same⟩ := TrimProof.refusal_refines facts scenario limits holds
  rw [allowed, Option.map_eq_none_iff] at same
  exact ⟨holds, allowed, same ▸ check⟩

def eventAtCut : event.Event where
  key := { time_ns := 1656#u64, phase := 0#u16, origin_node := 13#u64, origin_seq := 2#u64 }
  target := 6#u64
  payload := 17#u64
  kind := .RemoteArrival

def dataHeader : RoceDataHeader where
  psn := 0#u64
  sent_time_ns := 0#u64
  retransmission := false

def packet : PacketDescriptor where
  id := eventAtCut.payload
  flow := 2#u64
  size_bytes := 4096#u64
  ecn_marked := false
  kind := .RoceData dataHeader

def receiver : RoceSelectiveReceiverState where
  flow := packet.flow
  total_bytes := 16384#u64
  mtu_bytes := 4096#u64
  reorder_packets := 8#u32
  ack_size_bytes := 64#u64
  expected_ord := 0#u64
  expected_psn := 0#u64
  high_ord := 0#u64
  received := Slice.from [0#u64] (by simp; scalar_tac)

def header := QueueRecord.cutHeader dataHeader true

def chunk (id : Nat) : TrimSpec.Packet := ⟨id, 4096, .data true, false⟩
def waiting : TrimSpec.Port := { TrimSpec.Port.empty with data := [chunk 14, chunk 16] }
def shortened := TrimSpec.trim (configOf limits) true (chunk 17)
def both : TrimSpec.Port := { waiting with high := [shortened], trimmed := 1 }
def sending : TrimSpec.Port := { both with high := [], busy := some shortened }
def next : TrimSpec.Port := { sending with busy := none, departed := 1 }

def expected : TrimSpec.Nack where
  target := { targetOrd := 0, targetPsn := 0, ceEcho := false }
  reason := .trimmedLastHop
  retransmission := false
  choice := none

theorem policy_ok : ramp.admissible := by
  unfold QueueSpec.Ramp.admissible
  decide +kernel

theorem receiver_ok : ReceiverInv receiver := by
  have ring : RingInv receiver.received 0 0 := by
    refine ⟨by decide, by decide, le_rfl, by decide, ?_⟩
    intro w hw b _ bit
    have zero : w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show w < 1 from hw))
    simp [sliceBit, wordVal, bitAt, receiver, zero] at bit
  unfold ReceiverInv
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ring, Or.inl rfl⟩

/-- Three admissions at the same instant, then one high and one data service. -/
def Replay (seed : Nat) : Prop :=
  let arrive := fun p i => TrimSpec.arrive (configOf limits) (.ramp ramp) true
    (QueueSpec.variate seed 6 0 i) p (chunk i) .departure
  let first := { TrimSpec.Port.empty with data := [chunk 14] }
  arrive TrimSpec.Port.empty 14 = some (first, .queued) ∧
    arrive first 16 = some (waiting, .queued) ∧ arrive waiting 17 = some (both, .trimmed) ∧
    TrimSpec.serve TrimSpec.fifo both = some (sending, some shortened) ∧
    TrimSpec.complete sending = some next ∧
    TrimSpec.serve TrimSpec.fifo next =
      some ({ next with data := [chunk 16], busy := some (chunk 14) }, some (chunk 14))

theorem replay : Replay captured.seed := by
  unfold Replay
  decide +kernel

/-- The executed data decision and high queue operations can be composed on
the captured port, with the same payload at admission and service. -/
def Cut : Prop :=
    ∃ q q' q'' size id,
      trim.TrimQueueState.new limits = ok q ∧ Holds q waiting ∧
      scalar.queue.decide (.EcnRampAtDeparture policy) 0#u64 2#u64 8192#u64 packet
        7#u64 eventAtCut 0#u64 = ok (.Ok .Drop) ∧
      trim.arrive q packet.id packet.size_bytes (.Data .Drop true) = ok (.Trimmed size, q') ∧
      size.val = shortened.bytes ∧ Holds q' both ∧
      trim.next_high q' = ok (some id) ∧ id.val = packet.id.val ∧
      trim.take_high q' size = ok (some id, q'') ∧ Holds q'' sending

theorem cut_and_serve : Cut := by
  obtain ⟨q, start, cfg, holds⟩ := new_refines limits
  have here : Holds q waiting := ⟨holds.order, holds.bytes, holds.count⟩
  have valid : Admitted (.EcnRampAtDeparture policy) := (QueueProof.policy_spec policy).mpr policy_ok
  have drop := decide_spec _ valid 0#u64 2#u64 8192#u64 packet 7#u64 eventAtCut 0#u64
  have decision : QueueRole.decision (.EcnRampAtDeparture policy) 0#u64 2#u64 8192#u64 packet
      7#u64 eventAtCut 0#u64 = some .drop := by decide +kernel
  rw [decision] at drop
  obtain ⟨a, out, q', decideRun, step, spec, kept, _, size⟩ :=
    data_arrival _ valid 0#u64 2#u64 8192#u64 7#u64 0#u64 packet eventAtCut q waiting true true
      here rfl rfl rfl (by decide) (by decide)
  rw [drop] at decideRun
  have denied : a = .drop := by
    cases a <;> simp [QueueProof.answer, verdict] at decideRun ⊢
  subst a
  rw [cfg] at spec kept size
  have arrived : TrimSpec.arrive (configOf limits) (.ramp ramp) true (QueueSpec.variate 7 6 0 17)
      waiting (chunk 17) .departure = some (both, .trimmed) := replay.2.2.1
  change TrimSpec.arrive (configOf limits) (.ramp ramp) true (QueueSpec.variate 7 6 0 17)
      waiting (chunk 17) .departure = some (after (configOf limits) true waiting (chunk 17) out) at spec
  rw [arrived] at spec
  cases out with
  | Trimmed n =>
    have count : n.val = shortened.bytes := size n rfl
    have used : Holds q' both := kept
    obtain ⟨id, q'', port, first, named, take, serve, rest, _⟩ :=
      serve_high TrimSpec.fifo q' both shortened [] n used rfl rfl count
    rw [show TrimSpec.serve TrimSpec.fifo both = some (sending, some shortened) from replay.2.2.2.1] at serve
    simp only [Option.some.injEq, Prod.mk.injEq] at serve
    rw [← serve.1] at rest
    exact ⟨q, q', q'', n, id, start, here, drop, step, count, used, first, named, take, rest⟩
  | _ => simp [after] at spec

/-- At the first hop there is no data behind packet 14. At the next
switch packet 16 is still waiting when 14 starts, so 14 leaves marked. -/
def Leaves (seed : Nat) : Prop :=
  let send := fun node depth => QueueSpec.MarkPoint.departure.leave (.ramp ramp)
    depth (chunk 14).asData (QueueSpec.variate seed node 0 14)
  send 5 0 = ((chunk 14).asData, some ⟨0, 4096, false, false, .enqueue⟩) ∧
    send 6 (TrimSpec.bytesOf [chunk 16]) =
      ({ (chunk 14).asData with ce := true }, some ⟨4096, 4096, false, true, .mark⟩)

theorem leaves : Leaves captured.seed := by
  unfold Leaves
  decide +kernel

def answer : TrimSpec.ReceiverResult where
  state := receiverState receiver
  frontierAdvance := 0
  reply := some expected

def Response (c : Capture) : Prop :=
  trim.trimmed_header dataHeader true = ok header ∧
    TrimSpec.onTrimmed receiver.mtu_bytes.val receiver.total_bytes.val receiver.reorder_packets.val
      (receiverState receiver) (arrivalOf header shortened.ce none) = some answer ∧
    ∃ n, trim.answer_trimmed receiver header shortened.ce = ok (.Nack n) ∧
      Says receiver.mtu_bytes.val n expected ∧
      c.nack = [n.acknowledgment.val, n.echoed_sent_time_ns.val, n.acknowledged_bytes.val,
        n.retransmission.toNat, n.ce_echo.toNat, (match n.reason with | .TrimmedLastHop => 1 | _ => 0)]

theorem response : Response captured := by
  have closed : TrimSpec.onTrimmed receiver.mtu_bytes.val receiver.total_bytes.val receiver.reorder_packets.val
      (receiverState receiver) (arrivalOf header shortened.ce none) = some answer := by decide +kernel
  refine ⟨rfl, closed, ?_⟩
  obtain ⟨a, call, proof⟩ := answer_refines receiver header shortened.ce none (by decide)
  rw [closed] at proof
  cases a with
  | Invalid => contradiction
  | Silent => cases proof
  | Nack n =>
    obtain ⟨out, someNack, relation, _, echo, bytes⟩ := proof
    change some expected = some out at someNack
    cases someNack
    refine ⟨n, call, relation, ?_⟩
    rw [relation.psn, echo, bytes, relation.retransmission, relation.ce, relation.reason]
    rfl

/-- Projection shared with the Rust capture. The first row is the low
queue refusal. The other two are the departures checked by `Leaves`. -/
def Projected (c : Capture) : Prop :=
  let times := QueueSpec.serviceTimes eventAtCut.key.time_ns.val shortened.bytes 100000000000 500
  c.seed = 7 ∧ c.origin = [eventAtCut.key.origin_node.val, eventAtCut.key.origin_seq.val] ∧
  c.policy = [policy.capacity_bytes.val, policy.kmin_bytes.val, policy.kmax_bytes.val,
    policy.pmax_numerator.val, policy.pmax_denominator.val] ∧
  c.limits = [limits.size_bytes.val, limits.trimmed_capacity_bytes.val, limits.control_capacity_bytes.val] ∧
  c.facts = [facts.lossless.toNat, facts.weighted_fair.toNat, facts.dcqcn.toNat,
    facts.unlimited_data.toNat, (facts.ramp_capacity_bytes.getD 0#u64).val,
    (facts.smallest_trimmable_bytes.getD 0#u64).val, facts.largest_data_bytes.val,
    facts.largest_control_bytes.val] ∧
  c.rows = [[eventAtCut.key.time_ns.val, eventAtCut.key.phase.val, eventAtCut.target.val, 0, packet.id.val,
              TrimSpec.bytesOf waiting.data, packet.size_bytes.val, packet.ecn_marked.toNat, shortened.ce.toNat],
            [times.1, 2, 6, 0, 14, TrimSpec.bytesOf [chunk 16], 4096, 0, 1],
            [828, 2, 5, 0, 14, 0, 4096, 0, 0]] ∧
  c.waiting = sending.data.map (fun x => [x.payload, x.bytes, x.ce.toNat]) ∧
  c.high = [TrimSpec.bytesOf waiting.high, sending.trimmed, sending.data.length, times.2] ∧
  c.data = [packet.flow.val, packet.size_bytes.val, dataHeader.psn.val, dataHeader.sent_time_ns.val,
    dataHeader.retransmission.toNat, packet.ecn_marked.toNat] ∧
  c.header = [packet.flow.val, shortened.bytes, header.psn.val, header.sent_time_ns.val,
    header.retransmission.toNat, shortened.ce.toNat, header.last_hop.toNat] ∧
  c.peer = [receiver.total_bytes.val, receiver.mtu_bytes.val, receiver.reorder_packets.val,
    receiver.ack_size_bytes.val, receiver.expected_ord.val, receiver.expected_psn.val, receiver.high_ord.val] ∧
  c.bits = sliceBits receiver.received

def Realized (c : Capture) : Prop :=
  Projected c ∧ Facts facts scenario ∧ trim.refusal facts limits = ok none ∧
    ramp.admissible ∧ ReceiverInv receiver ∧ Replay c.seed ∧ Cut ∧ Leaves c.seed ∧ Response c

theorem applies : Realized captured :=
  ⟨by unfold Projected; decide +kernel, image_admitted.1, image_admitted.2.2,
    policy_ok, receiver_ok, replay, cut_and_serve, leaves, response⟩

end TrimWitness
