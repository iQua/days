import Proof.Sack.Receive
import Proof.Sack.Steps

/-!
# Three events of the SACK incast

The scalar run of `configs/tcp_sack.toml` delivers a segment above a hole,
then its ACK enters recovery on flow 1. Flow 2 has a live timeout inside
recovery. The witness reads each state on both sides of its own event.
-/

namespace SackProof.Witness

open Aeneas Aeneas.Std Result RustTime SackSpec

structure DataRow where
  id : ℕ
  sequence : ℕ
  size : ℕ
  sent : ℕ
  again : Bool
  ce : Bool
deriving DecidableEq

structure ReceiverRow where
  edge : ℕ
  base : ℕ
  held : List Range
deriving DecidableEq

structure ReplyRow where
  id : ℕ
  size : ℕ
  edge : ℕ
  echo : ℕ
  ece : Bool
  count : ℕ
  acknowledged : ℕ
  blocks : List Range
deriving DecidableEq

structure SenderRow where
  total : ℕ
  mss : ℕ
  base : ℕ
  nxt : ℕ
  una : ℕ
  duplicates : ℕ
  recover : ℕ
  last : ℕ
  active : ℕ
  generation : ℕ
  deadline : ℕ
  srtt : ℕ
  variation : ℕ
  rto : ℕ
  window : ℕ
  threshold : ℕ
  phase : ℕ
  credit : ℕ
  reported : List Range
  again : ℕ
  high : ℕ
  rescue : ℕ
  limited : ℕ
  byTimer : ℕ
  marked : ℕ
deriving DecidableEq

structure Capture where
  flow : ℕ
  arrival : ℕ
  data : DataRow
  receiverBefore : ReceiverRow
  receiverAfter : ReceiverRow
  reply : ReplyRow
  feedback : ℕ
  before : SenderRow
  after : SenderRow
  repair : DataRow
  timedFlow : ℕ
  expiry : ℕ
  live : SenderRow
  expired : SenderRow
  retry : DataRow
deriving DecidableEq

def beforeAck : SenderRow where
  total := 100000
  mss := 1000
  base := 40
  nxt := 24000
  una := 10000
  duplicates := 2
  recover := 0
  last := 369
  active := 337
  generation := 11
  deadline := 1000141480
  srtt := 46864
  variation := 3590
  rto := 1000000000
  window := 12000
  threshold := 65535
  phase := 0
  credit := 0
  reported := [(11000, 13000)]
  again := 0
  high := 0
  rescue := 0
  limited := 2000
  byTimer := 0
  marked := 0

def beforeExpiry : SenderRow :=
  { beforeAck with
    una := 11000, duplicates := 0, recover := 24000, last := 386,
    active := 386, generation := 13, deadline := 1000234880, srtt := 48120, variation := 3986,
    window := 6000, threshold := 6000, phase := 2, reported := [(12000, 15000), (22000, 24000)],
    high := 11000, rescue := 11000, limited := 0 }

def captured : Capture where
  flow := 1
  arrival := 130320
  data := ⟨209, 13000, 1000, 97320, false, false⟩
  receiverBefore := ⟨10000, 40, [(11000, 13000)]⟩
  receiverAfter := ⟨10000, 40, [(11000, 14000)]⟩
  reply := ⟨579, 52, 10000, 97320, false, 1, 1000, [(11000, 14000), (0, 0), (0, 0), (0, 0)]⟩
  feedback := 150528
  before := beforeAck
  after :=
    { beforeAck with
      duplicates := 3, recover := 24000, last := 385, active := 385,
      generation := 12, deadline := 1000150528, window := 6000, threshold := 6000, phase := 2,
      reported := [(11000, 14000)], again := 1000, high := 11000, rescue := 11000 }
  repair := ⟨385, 10000, 1000, 150528, true, false⟩
  timedFlow := 2
  expiry := 1000234880
  live := beforeExpiry
  expired :=
    { beforeExpiry with
      last := 402, active := 402, generation := 14,
      deadline := 3000234880, rto := 2000000000, window := 1000, threshold := 3000, phase := 0,
      reported := [], again := 1000, high := 12000, byTimer := 12000 }
  retry := ⟨402, 11000, 1000, 1000234880, true, false⟩

private def u (n : ℕ) : U64 := ⟨BitVec.ofNat 64 n⟩
/-- Each captured list fits in the four checked cells. -/
private def index (n : ℕ) : Usize :=
  UScalar.ofNat (min n 4) (le_trans (min_le_right _ _) (by decide))

private theorem room {n : ℕ} (h : n ≤ 200003) : n ≤ Usize.max := by
  apply h.trans
  scalar_tac

private def cell (rs : List Range) (i : ℕ) : sack.Range :=
  let r := rs[i]?.getD (0, 0)
  ⟨u r.1, u r.2⟩

/-- The live rings all have four cells. Use head zero for the observed
logical order. Vacant cells and the physical head do not enter `Ring.view`. -/
def ring (rs : List Range) : Ring :=
  { cells := alloc.vec.Vec.from [cell rs 0, cell rs 1, cell rs 2, cell rs 3] (by apply room; change 4 ≤ 200003; decide)
    head := 0#usize
    len := index rs.length }

def DataRow.segment (d : DataRow) : Segment := ⟨d.sequence, d.size, d.again⟩

def ReceiverRow.receiver (r : ReceiverRow) : Receiver := ⟨r.edge, r.held⟩

def ReplyRow.packet (r : ReplyRow) : Ack := ⟨r.edge, r.blocks.take r.count, r.echo, r.ece, r.size⟩

def ReplyRow.ack (r : ReplyRow) : sack.SackAck :=
  { edge := u r.edge, echoed_sent_time_ns := u r.echo, ece := r.ece
    blocks :=
      { count := index r.count
        ranges := Array.from [cell r.blocks 0, cell r.blocks 1, cell r.blocks 2, cell r.blocks 3] rfl } }

def SenderRow.gen (r : SenderRow) : Gen :=
  { total_bytes := u r.total, mss_bytes := u r.mss, ack_size_bytes := u r.base
    next_sequence := u r.nxt, highest_ack := u r.una, bytes_in_flight := u (r.nxt - r.una)
    duplicate_acks := u r.duplicates, recovery_high_sequence := u r.recover
    last_attempt := u r.last, timer_generation := u r.generation
    active_timer := some {
      attempt := u r.active, sequence := u r.una, deadline_ns := u r.deadline,
      generation := u r.generation, rto_ns := u r.rto }
    srtt_ns := u r.srtt, rtt_var_ns := u r.variation, rto_ns := u r.rto
    control := .Reno {
      mss_bytes := u r.mss, cwnd_bytes := u r.window, ssthresh_bytes := u r.threshold
      phase := match r.phase with
        | 0 => .SlowStart
        | 1 => .CongestionAvoidance
        | _ => .FastRecovery
      duplicate_acks := u r.duplicates, recovery_high_sequence := u r.recover, ca_credit := u r.credit } }

def SenderRow.board (r : SenderRow) : Board :=
  { ranges := ring r.reported, again := u r.again, high_rxt := u r.high, rescue := u r.rescue,
    limited := u r.limited, by_timer := u r.byTimer, marked := u r.marked }

def SenderRow.sender (r : SenderRow) : Sender := senderOf r.gen r.board (some r.deadline)

def SenderRow.valid (r : SenderRow) : Prop := Rep r.gen r.board (some r.deadline)

def receiverStart (c : Capture) : sack.SackReceiver :=
  { sorted := ring c.receiverBefore.held, recent := ring c.receiverBefore.held }

def start (c : Capture) : U64 := u c.data.sequence
def stop (c : Capture) : U64 := u (c.data.sequence + c.data.size)

def empty : alloc.vec.Vec sack.Segment := alloc.vec.Vec.from [] (by decide)

/-- Each result refers to the observed state or packet after the event. -/
structure Realized (c : Capture) : Prop where
  receiver : ∃ r f b n,
    sack.SackReceiver.receive (receiverStart c) (u c.receiverBefore.edge) (start c) (stop c) = ok (r, f) ∧
    Holds r f.val c.before.total c.receiverAfter.receiver ∧
    sack.SackReceiver.blocks r = ok b ∧ blocksOf b = c.reply.packet.blocks ∧ b.count.val = c.reply.count ∧
    sack.option_bytes (u c.reply.count) = ok n ∧ c.receiverAfter.base + n.val = c.reply.size
  wire : c.receiverAfter.receiver.reply c.receiverAfter.base c.data.sent c.data.ce = c.reply.packet ∧
    c.reply.acknowledged = c.data.size ∧ ackOf c.reply.ack = { c.reply.packet with size := 0 }
  ackState : c.before.valid ∧ c.after.valid
  ack : ∃ a g b out,
    sack.on_ack c.before.gen c.before.board c.reply.ack (u c.feedback) empty = ok (a, g, b, out) ∧
    Did (c.after.sender, [c.repair.segment]) (timerAfter a (c.feedback + g.rto_ns.val)
      (some c.before.deadline)) empty g b out
  clock : c.live.deadline = c.expiry ∧ c.expired.deadline = c.expiry + c.expired.rto ∧
    c.after.active = c.repair.id ∧ c.expired.active = c.retry.id
  timerState : c.live.valid ∧ c.expired.valid
  timeout : ∃ x g b, sack.on_timeout c.live.gen c.live.board = ok (x, g, b) ∧
    (c.expired.sender, [c.retry.segment]) =
      (senderOf g b (if g.next_sequence.val ≤ g.highest_ack.val then none else some (c.expiry + g.rto_ns.val)),
        [segmentOf x])

private theorem receiver_ok : Holds (receiverStart captured) (u captured.receiverBefore.edge).val
    captured.before.total captured.receiverBefore.receiver := by
  refine ⟨⟨Or.inl (by decide), by decide⟩, ⟨Or.inl (by decide), by decide⟩, rfl,
    List.Perm.refl _, ?_, rfl, room (by decide)⟩
  change Within 0 100000 [(11000, 13000)]
  constructor <;> simp [Separate]

/-- Count retransmitted octets by holes. This uses the established sum
identity instead of evaluating a finite sum over every outstanding byte. -/
private theorem valid_of (r : SenderRow) (small : r.gen.total_bytes.val + 5 ≤ 200003)
    (sound : r.sender.Sound)
    (again : r.board.again.val = if r.sender.mode = .ordinary then 0 else
      ((holes r.sender.nxt r.sender.una r.sender.sacked).map fun h => min h.2 r.sender.highRxt - h.1).sum) :
    r.valid := by
  rw [bare_holes sound.asc] at again
  exact ⟨⟨Or.inl (by change 0 < 4; decide), min_le_right _ _⟩, sound, sound.smss, rfl, room small, again⟩

private theorem before_ok : captured.before.valid := by
  refine valid_of _ (by decide) ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩ rfl
  change Within 10000 24000 [(11000, 13000)]
  constructor <;> simp [Separate]

private theorem after_ok : captured.after.valid := by
  refine valid_of _ (by decide) ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩ rfl
  change Within 10000 24000 [(11000, 14000)]
  constructor <;> simp [Separate]

private theorem live_ok : captured.live.valid := by
  refine valid_of _ (by decide) ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩ rfl
  change Within 11000 24000 [(12000, 15000), (22000, 24000)]
  constructor <;> simp [Separate]

private theorem expired_ok : captured.expired.valid := by
  exact valid_of _ (by decide) ⟨by decide, by decide, Within.nil _ _, by decide, by decide,
    by decide, by decide, by decide⟩ rfl

private theorem applies : Realized captured := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ⟨before_ok, after_ok⟩, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨live_ok, expired_ok⟩, ?_⟩
  · obtain ⟨r, f, arrival, holds⟩ := receive_spec (f := u captured.receiverBefore.edge) receiver_ok
      (start captured) (stop captured) (by decide)
    have post : Holds r f.val captured.before.total captured.receiverAfter.receiver := holds
    obtain ⟨b, ack, blocks, count⟩ := blocks_spec post
    obtain ⟨n, bytes, val⟩ := option_bytes_spec (u captured.reply.count) (by decide)
    exact ⟨r, f, b, n, arrival, post, ack, blocks, count, bytes, by rw [val]; rfl⟩
  · have step : captured.before.sender.onAck (ackOf captured.reply.ack) (u captured.feedback).val =
        (captured.after.sender, [captured.repair.segment]) := by decide
    obtain ⟨a, g, b, out, run, result⟩ :=
      on_ack_refines before_ok captured.reply.ack (u captured.feedback) empty (room (by decide))
    change Did (captured.before.sender.onAck _ _) _ _ _ _ _ at result
    rw [step] at result
    exact ⟨a, g, b, out, run, result⟩
  · have step : captured.live.sender.onTimeout captured.expiry =
        (captured.expired.sender, [captured.retry.segment]) := by decide
    obtain ⟨x, g, b, run, result, _⟩ := on_timeout_refines live_ok captured.expiry rfl
    exact ⟨x, g, b, run, step.symm.trans result⟩

theorem witnessed {c : Capture} (h : c = captured) : Realized c := h.symm ▸ applies

end SackProof.Witness
