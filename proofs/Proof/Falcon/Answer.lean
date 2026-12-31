import Proof.Falcon.Arrive
import Proof.Falcon.Ends
import Proof.Falcon.Start
import Proof.Roce.Frame

/-!
# The receiver of Falcon at its host

A data packet arrives (`falcon_receive`), or the timer of a coalesced ACK comes (`falcon_held_ack`). The receiver takes its step, and the
host makes a packet of its reply (`answer`). The bitmap of an extended ACK does not fit into the packet. It travels beside it, in the
table that also has the options of TCP. After each of these two events the host sets the timer of the receiver, if an ACK waits and no
timer is on its way (`falcon_ack_timer`).
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec
open CardProof (ran)
open RoceProof (freshPayload)

variable {T stop : Nat} {r r' : falcon.FalconReceiver} {c : Config} {R : FalconSpec.Receiver}

/-! ## The packet of a reply -/

/-- The kind of the packet for a reply. -/
def packetKind (a : falcon.FalconReply) : PacketKind :=
  match a.kind with
  | .Ack => .FalconAck a.header
  | .ExtendedAck => .FalconExtendedAck a.header
  | .Nack => .FalconNack a.header

/-- **The packet carries the reply `e` of the specification.** A bitmap is in `row`, beside the packet. -/
structure AnswerIs (a : scalar.host.falcon.Answer) (id : PayloadId) (flow : FlowId) (ready : Bool) (e : Reply) : Prop where
  carries : ∃ b : falcon.FalconReply, ReplyBuilt b e ∧ a.packet.kind = packetKind b ∧
    match b.kind with
    | .ExtendedAck => ∃ row, a.row = some row ∧ image.SackReply.bitmap row = ok b.bitmap
    | _ => a.row = none
  id : a.packet.id = id
  flow : a.packet.flow = flow
  bytes : a.packet.size_bytes.val = e.wireBytes 62
  unmarked : a.packet.ecn_marked = false
  label : a.label.val = e.label
  ready : a.ready = ready

theorem bitmap_back (b : Array U64 2#usize) {row : SackReply} (run : image.SackReply.of_bitmap b = ok row) :
    image.SackReply.bitmap row = ok b := by
  obtain ⟨⟨x, hx, xv⟩, ⟨y, hy, yv⟩⟩ := And.intro (success (index_bitmap b).1) (success (index_bitmap b).2)
  unfold image.SackReply.of_bitmap at run
  rw [hx, bind_ok, hy, bind_ok] at run
  cases CardProof.same run
  unfold image.SackReply.bitmap
  have two : b.val = [b.val[0]!, b.val[1]!] := by
    have := b.property
    match h : b.val, this with
    | [p, q], _ => simp
  have : Array.make 2#usize [x, y] = b := by
    apply Aeneas.Std.Array.ext
    rw [two, xv, yv]; rfl
  simp [Array.index_usize, Array.make, this] at this ⊢
  exact this

theorem packet_spec {id : PayloadId} {flow : FlowId} {b : falcon.FalconReply} {e : Reply} {label : U32} {ready : Bool}
    {a : scalar.host.falcon.Answer} (built : ReplyBuilt b e) (said : label.val = e.label)
    (run : scalar.host.falcon.answer id flow b label ready = ok a) : AnswerIs a id flow ready e := by
  unfold scalar.host.falcon.answer at run
  obtain ⟨⟨sized, kind, row⟩, made, run⟩ := ran run
  obtain ⟨size, counted, run⟩ := ran run
  cases CardProof.same run
  have kinds := built.kind
  unfold falcon.reply_bytes at counted
  cases say : b.kind with
  | Ack =>
    rw [say] at made kinds
    cases CardProof.same made
    simp only [bind_ok] at counted
    have size_ := CardProof.more counted
    refine ⟨⟨b, built, by rw [packetKind, say], by rw [say]⟩, rfl, rfl, ?_, rfl, said, rfl⟩
    show size.val = _
    rw [size_]
    cases kind : e.kind <;> rw [kind] at kinds <;> simp_all [Reply.wireBytes, Reply.falconBytes, falcon.FALCON_ACK_BYTES,
      falcon.FALCON_LOWER_LAYER_BYTES]
  | ExtendedAck =>
    rw [say] at made kinds
    obtain ⟨row, stored, made⟩ := ran made
    cases CardProof.same made
    simp only [bind_ok] at counted
    have size_ := CardProof.more counted
    refine ⟨⟨b, built, by rw [packetKind, say], by rw [say]; exact ⟨row, rfl, bitmap_back _ stored⟩⟩, rfl, rfl, ?_, rfl, said, rfl⟩
    show size.val = _
    rw [size_]
    cases kind : e.kind <;> rw [kind] at kinds <;> simp_all [Reply.wireBytes, Reply.falconBytes, falcon.FALCON_EXTENDED_ACK_BYTES,
      falcon.FALCON_LOWER_LAYER_BYTES]
  | Nack =>
    rw [say] at made kinds
    cases CardProof.same made
    simp only [bind_ok] at counted
    have size_ := CardProof.more counted
    refine ⟨⟨b, built, by rw [packetKind, say], by rw [say]⟩, rfl, rfl, ?_, rfl, said, rfl⟩
    show size.val = _
    rw [size_]
    cases kind : e.kind <;> rw [kind] at kinds <;> simp_all [Reply.wireBytes, Reply.falconBytes, falcon.FALCON_NACK_BYTES,
      falcon.FALCON_LOWER_LAYER_BYTES]

/-! ## The labels -/

theorem ack_label (R : FalconSpec.Receiver) (e : Bool) : (R.ack c e).2.label = R.label := rfl

theorem data_label {now : Nat} {p : DataPacket} {d : DataResult} (step : onData c R now p = .ok d) : ∀ e ∈ d.reply, e.label = p.label := by
  unfold onData at step
  split at step
  · cases step
  try dsimp only at step
  split at step <;> cases step <;> intro e mem <;> (try unfold FalconSpec.Receiver.answer at mem) <;> dsimp only at mem
  all_goals first
    | (split at mem <;> simp at mem <;> subst mem <;> rfl)
    | (simp at mem; subst mem; rfl)

/-! ## The receiver between two of its steps -/

/-- **What holds of a receiver between two events of its host.** `T` is the time of the last event that has changed it. If an ACK waits
and has to leave before the end of the run, a timer is on its way. -/
structure Waits (T stop : Nat) (r : falcon.FalconReceiver) (c : Config) (R : FalconSpec.Receiver) : Prop where
  receives : RecvIs T r c R
  timer : ∀ d ∈ R.ackDueNs, d ≤ stop → r.ack_timer_armed = true

/-- What `falcon_ack_timer` does with the receiver of a flow, if it has one. -/
def armedBy (r : falcon.FalconReceiver) (stop : Nat) : Bool := !r.ack_timer_armed && r.ack_due_ns.any fun d => decide (d.val ≤ stop)

theorem armed_waits (is : RecvIs T r c R) (early : stop ≤ SwiftSpec.maxSwiftTimeNs) :
    Waits T stop (if armedBy r stop then { r with ack_timer_armed := true } else r) c R := by
  have due := is.ackDue
  constructor
  · split
    · exact { is with }
    · exact is
  · intro d mem before
    have far : SwiftSpec.maxSwiftTimeNs < never := by decide
    rw [Option.mem_def] at mem
    rw [mem] at due
    obtain ⟨x, some_, value⟩ := Option.map_eq_some_iff.mp (due.trans rfl)
    have value : x.val = d := by rw [value]; exact Nat.min_eq_left (by omega)
    unfold armedBy
    cases on : r.ack_timer_armed <;> simp [on, some_, value, before]

end FalconProof
