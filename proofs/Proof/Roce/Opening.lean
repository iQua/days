import Proof.Roce.Line

/-! Initial state of a byte-terminated pair. The caller supplies a fresh
token and sets the two generator emission counters to zero. The compiler
always reserves a descriptor, even for a gated transfer. -/

namespace RoceProof.Setup

open Aeneas Aeneas.Std Result Protocols RustEndpoints.scenario.compile
open RustEndpoints.days_executor RustEndpoints.days_executor.image
open LeanGuard.Days LeanGuard.Days.Roce

/-- The sender that the compiler has written. A sender that has no tick waits at the card only if it is scheduled, so a gated one
rests. -/
def view (o : RoceOpening) : SenderState where
  nextPsn := o.sender.next_psn.val
  sndUna := o.sender.snd_una.val
  bytesEmitted := 0
  packetsEmitted := 0
  rtoDeadlineNs := if o.sender.rto_deadline_ns.val = 0 then none else some o.sender.rto_deadline_ns.val
  lastFrameNs := o.sender.pacer.first_pacing_time_ns.val
  pacer := if o.sender.pacer_armed then .armed o.emission.departure_time_ns.val
    else match o.emission.status with
      | .Scheduled => .waiting
      | _ => .resting

/-- What the compiler writes for a pair that starts at `start`, or that waits for its stage (`gated`). -/
def opened (key : RoceTrafficKey) (p : RocePacerKey) (flow : event.FlowId) (token : event.PayloadId)
    (mtu total start : U64) (gated : Bool) (o : RoceOpening) : Prop :=
  view o = RoceSpec.opening start.val gated ∧
  o.sender.controller = p.controller ∧ o.sender.congestion_control = p.congestion_control ∧
  o.sender.pacer.mtu_bytes = mtu ∧ o.sender.pacer.total_bytes = total ∧
  o.sender.pacer.pacing_interval_ns = p.interval_ns ∧ o.sender.rto_ns = key.retransmit_timeout_ns ∧
  o.sender.window_bytes = key.window_bytes ∧ o.sender.variable_window = key.variable_window ∧
  o.sender.pacing_timer_payload = token ∧
  o.emission.payload = token ∧ o.emission.departure_time_ns = (if gated then 0#u64 else start) ∧
  o.token.id = token ∧ o.token.flow = flow ∧ o.token.kind = .RocePacingTimer ∧
  o.token.size_bytes.val = 0 ∧ o.token.ecn_marked = false ∧
  o.first = (if gated then none else some .PacingTimer)

theorem opening_refines (key : RoceTrafficKey) (p : RocePacerKey) (flow : event.FlowId)
    (token : event.PayloadId) (mtu total start : U64) (gated : Bool) :
    ∃ o, initial_roce key p flow token mtu total start gated = ok o ∧
      opened key p flow token mtu total start gated o := by
  cases gated <;>
    simp only [initial_roce, Bool.false_eq_true, ite_false, ite_true, bind_ok] <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp [opened, view, RoceSpec.opening, initialSender]

theorem receiver_opening_refines (flow : event.FlowId) (total : U64) (key : RoceTrafficKey) :
    ∃ p, initial_roce_receiver flow total key = ok p ∧ p.flow = flow ∧
      ReceiverConfig.mk p.total_bytes.val p.ack_every_packets.val p.nack_interval_ns.val
        p.duplicate_ack p.ack_size_bytes.val =
        ⟨total.val, key.ack_every_packets.val, key.nack_interval_ns.val,
          key.duplicate_ack, key.ack_size_bytes.val⟩ ∧
      ReceiverState.mk p.expected_psn.val p.packets_since_ack.val
        (p.last_nack.map fun m => ⟨m.expected_psn.val, m.time_ns.val⟩) = initialReceiver := by
  simp only [initial_roce_receiver]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

end RoceProof.Setup
