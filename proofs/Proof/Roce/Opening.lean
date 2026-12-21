import Proof.Roce.Line

/-! Initial state of a byte-terminated pair. The caller supplies a fresh
token and sets the two generator emission counters to zero. The compiler
always reserves a descriptor, even for a gated transfer. -/

namespace RoceProof.Setup

open Aeneas Aeneas.Std Result Protocols RustEndpoints.scenario.compile
open RustEndpoints.days_executor RustEndpoints.days_executor.image
open LeanGuard.Days.Roce
open PfcControl.Grid (status widen_product)

def config (key : RoceTrafficKey) (p : RocePacerKey) (mtu total : U64) : SenderConfig where
  mtuBytes := mtu.val
  totalBytes := total.val
  pacingIntervalNs := p.interval_ns.val
  rtoNs := key.retransmit_timeout_ns.val
  windowBytes := key.window_bytes.val
  variableWindow := key.variable_window
  maximumRateBps := p.controller.config.maximum_rate_bps.val
  initialRateBps := p.controller.config.initial_rate_bps.val
  congestionControl := match p.congestion_control with
    | .None => .none
    | .Dcqcn => .dcqcn

def view (o : RoceOpening) : SenderState where
  nextPsn := o.sender.next_psn.val
  sndUna := o.sender.snd_una.val
  bytesEmitted := 0
  packetsEmitted := 0
  creditQuanta := o.sender.pacer.credit_quanta.val
  rtoDeadlineNs := if o.sender.rto_deadline_ns.val = 0 then none else some o.sender.rto_deadline_ns.val
  pacer := if o.sender.pacer_armed then .armed else .parked
  nextTickNs := if o.sender.pacer_armed then some o.emission.departure_time_ns.val else none
  status := status o.emission.status
  gridAnchorNs := o.sender.pacer.first_pacing_time_ns.val

private theorem open_window (c : SenderConfig) (s : SenderState) (zero : s.nextPsn = 0) :
    windowBound c c.initialRateBps s = false := by
  by_cases off : c.windowBytes = 0
  · simp [windowBound, window, off]
  cases variableWin : c.variableWindow <;> simp [windowBound, window, off, zero, variableWin]

private theorem prediction (c : SenderConfig) (start : Nat) (total : 0 < c.totalBytes)
    (fits : c.initialRateBps * c.pacingIntervalNs ≤ maxU128) :
    (initialSender c start c.initialRateBps).status =
      if packetCost (min c.mtuBytes c.totalBytes) ≤ c.initialRateBps * c.pacingIntervalNs
      then .scheduled else .blocked := by
  simp only [initialSender, armedStatus]
  rw [open_window c _ rfl]
  simp [Nat.not_le.mpr total, tickCredit, fits, packetSize]

/-- The first unblocked tick has no saved credit. Its predicted packet
cost uses the actual length of a short initial packet. -/
theorem paced_refines (key : RoceTrafficKey) (p : RocePacerKey) (mtu total start : U64)
    (bytes : 0 < total.val)
    (initial : p.controller.current_rate_bps = p.controller.config.initial_rate_bps) :
    ∃ k, paced_status p.controller.current_rate_bps p.interval_ns mtu total = ok k ∧
      status k = (initialSender (config key p mtu total) start.val
        p.controller.config.initial_rate_bps.val).status := by
  let n := core.cmp.impls.OrdU64.min mtu total
  obtain ⟨q, ht, vt⟩ := widen_product p.controller.config.initial_rate_bps p.interval_ns
  obtain ⟨bits, cost, hb, hc, value⟩ := byte_cost n
  simp only [n, core.cmp.impls.OrdU64.min_val] at value
  have bound : p.controller.config.initial_rate_bps.val * p.interval_ns.val ≤ maxU128 := by
    rw [← vt]
    exact U128.le_max _
  have expected := prediction (config key p mtu total) start.val bytes bound
  simp only [config] at expected ⊢
  rw [expected]
  unfold n at hb
  simp only [paced_status, initial, lift, bind_ok, ht, hb, hc, ge_iff_le, UScalar.le_equiv, value, vt]
  split <;> refine ⟨_, rfl, ?_⟩
  · rename_i h
    exact (ite_eq_left h).symm
  · rename_i h
    exact (ite_eq_right h).symm

def opened (key : RoceTrafficKey) (p : RocePacerKey) (flow : event.FlowId) (token : event.PayloadId)
    (mtu total start : U64) (gated : Bool) (o : RoceOpening) : Prop :=
  view o = RoceSpec.opening (config key p mtu total) start.val gated ∧
  o.sender.controller = p.controller ∧ o.sender.congestion_control = p.congestion_control ∧
  o.sender.pacer.mtu_bytes = mtu ∧ o.sender.pacer.total_bytes = total ∧
  o.sender.pacer.pacing_interval_ns = p.interval_ns ∧ o.sender.rto_ns = key.retransmit_timeout_ns ∧
  o.sender.window_bytes = key.window_bytes ∧ o.sender.variable_window = key.variable_window ∧
  o.sender.window_parked = false ∧ o.sender.pacing_timer_payload = token ∧
  o.emission.payload = token ∧ o.emission.departure_time_ns = (if gated then 0#u64 else start) ∧
  o.token.id = token ∧ o.token.flow = flow ∧ o.token.kind = .RocePacingTimer ∧
  o.token.size_bytes.val = 0 ∧ o.token.ecn_marked = false ∧
  o.first = (if gated then none else some .PacingTimer)

theorem opening_refines (key : RoceTrafficKey) (p : RocePacerKey) (flow : event.FlowId)
    (token : event.PayloadId) (mtu total start : U64) (gated : Bool)
    (bytes : 0 < total.val)
    (initial : p.controller.current_rate_bps = p.controller.config.initial_rate_bps) :
    ∃ o, initial_roce key p flow token mtu total start gated = ok o ∧
      opened key p flow token mtu total start gated o := by
  obtain ⟨k, hk, vk⟩ := paced_refines key p mtu total start bytes initial
  cases gated <;>
    simp only [initial_roce, Bool.false_eq_true, ite_false, ite_true, bind_ok, hk] <;>
    refine ⟨_, rfl, ?_⟩
  · simp [opened, view, RoceSpec.opening, vk, config, initialSender]
  · simp [opened, view, RoceSpec.opening, status, initialSender]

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
