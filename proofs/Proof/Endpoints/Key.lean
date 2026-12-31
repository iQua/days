import Proof.Endpoints.Types
import Proof.Endpoints.OrderSpec

namespace KeyProof

open RustEndpoints.scenario.compile RustEndpoints.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog

def dcqcn (d : DcqcnTrafficKey) : DcqcnInputs :=
  ⟨d.initial_rate_bps.val, d.minimum_rate_bps.val, d.maximum_rate_bps.val,
    d.additive_rate_bps.val, d.hyper_rate_bps.val, d.g_q63.val, d.alpha_interval_ns.val,
    d.decrease_interval_ns.val, d.increase_interval_ns.val, d.fast_recovery_steps.val,
    d.clamp_target_rate.toNat, d.pacing_interval_ns.val, d.feedback_priority.val⟩

def swift (s : SwiftTrafficKey) : SwiftInputs :=
  ⟨s.base_target_ns.val, s.hop_ns.val, s.flow_scale_ns.val, s.min_cwnd_q16.val,
    s.max_cwnd_packets.val, s.initial_cwnd_q16.val, s.rx_packets.val, s.rx_bytes.val,
    s.rx_service_bps.val, s.ai_q16.val, s.beta_q16.val, s.max_cut_q16.val, s.ema_q16.val,
    s.rx_target.val, s.feedback_priority.val⟩

def hpcc (h : HpccTrafficKey) : HpccInputs :=
  ⟨h.base_rtt_ns.val, h.target_ppm.val, h.ai_bytes.val, h.max_stage.val,
    h.min_rate_bps.val, h.max_rate_bps.val, h.int_bytes_per_hop.val, h.feedback_priority.val⟩

/-- The three times, then the feedback class: declaration order and seed order. -/
def nsccWords (n : nscc.NsccTrafficKey) : List Nat :=
  [n.base_rtt_ns.val, n.target_ns.val, n.qa_threshold_ns.val, n.feedback_priority.val]

def recovery : RoceRecoveryKey → RoceRecoveryInputs
  | .GoBackN => .goBackN
  | .Selective reorder retry => .selective reorder.val retry.val

/-- The manifest has no row for an NSCC or a Falcon pair. `trafficKind` drops such a pair with
`fixedRoute` before it reads this function, so these cases have no meaning. -/
def roce (r : RoceTrafficKey) : TrafficKindInputs :=
  match r.control with
  | .Dcqcn d => .roceDcqcn (dcqcn d) r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat (recovery r.recovery)
  | .LineRate p => .roceLineRate p.val r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat (recovery r.recovery)
  | .Swift s => .roceSwift (swift s) r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat (recovery r.recovery)
  | .Hpcc h => .roceHpcc (hpcc h) r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat (recovery r.recovery)
  | .Nscc _ | .Falcon _ => .constant

/-- Declaration order compares presence, then the fields inside the box.
The discriminator keeps the following queue-pair fields out of this comparison. -/
def plbWords : Option PlbKey → List Nat
  | none => [0]
  | some p => [1, p.target_multiplier_q16.val, p.congestion_threshold_q16.val, p.attempt_threshold.val]

def swiftWords (s : SwiftTrafficKey) : List Nat := (swift s).seedWords ++ plbWords s.plb

/-- `FalconRecovery` in declaration order. The seed numbers the two the other way round. -/
def lossWord : RustEndpoints.days_executor.falcon.FalconRecovery → Nat
  | .Distance => 0
  | .RackTlp => 1

/-- Falcon's settings in declaration order. -/
def falconConfigWords (c : RustEndpoints.days_executor.falcon.FalconConfig) : List Nat :=
  [c.first_fcwnd_q16.val, c.first_ncwnd_q16.val, lossWord c.recovery, c.ooo_threshold.val,
    c.rack_factor_q16.val, c.tlp_factor_q16.val, c.min_tlp_ns.val, c.tx_window.val, c.rx_window.val,
    c.ar_threshold_q16.val, c.ar_rate.val, c.ack_timeout_ns.val, c.max_timeouts.val, c.max_early.val,
    c.rx_packets.val, c.rx_bytes.val, c.rx_service_bps.val]

/-- The settings of the controller that Falcon shares with Swift, the first timeout, then its own. -/
def falconWords (f : falcon.FalconTrafficKey) : List Nat :=
  swiftWords f.swift ++ f.min_rto_ns.val :: falconConfigWords f.config

def recoveryWords (r : RoceRecoveryKey) : List Nat := (recovery r).ordWords

def controlWords : RoceControlKey → List Nat
  | .Dcqcn d => 5 :: (dcqcn d).seedWords
  | .LineRate p => [6, p.val]
  | .Swift s => 7 :: swiftWords s
  | .Hpcc h => 8 :: (hpcc h).ordWords
  | .Nscc n => 9 :: nsccWords n
  | .Falcon f => 10 :: falconWords f

def qpWords (r : RoceTrafficKey) : List Nat :=
  [r.retransmit_timeout_ns.val, r.ack_every_packets.val, r.nack_interval_ns.val,
    r.duplicate_ack.toNat, r.ack_size_bytes.val, r.window_bytes.val, r.variable_window.toNat] ++
    recoveryWords r.recovery

def roceWords (r : RoceTrafficKey) : List Nat := controlWords r.control ++ qpWords r

def fixedRoute (r : RoceTrafficKey) : Bool :=
  match r.control with
  | .Swift s => s.plb.isNone
  | .Nscc _ | .Falcon _ => false
  | _ => true

def Canonical (rs : List RoceTrafficKey) : Prop :=
  rs.Pairwise (fun a b => roceWords a < roceWords b)

def pairing : PairingPolicy → Pairing
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

def termination : Termination → TerminationInputs
  | .Bytes b => .bytes b.val
  | .DurationNs d => .durationNs d.val

/-- Resolve the table index for a fixed-route manifest. The manifest has
no SACK key (so no BBR sender), no per-packet PLB label and no NSCC or Falcon pair. The compiler orders all four. -/
def trafficKind (rs : List RoceTrafficKey) : TrafficKind → Option TrafficKindInputs
  | .Constant => some .constant
  | .Tcp _ true => none
  | .Tcp .Reno false => some .tcpReno
  | .Tcp .Cubic false => some .tcpCubic
  | .Tcp .Dctcp false => some .tcpDctcp
  | .Tcp .Bbr false => none
  | .Roce i => (rs[i.val]?.filter fixedRoute).map roce

def traffic (rs : List RoceTrafficKey) (t : TrafficKey) : Option TrafficInputs :=
  (trafficKind rs t.kind).map fun k =>
    ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val, termination t.termination, k⟩

def setKey (rs : List RoceTrafficKey) (s : FlowSetKey) : Option FlowSpec.SetKey :=
  (traffic rs s.traffic).map fun t => ⟨s.flow_count.val, s.priority.val, t, pairing s.pairing⟩

def explicitKey (rs : List RoceTrafficKey) (e : ExplicitFlowKey) : Option FlowSpec.ExplicitKey :=
  (traffic rs e.traffic).map fun t => ⟨e.source.val, e.target.val, e.priority.val, t⟩

end KeyProof
