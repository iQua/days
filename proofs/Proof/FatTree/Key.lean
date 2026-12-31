import Proof.Collective.Position
import Proof.FatTree.Spec

/-! The specification key of a lowered flow key, with its RoCE and collective ordinals resolved
in their tables. An ordinal outside its table names no key. -/

namespace FatTreeProof

open Aeneas.Std RustEndpoints.scenario.compile RustEndpoints.topos.build FatTreeSpec

def dcqcnOf (d : DcqcnTrafficKey) : Dcqcn :=
  ⟨d.initial_rate_bps.val, d.minimum_rate_bps.val, d.maximum_rate_bps.val,
    d.additive_rate_bps.val, d.hyper_rate_bps.val, d.g_q63.val, d.alpha_interval_ns.val,
    d.decrease_interval_ns.val, d.increase_interval_ns.val, d.fast_recovery_steps.val,
    d.clamp_target_rate, d.pacing_interval_ns.val, d.feedback_priority.val⟩

def swiftOf (s : SwiftTrafficKey) : Swift :=
  ⟨s.base_target_ns.val, s.hop_ns.val, s.flow_scale_ns.val, s.min_cwnd_q16.val,
    s.max_cwnd_packets.val, s.initial_cwnd_q16.val, s.rx_packets.val, s.rx_bytes.val,
    s.rx_service_bps.val, s.ai_q16.val, s.beta_q16.val, s.max_cut_q16.val, s.ema_q16.val,
    s.rx_target.val, s.feedback_priority.val, s.plb.map fun p =>
      (p.target_multiplier_q16.val, p.congestion_threshold_q16.val, p.attempt_threshold.val)⟩

def hpccOf (h : HpccTrafficKey) : Hpcc :=
  ⟨h.base_rtt_ns.val, h.target_ppm.val, h.ai_bytes.val, h.max_stage.val,
    h.min_rate_bps.val, h.max_rate_bps.val, h.int_bytes_per_hop.val, h.feedback_priority.val⟩

def nsccOf (n : nscc.NsccTrafficKey) : Nscc :=
  ⟨n.base_rtt_ns.val, n.target_ns.val, n.qa_threshold_ns.val, n.feedback_priority.val⟩

def falconOf (f : falcon.FalconTrafficKey) : Falcon :=
  ⟨swiftOf f.swift, f.config.first_fcwnd_q16.val, f.config.first_ncwnd_q16.val,
    match f.config.recovery with
      | .Distance => true
      | .RackTlp => false,
    f.config.ooo_threshold.val, f.config.rack_factor_q16.val, f.config.tlp_factor_q16.val,
    f.config.min_tlp_ns.val, f.config.tx_window.val, f.config.rx_window.val, f.config.ar_threshold_q16.val,
    f.config.ar_rate.val, f.config.ack_timeout_ns.val, f.config.max_timeouts.val, f.config.max_early.val,
    f.config.rx_packets.val, f.config.rx_bytes.val⟩

def controlOf : RoceControlKey → Control
  | .Dcqcn d => .dcqcn (dcqcnOf d)
  | .LineRate p => .lineRate p.val
  | .Swift s => .swift (swiftOf s)
  | .Hpcc h => .hpcc (hpccOf h)
  | .Nscc n => .nscc (nsccOf n)
  | .Falcon f => .falcon (falconOf f)

def recoveryOf : RoceRecoveryKey → Recovery
  | .GoBackN => .goBackN
  | .Selective reorder retry => .selective reorder.val retry.val

def roceOf (r : RoceTrafficKey) : Roce :=
  ⟨controlOf r.control, r.retransmit_timeout_ns.val, r.ack_every_packets.val,
    r.nack_interval_ns.val, r.duplicate_ack, r.ack_size_bytes.val, r.window_bytes.val,
    r.variable_window, recoveryOf r.recovery⟩

def terminationOf : RustEndpoints.scenario.compile.Termination → FatTreeSpec.Termination
  | .Bytes b => .bytes b.val
  | .DurationNs d => .duration d.val

def kindOf (rs : List RoceTrafficKey) : TrafficKind → Option Kind
  | .Constant => some .constant
  | .Tcp .Reno sack => some (.reno sack)
  | .Tcp .Cubic sack => some (.cubic sack)
  | .Tcp .Dctcp sack => some (.dctcp sack)
  | .Tcp .Bbr sack => some (.bbr sack)
  | .Roce i => rs[i.val]?.map (.roce ∘ roceOf)

def trafficOf (rs : List RoceTrafficKey) (t : TrafficKey) : Option Traffic :=
  (kindOf rs t.kind).map fun k =>
    ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val, terminationOf t.termination,
      k⟩

def pairingOf : PairingPolicy → Pairing
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

/-- The key of a flow that crosses the fabric (every key but a compute stage), with the
collective table `cs` and the RoCE table `rs`. -/
def keyOf (cs : List CollectiveKey) (rs : List RoceTrafficKey) : FlowKey → Option Key
  | .Explicit e dup => (trafficOf rs e.traffic).map fun t =>
      .explicit e.source.val e.target.val e.priority.val t dup.val
  | .SetMember s dup m src dst => (trafficOf rs s.traffic).map fun t =>
      .member s.flow_count.val s.priority.val (pairingOf s.pairing) t dup.val m.val src.val dst.val
  | .CollectiveStage c dup stage => cs[c.val]?.bind fun k => (trafficOf rs k.traffic).map fun t =>
      let (phase, channel, rank, step) := CollectiveProof.positionWords stage
      .stage k.flow_count.val t dup.val phase.val channel.val rank.val step.val
  | .ComputeStage _ _ => none

end FatTreeProof
