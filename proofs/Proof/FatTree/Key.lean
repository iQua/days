import Proof.Endpoints.Funs
import Proof.FatTree.Spec

/-! The specification key of a lowered flow key, with its RoCE and collective ordinals resolved
in their tables. An ordinal outside its table names no key. -/

namespace FatTreeProof

open Aeneas.Std RustEndpoints.scenario.compile RustEndpoints.topos.build FatTreeSpec

def dcqcnOf (d : DcqcnTrafficKey) : Dcqcn :=
  ⟨d.initial_rate_bps.val, d.minimum_rate_bps.val, d.maximum_rate_bps.val,
    d.additive_rate_bps.val, d.hyper_rate_bps.val, d.g_q63.val, d.alpha_interval_ns.val,
    d.decrease_interval_ns.val, d.increase_interval_ns.val, d.fast_recovery_steps.val,
    d.clamp_target_rate, d.cnp_interval_ns.val, d.pacing_interval_ns.val, d.cnp_priority.val⟩

def swiftOf (s : SwiftTrafficKey) : Swift :=
  ⟨s.base_target_ns.val, s.hop_ns.val, s.flow_scale_ns.val, s.min_cwnd_q16.val,
    s.max_cwnd_packets.val, s.initial_cwnd_q16.val, s.rx_packets.val, s.rx_bytes.val,
    s.rx_service_bps.val, s.ai_q16.val, s.beta_q16.val, s.max_cut_q16.val, s.ema_q16.val,
    s.rx_target.val, s.feedback_priority.val⟩

def hpccOf (h : HpccTrafficKey) : Hpcc :=
  ⟨h.base_rtt_ns.val, h.target_ppm.val, h.ai_bytes.val, h.max_stage.val,
    h.min_rate_bps.val, h.max_rate_bps.val, h.int_bytes_per_hop.val, h.feedback_priority.val⟩

def controlOf : RoceControlKey → Control
  | .Dcqcn d => .dcqcn (dcqcnOf d)
  | .LineRate p => .lineRate p.val
  | .Swift s => .swift (swiftOf s)
  | .Hpcc h => .hpcc (hpccOf h)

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
  | .Tcp .Reno => some .reno
  | .Tcp .Cubic => some .cubic
  | .Tcp .Dctcp => some .dctcp
  | .Dcqcn d => some (.dcqcn (dcqcnOf d))
  | .Roce i => rs[i.val]?.map (.roce ∘ roceOf)

def trafficOf (rs : List RoceTrafficKey) (t : TrafficKey) : Option Traffic :=
  (kindOf rs t.kind).map fun k =>
    ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val, terminationOf t.termination,
      k⟩

def pairingOf : PairingPolicy → Pairing
  | .Random => .random
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext

/-- The phase codes of `executor/src/image.rs`'s `CollectivePhase`. -/
def phaseOf : RustEndpoints.days_executor.image.CollectivePhase → Nat
  | .ReduceScatter => 0
  | .AllGather => 1
  | .AllToAll => 2
  | .SendRecv => 3
  | .Reduce => 4
  | .Broadcast => 5

/-- The key of a flow that crosses the fabric (every key but a compute stage), with the
collective table `cs` and the RoCE table `rs`. -/
def keyOf (cs : List CollectiveKey) (rs : List RoceTrafficKey) : FlowKey → Option Key
  | .Explicit e dup => (trafficOf rs e.traffic).map fun t =>
      .explicit e.source.val e.target.val e.priority.val t dup.val
  | .SetMember s dup m src dst => (trafficOf rs s.traffic).map fun t =>
      .member s.flow_count.val s.priority.val (pairingOf s.pairing) t dup.val m.val src.val dst.val
  | .CollectiveStage c dup stage => cs[c.val]?.bind fun k => (trafficOf rs k.traffic).map fun t =>
      .stage k.flow_count.val t dup.val (phaseOf stage.phase) stage.channel.val stage.rank.val
        stage.step.val
  | .ComputeStage _ _ => none

end FatTreeProof
