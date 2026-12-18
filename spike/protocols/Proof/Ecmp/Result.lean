import Proof.Ecmp.Hash

namespace EcmpProof

open Aeneas Aeneas.Std Result RustEcmp RustEcmp.scenario.compile
open LeanGuard.Days MechanismEventLog.EcmpLog

def publicTraffic (t : FatTreeEcmpTrafficKey) : TrafficInputs :=
  { initialDelayNs := t.initial_delay_ns.val
    intervalNs := t.interval_ns.val
    packetSizeBytes := t.packet_size_bytes.val
    termination := match t.termination with
      | .Bytes n => .bytes n.val
      | .DurationNs n => .durationNs n.val
    kind := match t.transport with
      | .Constant => .constant
      | .TcpReno => .tcpReno
      | .TcpCubic => .tcpCubic }

theorem convert_refines (t : FatTreeEcmpTrafficKey) (rs : Slice RoceTrafficKey) :
    ∃ c k, core.convert.IntoFrom.into TrafficKey.Insts.CoreConvertFromFatTreeEcmpTrafficKey t =
      ok c ∧ kind rs c.kind = some k ∧ traffic c k = publicTraffic t := by
  rcases t with ⟨d, i, p, stop, mode⟩
  cases stop <;> cases mode <;>
    simp only [core.convert.IntoFrom.into,
      TrafficKey.Insts.CoreConvertFromFatTreeEcmpTrafficKey.from, bind_ok] <;>
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem explicit_hash_refines (seed src dst : U64) (p : U8) (t : FatTreeEcmpTrafficKey)
    (dup : U64) (m : FlowDecl) :
    ∃ z, fat_tree_ecmp_explicit_flow_hash seed src dst p t dup = ok z ∧
      fatTreeFlowHash seed.val (decl m src dst (.explicit p.val dup.val))
        (publicTraffic t) = .ok z.val := by
  obtain ⟨c, k, run, hk, hv⟩ := convert_refines t (Aeneas.Std.Array.empty RoceTrafficKey).to_slice
  simp only [fat_tree_ecmp_explicit_flow_hash, lift, bind_ok, run, ← hv]
  exact explicit_refines seed dup ⟨src, dst, p, c⟩ _ _ _ m k hk

theorem member_hash_refines (seed count : U64) (p : U8) (t : FatTreeEcmpTrafficKey)
    (pair : topos.build.PairingPolicy) (dup member src dst : U64) (m : FlowDecl) :
    ∃ z, fat_tree_ecmp_flow_set_member_hash seed count p t pair dup member src dst = ok z ∧
      fatTreeFlowHash seed.val (decl m src dst (.setMember count.val p.val (pairing pair)
        dup.val member.val)) (publicTraffic t) = .ok z.val := by
  obtain ⟨c, k, run, hk, hv⟩ := convert_refines t (Aeneas.Std.Array.empty RoceTrafficKey).to_slice
  simp only [fat_tree_ecmp_flow_set_member_hash, lift, bind_ok, run, ← hv]
  exact member_refines seed dup member src dst ⟨count, p, c, pair⟩ _ _ _ m k hk

end EcmpProof
