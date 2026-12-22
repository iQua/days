import Proof.Pfc.ForecastLedger

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast
open private PfcControl.InFlight.difference from Proof.Pfc.InFlightRefinement

/-- Read-only transport state. The ledger includes historical packets,
whereas the live set consists of payloads represented in the execution.
Markability is the ordinary ECN reachability query on remaining data. -/
structure Inventory where
  packets : FlowId → List PacketDescriptor
  live : PayloadId → Bool
  markable : FlowId → Bool
  roceAck : FlowDescriptor → U64

def Inventory.liveTcp (v : Inventory) (id : FlowId) : Bool :=
  (v.packets id).any fun d => match d.kind with
    | .TcpData _ => v.live d.id
    | _ => false

def Inventory.residentRoce (v : Inventory) (id : FlowId) : Bool :=
  (v.packets id).any fun d => match d.kind with
    | .RoceData _ | .SwiftData _ | .HpccData _ => true
    | _ => false

/-- `TransportFrames` supplies ordinary transport lookups by flow ID
and the packet cursor consumed by the extracted TCP ledger scan. -/
structure Supply {P T : Type} (next : Packets P) (ops : Transport T) (ctx : T)
    (v : Inventory) : Prop where
  tcp : ∀ g t cap, ops.tcp_limit ctx g t = ok cap →
    ∃ it, Enumerates next it (v.packets g.flow) ∧
      tcp_ledger_limit next g.next_emission.status t it = ok cap
  live : ∀ id, ops.live_tcp ctx id = ok (v.liveTcp id)
  ecn : ∀ id, ops.can_mark ctx id = ok (v.markable id)
  roce : ∀ id, ops.resident_roce ctx id = ok (v.residentRoce id)
  reply : ∀ f, ops.reply_size ctx f = ok (v.roceAck f)

def source (v : Inventory) (f : FlowDescriptor) (g : FlowGeneratorState)
    (suffix : Nat) : Source :=
  match g.kind with
  | .Constant c => .constant c.packet_size_bytes.val
  | .Rate r => .rate r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)
  | .Dcqcn d => .dcqcn d.rate.packet_size_bytes.val
      (d.rate.total_bytes.val - g.bytes_emitted.val) d.cnp_size_bytes.val (v.markable f.id)
  | .Tcp t => .tcp t.mss_bytes.val suffix t.ack_size_bytes.val
      (decide (t.bytes_in_flight.val ≠ 0)) (v.liveTcp f.id)
  | .Roce r => .roce r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.snd_una.val)
      (v.roceAck f).val (decide (r.snd_una.val < g.bytes_emitted.val)) (v.residentRoce f.id)
  | .Swift s => .roce s.mtu_bytes.val (s.total_bytes.val - s.snd_una.val)
      (v.roceAck f).val (decide (s.snd_una.val < g.bytes_emitted.val)) (v.residentRoce f.id)
  | .Hpcc h => .hpcc h.pacer.mtu_bytes.val (h.pacer.total_bytes.val - h.snd_una.val)
      h.int_wire_bytes.val (v.roceAck f).val (decide (h.snd_una.val < g.bytes_emitted.val))
      (v.residentRoce f.id)

def Trimmed (v : Inventory) (g : FlowGeneratorState) (suffix : Nat) : Prop :=
  ∀ t, g.kind = .Tcp t → Suffix (v.packets g.flow) g.next_emission.status t suffix

variable {P T : Type} {next : Packets P} {ops : Transport T} {ctx : T} {v : Inventory}

private theorem u64_saturating_add_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = min (2 ^ 64 - 1) (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, UScalar.max]
  exact Nat.mod_eq_of_lt (by have := Nat.min_le_left (2 ^ 64 - 1) (x.val + y.val); omega)

/-- Both directions, including a late reply to resident data and an
already emitted, partially acknowledged segment. -/
theorem sizes_cover {f : FlowDescriptor} {g : FlowGeneratorState} {attempts data reply : U64}
    {suffix bytes : Nat} {answer : Bool}
    (supply : Supply next ops ctx v)
    (run : sizes ops ctx f g attempts = ok (data, reply))
    (possible : Trimmed v g suffix)
    (offered : offers (source v f g suffix) (decide (attempts.val ≠ 0)) answer bytes) :
    bytes ≤ if answer then reply.val else data.val := by
  cases kind : g.kind <;>
    simp only [sizes, kind, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.lt_equiv,
      supply.live, supply.ecn, supply.roce, supply.reply] at run
  case Constant c =>
    by_cases enabled : attempts.val = 0 <;>
      simp [enabled] at run <;>
      cases answer <;> simp [source, kind, offers, enabled] at offered ⊢
    simp_all
  case Rate r =>
    by_cases enabled : attempts.val = 0
    · cases answer <;> simp [source, kind, offers, enabled] at offered
    simp [enabled] at run
    obtain ⟨remaining, sub, run⟩ := bound run
    have amount := UScalar.sub_equiv r.total_bytes g.bytes_emitted
    simp [sub] at amount
    simp at run
    cases answer <;> simp [source, kind, offers, enabled] at offered ⊢
    rw [← run.1, core.cmp.impls.OrdU64.min_val]
    omega
  case Dcqcn d =>
    by_cases enabled : attempts.val = 0
    · cases reported : v.markable f.id <;>
        simp [enabled, reported] at run <;>
        cases answer <;> simp [source, kind, offers, enabled, reported] at offered ⊢
      simp_all
    simp [enabled] at run
    obtain ⟨remaining, sub, run⟩ := bound run
    have amount := UScalar.sub_equiv d.rate.total_bytes g.bytes_emitted
    simp [sub] at amount
    simp at run
    cases answer <;> simp [source, kind, offers, enabled] at offered ⊢
    · rw [← run.1, core.cmp.impls.OrdU64.min_val]
      omega
    · rw [← run.2, offered]
  case Tcp t =>
    by_cases issued : t.bytes_in_flight.val = 0
    · by_cases enabled : attempts.val = 0 <;> cases live : v.liveTcp f.id <;>
        simp [enabled, issued, live] at run <;>
        cases answer <;> simp [source, kind, offers, enabled, issued, live] at offered ⊢ <;> simp_all
    by_cases enabled : attempts.val = 0 <;>
      simp [enabled, issued] at run <;>
      obtain ⟨cap, limit, run⟩ := bound run <;>
      obtain ⟨_, enum, ledger⟩ := supply.tcp g t cap limit <;>
      have covers := ledger_covers enum ledger (possible t kind) <;>
      simp at run <;> rw [← run.1, ← run.2, core.cmp.impls.OrdU64.max_val] <;>
      cases answer <;> simp [source, kind, offers, enabled, issued] at offered ⊢ <;> omega
  case Roce r =>
    by_cases enabled : attempts.val = 0 <;>
      by_cases issued : r.snd_una.val < g.bytes_emitted.val <;>
      cases live : v.residentRoce f.id <;>
      simp [roce_future_data_max_bytes, lift, enabled, issued, live] at run <;>
      rw [← run.1, ← run.2] <;>
      cases answer <;> simp [source, kind, offers, enabled, issued, live,
        core.cmp.impls.OrdU64.min_val, PfcControl.InFlight.difference] at offered ⊢ <;> omega
  case Swift s =>
    by_cases enabled : attempts.val = 0 <;>
      by_cases issued : s.snd_una.val < g.bytes_emitted.val <;>
      cases live : v.residentRoce f.id <;>
      simp [lift, enabled, issued, live] at run <;>
      rw [← run.1, ← run.2] <;>
      cases answer <;> simp [source, kind, offers, enabled, issued, live,
        core.cmp.impls.OrdU64.min_val, PfcControl.InFlight.difference] at offered ⊢ <;> omega
  case Hpcc h =>
    by_cases enabled : attempts.val = 0 <;>
      by_cases issued : h.snd_una.val < g.bytes_emitted.val <;>
      cases live : v.residentRoce f.id <;>
      simp [hpcc_future_data_max_bytes, lift, enabled, issued, live] at run <;>
      rw [← run.1, ← run.2] <;>
      cases answer <;> simp [source, kind, offers, enabled, issued, live,
        u64_saturating_add_val, core.cmp.impls.OrdU64.min_val,
        PfcControl.InFlight.difference] at offered ⊢ <;> omega

end PfcControl.Validated.Forecast
