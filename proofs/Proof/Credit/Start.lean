import Proof.Credit.Monitor
import Proof.Credit.Release
import Proof.Pfc.HostRoleQueue

/-! Switch service. The scheduler supplies a *trial* physical index and
state. Committing a trial is a separate operation after removal. It also
includes the discipline's drain update on the remaining physical line. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec

abbrev Commit (Q T : Type) := core.ops.function.FnMut T (Q × PayloadId)
  (core.result.Result Unit ExecutionError)

variable {Q T : Type} {ops : pfc.host.Queue Q} {commit : Commit Q T}
    {contents : Q → List PayloadId} {q q' : Q} {trial final : T} {node : NodeId}
    {pos : Usize} {pkt : PacketDescriptor} {depth : U64} {input : Option LinkId}
    {ms : Trackers} {pending : Bool} {c : CreditEgressState} {out : Option CreditEgressState}

def port (line : List PayloadId) (busy : Option PayloadId) (pending : Bool)
    (output : Option CreditEgressState) (t : T) : Port T :=
  ⟨line.map UScalar.val, busy.map UScalar.val, pending, output.map balance, t⟩

/-- A shortage consumes the token, without a physical removal, debit,
reservation release or scheduler update. No later packet can bypass it. -/
theorem shortage (ops : pfc.host.Queue Q) (commit : Commit Q T)
    (node : NodeId) (input : Option LinkId) (pending : Bool) (ms : Trackers)
    (depth : U64) (trial final : T)
    (atPos : (contents q)[pos.val]? = some pkt.id)
    (hq : 0 < c.unit_bytes.val)
    (short : c.available_credits.val * c.unit_bytes.val < pkt.size_bytes.val) :
    credit.start ops commit node pos pkt input pending (some c) ms q none depth trial =
      ok (.Ok none, false, some c, ms, q, none, depth, trial) ∧
    (port (contents q) none pending (some c) trial).start
      (some (pos.val, pkt.size_bytes.val, final)) =
        some (port (contents q) none false (some c) trial) := by
  obtain ⟨n, units, value⟩ := egress_units c pkt.size_bytes hq
  have insufficient : c.available_credits.val < n.val := by
    rw [value, ← Nat.not_le, cost_le hq]
    omega
  constructor
  · simp [credit.start, units, UScalar.lt_equiv, insufficient]
  · simp [Port.start, port, List.getElem?_map, atPos, charge, balance, Nat.not_le.mpr short]

/-- State at the output after a successful authorization. -/
inductive Authorized (bytes : U64) : Option CreditEgressState → Option CreditEgressState → Prop where
  | openPort : Authorized bytes none none
  | debit {c : CreditEgressState} {n left : U64} :
      c.packet_units bytes = ok n → n.val ≤ c.available_credits.val →
      c.available_credits - n = ok left →
      charge (balance c) bytes.val = some (balance {c with available_credits := left}) →
      Authorized bytes (some c) (some {c with available_credits := left})

theorem authorize (c : CreditEgressState) (bytes : U64)
    (hq : 0 < c.unit_bytes.val) (fits : bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    ∃ after, Authorized bytes (some c) (some after) ∧ grant after = grant c ∧
      after.available_credits.val = c.available_credits.val - cost c.unit_bytes.val bytes.val := by
  obtain ⟨n, units, value⟩ := egress_units c bytes hq
  have enough : n.val ≤ c.available_credits.val := by rwa [value, cost_le hq]
  obtain ⟨left, sub, eq⟩ := Protocols.success (U64.sub_spec enough)
  exact ⟨_, .debit units enough sub (by simp [charge, balance, fits, eq, value]), rfl,
    by rw [eq.1, value]⟩

theorem send_refines (c : CreditEgressState) (bytes : U64)
    (s : Ledger) (free : s.free = c.available_credits.val) (whole : s.conserved (grant c))
    (hq : 0 < c.unit_bytes.val) (fits : bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    let post := s.send (cost c.unit_bytes.val bytes.val)
    ∃ after, Authorized bytes (some c) (some after) ∧ grant after = grant c ∧
      after.available_credits.val = post.free ∧ post.conserved (grant after) := by
  obtain ⟨after, debit, grantEq, eq⟩ := authorize c bytes hq fits
  exact ⟨_, debit, grantEq, by simpa only [Ledger.send, free] using eq,
    by rw [grantEq]; exact send_conserved whole (by rwa [free, cost_le hq])⟩

/-- One successful service, with or without a downstream credit gate.
Only the chosen monitor is written back. The removal and the call that
commits the scheduler use the same payload, in that order. -/
theorem start_refines (pending : Bool) {next : Option CreditEgressState}
    {plan : Option CreditReturnPlan} {changed : Option CreditIngressState}
    (line : PfcControl.HostRole.Deque ops contents q)
    (atPos : (contents q)[pos.val]? = some pkt.id)
    (granted : Authorized pkt.size_bytes out next)
    (transition : ∀ q', contents q' = (contents q).eraseIdx pos.val →
      commit.call_mut trial (q', pkt.id) = ok (.Ok (), final))
    (release : credit.release node (lookup ms input) pkt = ok (.Ok plan, changed))
    (waiting : pkt.size_bytes.val ≤ depth.val) :
    ∃ rest updated bytes, credit.start ops commit node pos pkt input pending out ms q none depth trial =
      ok (.Ok (some (pkt.id, plan)), false, next, updated, rest, some pkt.id, bytes, final) ∧
      contents rest = (contents q).eraseIdx pos.val ∧
      updated.val = replaced ms input changed ∧ bytes.val + pkt.size_bytes.val = depth.val ∧
      (port (contents q) none pending out trial).start
          (some (pos.val, pkt.size_bytes.val, final)) =
        some (port (contents rest) (some pkt.id) false next final) := by
  obtain ⟨rest, remove, values⟩ := line.remove _ _ atPos
  have record := transition rest values
  obtain ⟨back, get, _, replace⟩ := monitor_refines ms input
  obtain ⟨bytes, sub, val⟩ := minus waiting
  refine ⟨rest, back changed, bytes, ?_, values, replace _, by omega, ?_⟩
  · cases granted with
    | openPort =>
      simp only [credit.start, remove, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, record, get, release, lift, sub]
    | @debit c n left units enough debit _ =>
      simp only [credit.start, units, bind_ok, UScalar.lt_equiv, Nat.not_lt.mpr enough, ↓reduceIte,
        debit, remove, uncurry, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        record, get, release, lift, sub]
  · cases granted with
    | openPort => simp [port, Port.start, List.getElem?_map, atPos, values, List.eraseIdx_map]
    | debit _ _ _ chargeEq =>
      simp [port, Port.start, List.getElem?_map, atPos, values, List.eraseIdx_map, chargeEq]

end CreditProof
