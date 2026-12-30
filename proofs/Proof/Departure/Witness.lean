import Proof.Departure.Service
import Proof.Departure.Rows

/-! A service drawn strictly inside the ramp. The SP wake token is 14,
but the actual packet is 16. Their variates give opposite decisions.
CI captures the token from the dispatch and the transmitted packet from
the busy port after this step. -/

namespace DepartureWitness

open Aeneas Aeneas.Std Result RustTime QueueSpec QueueProof

structure Capture where
  seed : Nat
  policy : List Nat
  event : List Nat
  selected : List Nat
  waiting : List (List Nat)
  draws : List Nat
  row : List Nat
  deriving DecidableEq, Repr

def captured : Capture where
  seed := 7
  policy := [12288, 2048, 12288, 1, 1]
  event := [1656, 2, 6, 0, 14]
  selected := [16, 4096, 2]
  waiting := [[14, 4096, 2], [17, 4096, 1]]
  draws := [12646139757940688024, 9629308962566427979]
  row := [16, 8192, 4096, 0, 1, 1]

def policy : model.EcnRampPolicy where
  capacity_bytes := 12288#u64
  kmin_bytes := 2048#u64
  kmax_bytes := 12288#u64
  pmax_numerator := 1#u64
  pmax_denominator := 1#u64

def rule := ramp (EcnProof.cfg policy)

theorem valid : rule.admissible := by
  unfold Ramp.admissible
  decide +kernel

def wire (c : Capture) : Packet := ⟨c.selected[0]!, c.selected[1]!, true, false⟩

def behind (c : Capture) := (c.waiting.map (fun x => x[1]!)).sum

def draw (c : Capture) (id : Nat) := variate c.seed c.event[2]! c.event[3]! id

def Realized (c : Capture) : Prop :=
  c.policy = [policy.capacity_bytes.val, policy.kmin_bytes.val, policy.kmax_bytes.val,
    policy.pmax_numerator.val, policy.pmax_denominator.val] ∧ rule.admissible ∧
  c.event[1]! = 2 ∧ c.event[4]! ≠ (wire c).payload ∧
  rule.kmin < behind c ∧ behind c < rule.kmax ∧ behind c + (wire c).bytes ≤ rule.capacity ∧
  c.draws = [draw c c.event[4]!, draw c (wire c).payload] ∧
  rule.leaving true (behind c) (draw c c.event[4]!) = .enqueue ∧
  MarkPoint.departure.leave (.ramp rule) (behind c) (wire c) (draw c (wire c).payload) =
    ({ wire c with ce := true }, some ⟨behind c, (wire c).bytes, false, true, .mark⟩) ∧
  c.row = [(wire c).payload, behind c, (wire c).bytes, 0, 1, 1]

theorem applies : Realized captured := by
  refine ⟨rfl, valid, ?_⟩
  decide +kernel

/-- The captured service gives a mark with the actual Rust ramp and
draw callback, without counting the selected packet again. -/
theorem shipped :
    let f := scalar.ecn_ramp_action.closure.Insts.CoreOpsFunctionFnOnceTupleU64
    mark_point.leaving f policy 8192#u64 true (7#u64, 6#u64, 0#u64, 16#u64) = ok .Mark := by
  intro f
  obtain ⟨u, call, sample⟩ := EcnProof.callback_refines 7#u64 6#u64 0#u64 16#u64
  obtain ⟨decision, _⟩ := DepartureProof.leaving_refines f policy valid 8192#u64 true
    (7#u64, 6#u64, 0#u64, 16#u64) u (fun _ => call)
  have chosen : rule.leaving true 8192 (draw captured 16) = .mark := by decide +kernel
  rw [sample, sample_eq] at decision
  change _ = ok (EcnProof.action (toAqm (rule.leaving true 8192 (draw captured 16)))) at decision
  rw [chosen] at decision
  exact decision

end DepartureWitness
