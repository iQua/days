import Proof.Queue.Bridge

/-! CI runs `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar with full
observation and takes the first ECN decision of each branch in canonical
event order: a drop past the byte capacity, an acknowledgment, data below
`Kmin`, data at or above `Kmax`, and an unmarked and a marked arrival inside
the ramp. It compares them with this instance. The policy words meet the
premise of `QueueProof.ecn_action_spec`, and every recorded action and CE
bit is the specification's. -/

namespace QueueWitness

open Aeneas Aeneas.Std Result RustTime QueueSpec QueueProof EcnProof

structure Capture where
  seed : Nat
  policy : List Nat
  rows : List (List Nat)
  deriving Repr, DecidableEq

def captured : Capture where
  seed := 16
  policy := [20000, 14000, 18000, 4, 5]
  rows := [[9, 0, 241, 1, 19576, 1000, 0, 0, 2], [4, 0, 60, 0, 0, 64, 0, 0, 0],
    [4, 0, 12, 1, 0, 1000, 0, 0, 0], [9, 0, 217, 1, 17576, 1000, 0, 1, 1],
    [9, 0, 278, 1, 13448, 1000, 0, 0, 0], [9, 0, 169, 1, 13448, 1000, 0, 1, 1]]

/-- The fixture's `ecn = { kmin_bytes = 14_000, kmax_bytes = 18_000, pmax = 0.8 }`
with `ecn_capacity_bytes = 20_000`, as lowered. -/
def shipped : model.EcnRampPolicy := ⟨20000#u64, 14000#u64, 18000#u64, 4#u64, 5#u64⟩

def code : QueueSpec.Action → Nat
  | .enqueue => 0
  | .mark => 1
  | .drop => 2

/-- One recorded decision: node, queue, payload, data bit, waiting bytes,
size, CE before and after, action. -/
def holds (seed : Nat) (row : List Nat) : Bool :=
  let a := (ramp (cfg shipped)).decide (row[3]! == 1) row[4]! row[5]!
    (variate seed row[0]! row[1]! row[2]!)
  row.length == 9 && row[8]! == code a &&
    row[7]! == (if a == .mark then 1 else row[6]!)

def Realized (c : Capture) : Prop :=
  c.policy = [20000, 14000, 18000, 4, 5] ∧ (ramp (cfg shipped)).admissible ∧
    c.rows.all (holds c.seed) = true

instance : Decidable (ramp (cfg shipped)).admissible := by
  unfold Ramp.admissible
  infer_instance

theorem applies : Realized captured := by
  refine ⟨rfl, by decide, by decide +kernel⟩

/-- The premise of the decision theorem holds for the shipped policy. -/
theorem admitted : ecn_ramp.ecn_ramp_policy_check shipped = ok (.Ok ()) :=
  (policy_spec shipped).mpr applies.2.1

end QueueWitness
