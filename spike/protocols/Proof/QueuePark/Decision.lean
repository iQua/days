import Proof.QueuePark.Funs
import LeanGuard.Days.Semantics
import Proof.QueueOrder.Iterator
import Proof.QueueCredit.Result
import LeanGuard.Days.Roce.Semantics

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image
open LeanGuard.Days

def lookupFlow (im : SimulationImage) (id : U64) : Option FlowDescriptor :=
  im.flows.val[id.val]?.filter (fun f => f.id = id)

def stage (s : HostState) (pos : Nat) : Option CollectiveStage :=
  s.stages.val[pos]?.join

def running : GeneratorStatus → Bool
  | .Stopped => false
  | _ => true

def packetBytes (r : RoceGenerator) : Nat :=
  min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - r.next_psn.val)

/-- Even when no data remain the byte comparison is defined. An empty
    packet consumes zero units and never divides by the credit unit. -/
def blocked (p : HostPfcState) (priority : Nat) (r : RoceGenerator) : Except Error Bool :=
  match p.credit with
  | some c =>
    if packetBytes r ≠ 0 ∧ c.unit_bytes.val = 0 then .error .divisionByZero
    else .ok (decide (c.unit_bytes.val * c.available_credits.val < packetBytes r))
  | none =>
    match p.paused_by_controller.val[priority]? with
    | none => .error .arrayOutOfBounds
    | some controllers => .ok (!controllers.isEmpty)

def unfinished (status : GeneratorStatus) (r : RoceGenerator) : Bool :=
  running status && r.next_psn.val < r.pacer.total_bytes.val && r.snd_una.val < r.pacer.total_bytes.val

/-- A pause restart needs an unarmed pair with remaining work. Window
    parking has its own restart condition. -/
def parkClass (p : HostPfcState) (priority : Nat) (status : GeneratorStatus)
    (r : RoceGenerator) : Except Error (Option Nat) := do
  if (← blocked p priority r) && !r.pacer_armed && !r.window_parked && unfinished status r then
    if priority < 8 then return some priority else throw .arrayOutOfBounds
  return none

def decision (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (g : FlowGeneratorState) (pos : Nat) : Except Error (Option Nat) :=
  match g.kind with
  | .Roce r =>
    if (stage s pos).any (fun st => !st.activated) then .ok none else
    match lookupFlow im g.flow with
    | some flow => parkClass p flow.priority.val g.next_emission.status r
    | none => .ok none
  | _ => .ok none

def checked {α : Type} : Except Error α → Result α
  | .error e => fail e
  | .ok x => ok x

theorem flow_refines (im : SimulationImage) (id : U64)
    (width : System.Platform.numBits = 64) :
    RustQueuePark.validate.flow im id = ok (lookupFlow im id) := by
  have idval : (UScalar.cast .Usize id).val = id.val := by
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, width, Nat.mod_eq_of_lt]
    have := U64.le_max id
    omega
  simp only [RustQueuePark.validate.flow,
    RustQueuePark.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    RustQueuePark.core.result.Result.ok, RustQueuePark.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.slice.Slice.get, alloc.vec.Vec.deref, Slice.from_val, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, idval, lookupFlow]
  cases im.flows.val[id.val]? <;>
    simp [RustQueuePark.core.option.Option.filter, Option.filter,
      RustQueuePark.validate.flow.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1FlowDescriptorBool.call_once,
      RustQueuePark.event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
  split <;> rfl

theorem stage_refines (s : HostState) (pos : Usize) :
    s.stage pos = ok (stage s pos.val) := by
  simp only [HostState.stage, core.slice.Slice.get, alloc.vec.Vec.deref, Slice.from_val,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok, stage]
  cases s.stages.val[pos.val]? <;> simp [RustQueuePark.core.option.OptionShared0T.copied,
    RustQueuePark.core.option.OptionOption.flatten]

theorem status_refines (status : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus status .Stopped =
        ok (running status) := by
  cases status <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq,
      running] <;> decide +kernel

theorem shortage_refines (r : RoceGenerator) (c : CreditEgressState)
    (p : HostPfcState) (priority : Nat) (credit : p.credit = some c) :
    (if r.next_psn < r.pacer.total_bytes then do
      let size ← RustQueuePark.roce.packet_size r r.next_psn
      let units ← c.packet_units size
      ok (decide (c.available_credits < units))
    else ok false) = checked (blocked p priority r) := by
  simp only [blocked, credit]
  by_cases active : r.next_psn < r.pacer.total_bytes
  · rw [ite_eq_left active]
    have lt : r.next_psn.val < r.pacer.total_bytes.val := active
    obtain ⟨d, hd, hv, _⟩ := Protocols.success (U64.sub_spec lt.le)
    obtain ⟨size, hs, he⟩ : ∃ n, RustQueuePark.roce.packet_size r r.next_psn = ok n ∧
        n.val = packetBytes r := by
      rw [RustQueuePark.roce.packet_size, hd, bind_ok, packetBytes, ← hv]
      split
      · rename_i h
        exact ⟨_, rfl, (Nat.min_eq_left (Nat.le_of_lt h)).symm⟩
      · rename_i h
        exact ⟨_, rfl, (Nat.min_eq_right (Nat.le_of_not_gt h)).symm⟩
    have eq : QueueCreditProof.Refines (c.packet_units size) size.val c.unit_bytes.val :=
      QueueCreditProof.egress_packet_units_refines
        ⟨c.available_credits, c.initial_credits, c.unit_bytes⟩ size
    rw [QueueCreditProof.Refines, he] at eq
    rw [hs, bind_ok]
    split
    · rename_i bad
      rw [ite_eq_left bad] at eq
      simp [eq, checked]
    · rename_i good
      rw [ite_eq_right good] at eq
      obtain ⟨units, run, _, enough⟩ := eq
      rw [run, bind_ok, checked]
      have short : c.available_credits < units ↔
          c.unit_bytes.val * c.available_credits.val < packetBytes r :=
        not_le.symm.trans ((not_congr (enough c.available_credits.val)).trans not_le)
      simp only [short]
  · have done : r.pacer.total_bytes.val ≤ r.next_psn.val := Nat.le_of_not_gt active
    simp [active, packetBytes, Nat.sub_eq_zero_of_le done, checked]

theorem pfc_refines (p : HostPfcState) (r : RoceGenerator) (i : Usize) (none : p.credit = .none) :
    p.is_paused i = checked (blocked p i.val r) := by
  simp only [HostPfcState.is_paused, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, blocked, none]
  cases p.paused_by_controller.val[i.val]? <;>
    simp [checked, RustQueuePark.alloc.collections.btree.set.BTreeSet.is_empty]

theorem pfc_decision_refines (p : HostPfcState) (r : RoceGenerator) (status : GeneratorStatus)
    (priority : Nat) (mask : Semantics.Pfc.PauseMask) (controllers : List U64)
    (mode : p.credit = none)
    (valid : p.paused_by_controller.val[priority]? = some controllers)
    (same : controllers.map (·.val) = mask.getD priority []) :
    parkClass p priority status r = .ok
      (if !Semantics.Pfc.eligible mask priority && !r.pacer_armed && !r.window_parked &&
        unfinished status r then some priority else none) := by
  have range : priority < 8 := by
    have h := List.getElem?_eq_some_iff.mp valid
    have len : p.paused_by_controller.val.length = 8 := p.paused_by_controller.property
    rw [← len]
    exact h.choose
  simp only [parkClass, blocked, mode, valid]
  simp [Semantics.Pfc.eligible, ← same,
    range, Bind.bind, Except.bind, pure, Except.pure]
  split <;> rfl

theorem credit_decision_refines (p : HostPfcState) (r : RoceGenerator) (status : GeneratorStatus)
    (priority : Nat) (c : CreditEgressState) (cfg : Roce.SenderConfig)
    (mode : p.credit = some c) (valid : priority < 8)
    (mtu : cfg.mtuBytes = r.pacer.mtu_bytes.val) (total : cfg.totalBytes = r.pacer.total_bytes.val)
    (unit : Roce.packetSize cfg r.next_psn.val ≠ 0 → c.unit_bytes.val ≠ 0) :
    parkClass p priority status r = .ok
      (if decide (c.unit_bytes.val * c.available_credits.val < Roce.packetSize cfg r.next_psn.val) &&
        !r.pacer_armed && !r.window_parked && unfinished status r then some priority else none) := by
  have eq : Roce.packetSize cfg r.next_psn.val = packetBytes r := by
    simp [Roce.packetSize, packetBytes, mtu, total]
  rw [eq] at unit ⊢
  have safe : ¬(packetBytes r ≠ 0 ∧ c.unit_bytes.val = 0) :=
    fun ⟨nz, zero⟩ => unit nz zero
  simp [parkClass, blocked, mode, safe, valid, Bind.bind, Except.bind, pure, Except.pure]
  split <;> rfl

end QueueParkProof
