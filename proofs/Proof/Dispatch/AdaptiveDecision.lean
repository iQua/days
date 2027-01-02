import Proof.Dispatch.AdaptiveWrite
import Proof.Dispatch.AdaptivePath
import Proof.Dispatch.Started

/-! # Invert the pre-admission call on a successful scalar dispatch -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open StoreProof (storeMap StoreInv payloadOf)

def pair (plan : spray.SprayImage) (f : spray.SprayFlowState) (d : image.PacketDescriptor)
    (leaf : U32) : Ends :=
  let src := fromSlot f (HostArm.forward d.kind)
  let dst := toSlot f (HostArm.forward d.kind)
  ⟨src, dst, plan.fabric.host_switch.val[src.val]?.getD 0#u32, leaf⟩

def arrival (x : State) (n : image.NodeDescriptor) (plan : spray.SprayImage)
    (runtime : scalar.SprayRuntime) (st : adaptive.AdaptiveState) (d : image.PacketDescriptor)
    (f : spray.SprayFlowState) (leaf : U32) : Arrival :=
  ⟨x, n, d.id, plan, runtime, UScalar.cast .Usize n.state_slot, st, pair plan f d leaf⟩

variable {x w : State} {im : image.SimulationImage} {n : image.NodeDescriptor} {plan : spray.SprayImage}
  {entry : StoreSpec.Entry image.PacketDescriptor}

def Decided (x w : State) (n : image.NodeDescriptor) (plan : spray.SprayImage) (d : image.PacketDescriptor) : Prop :=
  ∃ f runtime st leaf, Start.entryOf plan d.flow = some f ∧
    plan.fabric.host_switch.val[(toSlot f (HostArm.forward d.kind)).val]? = some leaf ∧
    Writes (arrival x n plan runtime st d f leaf) w

private theorem state_at {runtime : scalar.SprayRuntime} {st : adaptive.AdaptiveState}
    {s : Usize} (has : x.spray = some runtime) (row : runtime.switches.val[s.val]? = some st) :
    scalar.adaptive.TransitionState.adaptive_state x s n.id = ok (.Ok st) := by
  have inside : s < alloc.vec.Vec.len runtime.switches := (List.getElem?_eq_some_iff.mp row).1
  simp only [scalar.adaptive.TransitionState.adaptive_state, has, inside, ↓reduceIte, readVec row, bind_ok]

/-- A direct hop does not write memory. The successful probe identifies
    the last switch or the sole next switch. -/
def Direct (a : Arrival) : Prop :=
  (∃ host, a.probe = ok (some (.Host host))) ∨
  (∃ port, a.probe = ok (some (.Switch port)))

def Inspection (x w : State) (n : image.NodeDescriptor) (plan : spray.SprayImage)
    (d : image.PacketDescriptor) : Prop :=
  ∃ f runtime st leaf, Start.entryOf plan d.flow = some f ∧
    plan.fabric.host_switch.val[(toSlot f (HostArm.forward d.kind)).val]? = some leaf ∧
    x.spray = some runtime ∧ runtime.switches.val[n.state_slot.val]? = some st ∧
    ((w = x ∧ Direct (arrival x n plan runtime st d f leaf)) ∨
      Writes (arrival x n plan runtime st d f leaf) w)

/-- Frames return immediately after the packet read. Only routed packets
    need an entry in the flow table and a row of switch memory. -/
def CheckedChoice (x w : State) (n : image.NodeDescriptor) (plan : spray.SprayImage)
    (d : image.PacketDescriptor) : Prop :=
  (d.kind.is_control_frame = ok true ∧ w = x) ∨
  (d.kind.is_control_frame = ok false ∧ Inspection x w n plan d)

/-- Success identifies the packet and the branch taken by the guard. -/
theorem inspect_stored {id : event.PayloadId} (checked : Initial.Passed im plan)
    (state : ∀ rt, x.spray = some rt → n.state_slot.val < rt.switches.val.length →
      ∃ ss, im.switch_states.val[n.state_slot.val]? = some ss)
    (net : x.image = im) (whole : x.local_node = none) (choosing : Choosing x)
    (on : x.spray.isSome = im.spray.isSome) (store : StoreInv payloadOf x.packets)
    (run : scalar.adaptive.TransitionState.adaptive_choice x n id = ok (.Ok (), w)) :
    ∃ e, SwitchArm.packets x id.val = some e ∧ e.descriptor.id = id ∧ CheckedChoice x w n plan e.descriptor := by
  have passed : Initial.Passed x.image plan := net.symm ▸ checked
  rw [checked.present] at on
  obtain ⟨rt, has⟩ := Option.isSome_iff_exists.mp on
  let slot := UScalar.cast .Usize n.state_slot
  have localSlot : x.local_state_slot n = ok (.Ok slot) := by
    simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, slot, lift, bind_ok]
  simp only [scalar.adaptive.TransitionState.adaptive_choice, passed.present, spray.SprayImage.adaptive,
    passed.policy, bind_ok, ↓reduceIte, scalar.adaptive.TransitionState.choose_uplink, localSlot,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨packet, read, run⟩ := bound run
  cases packet with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  obtain ⟨e, found, rfl⟩ := HostArm.packet_read store read
  have named : e.descriptor.id = id := UScalar.eq_of_val_eq (SwitchArm.stored_id store found)
  refine ⟨e, found, named, ?_⟩
  rw [← named] at run
  have kind : e.descriptor.kind.is_control_frame = ok true ∨ e.descriptor.kind.is_control_frame = ok false := by
    cases e.descriptor.kind <;> first | exact .inl rfl | exact .inr rfl
  rcases kind with frame | routed
  · simp only [frame, bind_ok, ↓reduceIte] at run
    exact .inl ⟨frame, (congrArg Prod.snd (same run)).symm⟩
  refine .inr ⟨routed, ?_⟩
  simp only [routed, Bool.false_eq_true, ↓reduceIte, bind_ok, lift] at run
  obtain ⟨f, flow, run⟩ := bound run
  simp only [HostArm.travels_forward, slots_for, uncurry_apply_pair, bind_ok] at run
  obtain ⟨leaf, destination, run⟩ := bound run
  by_cases inside : slot < alloc.vec.Vec.len rt.switches
  swap
  · simp [scalar.adaptive.TransitionState.adaptive_state, has, inside,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  have position : slot.val = n.state_slot.val := SprayProof.u32_to_usize_val n.state_slot
  obtain ⟨ss, numbered⟩ := state rt has (by rw [← position]; exact inside)
  obtain ⟨st, row, valid⟩ := choosing.memory plan rt n.state_slot ss passed has (net ▸ numbered)
  have row' : rt.switches.val[slot.val]? = some st := by rw [position]; exact row
  obtain ⟨_, _, initial⟩ := Initial.initial_row checked numbered
  simp only [state_at (n := n) has row', bind_ok] at run
  obtain ⟨result, probe, run⟩ := bound run
  cases result with
  | none => simp at run
  | some result =>
  refine ⟨f, rt, st, leaf, Start.vec_at flow, Start.vec_at destination, has, row, ?_⟩
  cases result with
  | Host h => exact .inl ⟨(congrArg Prod.snd (same run)).symm, .inl ⟨h, probe⟩⟩
  | Switch p => exact .inl ⟨(congrArg Prod.snd (same run)).symm, .inr ⟨p, probe⟩⟩
  | Compare i j =>
  let a := arrival x n plan rt st e.descriptor f leaf
  right
  obtain ⟨left, first, run⟩ := bound run
  cases left with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok l =>
  simp only [bind_ok] at run
  obtain ⟨right, second, run⟩ := bound run
  cases right with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok r =>
  have finish := fun z => committed (z := z) (a := a) (i := i) (j := j) (x := l) (y := r) (w := w)
    has (choosing.table rt has) row' initial.shape valid probe first second
  simp only [bind_ok] at run
  cases prior : st.memory with
  | none =>
    rw [prior] at run
    exact finish (z := 0#u64) (.inl ⟨prior, rfl⟩) run
  | some port =>
    rw [prior] at run
    obtain ⟨last, remembered, run⟩ := bound run
    cases last with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok z =>
      simp only [bind_ok] at run
      exact finish (z := z) (.inr ⟨port, prior, remembered⟩) run

theorem inspect (h : Point im plan n) (net : x.image = im) (whole : x.local_node = none)
    (choosing : Choosing x) (on : x.spray.isSome = im.spray.isSome)
    (store : StoreInv payloadOf x.packets) (stored : SwitchArm.packets x entry.descriptor.id.val = some entry)
    (run : scalar.adaptive.TransitionState.adaptive_choice x n entry.descriptor.id = ok (.Ok (), w)) :
    CheckedChoice x w n plan entry.descriptor := by
  obtain ⟨e, found, _, step⟩ := inspect_stored h.checked (fun _ _ _ => h.state) net whole choosing on store run
  cases found.symm.trans stored
  exact step

theorem decision (h : Point im plan n) (net : x.image = im) (whole : x.local_node = none)
    (choosing : Choosing x) (on : x.spray.isSome = im.spray.isSome)
    (store : StoreInv payloadOf x.packets) (stored : SwitchArm.packets x entry.descriptor.id.val = some entry)
    (run : scalar.adaptive.TransitionState.adaptive_choice x n entry.descriptor.id = ok (.Ok (), w)) :
    w = x ∨ Decided x w n plan entry.descriptor := by
  rcases inspect h net whole choosing on store stored run with
    ⟨_, same⟩ | ⟨_, f, rt, st, leaf, flow, last, _, _, hop⟩
  · exact .inl same
  rcases hop with ⟨rfl, _⟩ | writes
  · exact .inl rfl
  · exact .inr ⟨f, rt, st, leaf, flow, last, writes⟩

end DispatchProof.AdaptiveArm
