import Proof.Dispatch.OnSpec.SwitchQueue
import Proof.Dispatch.PauseLaws

/-! # The PFC state of a switch port

A PFC port has one monitor for each incoming link and class, and one set of controllers for each class. The monitors
move by `Threshold.arrive` and `Threshold.drain` of the PFC specification, and the sets by a pause or resume frame. `Sound`
is what these specifications need of the state. It holds at the start, and each step keeps it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open PfcControl PfcControl.Switch
open HostArm (holders)
open ControlFrame (result)

/-- A set of controllers with its members in ascending order. -/
def Ascending (s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global) : Prop :=
  s.entries.Pairwise fun a b => a.val < b.val

/-- **What the PFC specification needs of a port.** Each enabled monitor has its thresholds in order and counts no more than
    its capacity, and it asks for a pause above XOFF and for none below XON. The sets of controllers are in order. -/
structure Sound (p : image.PfcQueueState) : Prop where
  monitors : ∀ m ∈ p.ingresses.val, ∀ (i : Usize) (h : i.val < 8), Threshold.Valid (Threshold.monitor m i h)
  sets : ∀ s ∈ p.paused_by_controller.val, Ascending s

/-- The monitor of the link `incoming` for the class `lane`. -/
abbrev meter (p : image.PfcQueueState) (incoming : Option event.LinkId) (lane : Usize) (h : lane.val < 8) :
    Option LeanGuard.Days.LinkReplay.Monitor := cell p.ingresses.slice incoming lane h

/-- What a monitor counts: the packet of the event `a`, from the link `incoming`. -/
def counts (a : Raw) (packet : image.PacketDescriptor) (incoming : Option event.LinkId) (lane : Usize) : Threshold.Trigger :=
  ⟨EventProof.key a.key, a.target.val, (incoming.map UScalar.val).getD 0, lane.val, packet.flow.val, packet.size_bytes.val⟩

/-- **The monitors move as `u` says**: only the one of `incoming` and `lane` changes, and `signals` holds the pause or resume
    frame that `u` asks for. -/
def Moved (p p' : image.PfcQueueState) (incoming : Option event.LinkId) (lane : Usize) (h : lane.val < 8)
    (signals : Threshold.Signals) (u : Threshold.Update) : Prop :=
  Pressure p.ingresses.slice p'.ingresses.slice incoming lane h signals u ∧ p' = { p with ingresses := p'.ingresses }

variable {p p' : image.PfcQueueState} {a : Raw} {packet : image.PacketDescriptor} {lane : Usize} {incoming : Option event.LinkId}

private theorem counted (good : Sound p) (small : lane.val < 8) :
    Threshold.Input (Switch.lookup p.ingresses.slice incoming) ⟨a.key, a.target, 0#u64, lane, packet.flow, packet.size_bytes⟩
      (counts a packet incoming lane) where
  bound := small
  queue := rfl
  key := rfl
  node := rfl
  link x hx := by obtain ⟨_, is⟩ := lookup_link hx; subst is; rfl
  priority := rfl
  flow := rfl
  bytes := rfl
  valid m hm := by
    obtain ⟨x, look, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact good.monitors x (lookup_link look).1 lane small

/-- **The arrival at a monitor is the one of the PFC specification.** -/
theorem gauge_spec (good : Sound p) (small : lane.val < 8) {d : Option QueueSpec.Action} {choice : Option scalar.QueueAdmissionAction}
    {signals : Threshold.Signals} (run : gauge p a packet lane incoming d = some (choice, signals, p')) :
    ∃ u, Threshold.arrive (counts a packet incoming lane) (meter p incoming lane small)
        (Threshold.decision (QueueRole.verdict a.target d)) = .ok ⟨choice.map Threshold.policyAction, u⟩ ∧
      Moved p p' incoming lane small signals u := by
  unfold gauge at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨back, look, _, write⟩ := monitor_refines p.ingresses.slice incoming
  obtain ⟨⟨watch, back'⟩, look', run⟩ := bound run
  cases same (look.symm.trans look')
  obtain ⟨t, trig, run⟩ := bound run
  cases same trig
  obtain ⟨status, j, call, view⟩ := Threshold.arrive_refines (counted (a := a) (packet := packet) (incoming := incoming) good small)
    (answering a.target) d (QueueRole.verdict a.target d) (fun _ => rfl)
  obtain ⟨⟨r, watch'⟩, call', run⟩ := bound run
  cases same (call.symm.trans call')
  unfold Threshold.ArrivalView at view
  split at view
  · obtain ⟨rfl, _⟩ := view; cases same run
  · rename_i result spec
    obtain ⟨choice', actual, rfl, policy, out⟩ := view
    cases same run
    refine ⟨result.update, spec.trans (by rw [policy]), Pressure.of_write (write j) out, rfl⟩

/-- **The departure at a monitor is the one of the PFC specification.** -/
theorem settle_spec (good : Sound p) (small : lane.val < 8) {signals : Threshold.Signals}
    (run : settle p a packet lane incoming = some (signals, p')) :
    ∃ u, Threshold.drain (counts a packet incoming lane) (meter p incoming lane small) = some u ∧
      Moved p p' incoming lane small signals u := by
  unfold settle at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨back, look, _, write⟩ := monitor_refines p.ingresses.slice incoming
  obtain ⟨⟨watch, back'⟩, look', run⟩ := bound run
  cases same (look.symm.trans look')
  obtain ⟨t, trig, run⟩ := bound run
  cases same trig
  obtain ⟨status, j, call, view⟩ := Threshold.drain_refines (counted (a := a) (packet := packet) (incoming := incoming) good small)
  obtain ⟨⟨r, watch'⟩, call', run⟩ := bound run
  cases same (call.symm.trans call')
  split at view
  · obtain ⟨rfl, _⟩ := view; cases same run
  · rename_i u spec
    obtain ⟨actual, rfl, out⟩ := view
    cases same run
    exact ⟨u, spec, Pressure.of_write (write j) out, rfl⟩

/-- A step of the monitors keeps them valid. -/
theorem Moved.sound {small : lane.val < 8} {signals : Threshold.Signals} {u : Threshold.Update}
    (good : Sound p) (moved : Moved p p' incoming lane small signals u) : Sound p' := by
  obtain ⟨step, eq⟩ := moved
  refine ⟨fun m mem i h => ?_, by rw [eq]; exact good.sets⟩
  have mem : m ∈ replaced p.ingresses.slice incoming (Switch.lookup p'.ingresses.slice incoming) := by
    rw [← step.write]; exact mem
  have old : m ∈ p.ingresses.val ∨ Switch.lookup p'.ingresses.slice incoming = some m := by
    unfold replaced at mem
    split at mem
    · rename_i x _ is
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      exacts [.inl old, .inr is]
    · exact .inl mem
  rcases old with old | new
  · exact good.monitors m old i h
  by_cases same' : i = lane
  · subst same'
    refine step.output.valid _ ?_
    rw [← step.output.state, new]; rfl
  · have other := step.elsewhere incoming i h (.inr fun eq => same' (UScalar.eq_of_val_eq eq.symm))
    have here : cell p.ingresses.slice incoming i h = some (Threshold.monitor m i h) := by
      rw [← other, cell, new]; rfl
    obtain ⟨x, look, eq⟩ := Option.map_eq_some_iff.mp here
    rw [← eq]; exact good.monitors x (lookup_link look).1 i h

end DispatchProof.OnSpec
