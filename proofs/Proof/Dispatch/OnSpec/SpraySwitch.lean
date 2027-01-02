import Proof.Accept.AdaptiveRuntime
import Proof.Dispatch.AdaptiveFrame
import Proof.Dispatch.OnSpec.AdaptiveCall
import Proof.Dispatch.OnSpec.SprayStart

/-! # The only switch operation on a packet's rank

The scalar driver runs this operation before admission. A direct hop
does nothing. A comparison replaces a live rank and one memory row.
All the later operations in the same call preserve the memory table. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Completion SwitchArm AdaptiveArm
open StoreProof (StoreInv storeMap payloadOf)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x w y : Rust}
  {n : image.NodeDescriptor} {a : Raw} {h : model.TransitionHandler} {p : event.PayloadId} {value : U32}

/-- A validated memory table has one row per switch, also after a write. -/
def RowsFit (plan : spray.SprayImage) (x : Rust) : Prop :=
  ∀ rt, x.spray = some rt → rt.switches.val.length = plan.switches.val.length

theorem RowsFit.start {mode} (has : im.spray = some plan)
    (made : scalar.TransitionState.new im mode = ok (.Ok x)) : RowsFit plan x := by
  obtain ⟨_, rt, built, before⟩ := new_runtime has made
  intro runtime found
  cases before.symm.trans found
  rw [AdaptiveProof.Initial.load_rows.1 built]

theorem RowsFit.kept (fits : RowsFit plan x) (eq : memories y = memories x) : RowsFit plan y := by
  intro rt has
  unfold memories at eq
  rw [has, Option.map_some] at eq
  obtain ⟨prev, was, same⟩ := Option.map_eq_some_iff.mp eq.symm
  rw [← same]
  exact fits _ was

/-- One comparison with the old rank, the two readings, the optional
    remembered reading and the actual update at this slot. -/
def Compared (plan : spray.SprayImage) (x w : Rust) (n : image.NodeDescriptor)
    (id : event.PayloadId) (old value : U32) : Prop :=
  ∃ e f rt st leaf i j port next, packets x id.val = some e ∧ e.descriptor.id = id ∧
    Start.entryOf plan e.descriptor.flow = some f ∧
    plan.fabric.host_switch.val[(toSlot f (HostArm.forward e.descriptor.kind)).val]? = some leaf ∧
    e.descriptor.kind.is_control_frame = ok false ∧
    Write (arrival x n plan rt st e.descriptor f leaf) w i j port next old value

/-- The first part of the call. The only handler that can change
    a rank is a switch arrival under the adaptive policy. -/
inductive BeforeMoves (plan : spray.SprayImage) (x : Rust) (n : image.NodeDescriptor)
    (h : model.TransitionHandler) (a : Raw) : Rust → Prop
  | idle (away : h = .SwitchRemoteArrival → plan.config.mode ≠ .Adaptive) : BeforeMoves plan x n h a x
  | switch {w : Rust} (remote : h = .SwitchRemoteArrival) (active : plan.config.mode = .Adaptive)
      (ran : scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w))
      (decision : ∃ e, packets x a.payload.val = some e ∧ e.descriptor.id = a.payload ∧
        CheckedChoice x w n plan e.descriptor) : BeforeMoves plan x n h a w

theorem BeforeMoves.same (first : BeforeMoves plan x n h a w)
    (away : h = .SwitchRemoteArrival → plan.config.mode ≠ .Adaptive) : w = x := by
  cases first with
  | idle => rfl
  | switch remote active => exact (away remote active).elim

theorem BeforeMoves.change (first : BeforeMoves plan x n h a w) :
    w = x ∨ h = .SwitchRemoteArrival ∧ plan.config.mode = .Adaptive ∧
      ∃ r r', Compared plan x w n a.payload r r' := by
  cases first with
  | idle => exact .inl rfl
  | switch remote active _ dec =>
    obtain ⟨e, live, id, inspected⟩ := dec
    rcases inspected with ⟨_, same⟩ | ⟨routed, f, rt, st, leaf, entry, dest, _, _, hop⟩
    · exact .inl same
    rcases hop with ⟨rfl, _⟩ | ⟨i, j, port, next, r, r', chosen⟩
    · exact .inl rfl
    exact .inr ⟨remote, active, r, r', e, f, rt, st, leaf, i, j, port, next, live, id, entry, dest, routed, chosen⟩

theorem BeforeMoves.table (first : BeforeMoves plan x n h a w) (table : SprayTable im plan T x)
    (has : im.spray = some plan) (fits : RowsFit plan x) : SprayTable im plan T w ∧ RowsFit plan w := by
  rcases first.change with rfl | ⟨_, active, r, r', e, f, rt, st, leaf, i, j, port, next, _, _, _, _, _, step⟩
  · exact ⟨table, fits⟩
  have off : plan.config.mode ≠ .Feedback := by rw [active]; nofun
  obtain ⟨_, ps, put, valid, _, _⟩ := step.installed (table.other off) (table.net ▸ has)
  subst w
  refine ⟨⟨table.net, rfl, fun yes => absurd yes off, fun _ => valid⟩, ?_⟩
  intro rt' current
  cases current
  simp only [alloc.vec.Vec.set_val_eq, List.length_set]
  exact fits rt step.runtime

theorem Compared.frame {id r r'} (change : Compared plan x w n id r r') :
    choiceNow x id = some r ∧ choiceNow w id = some r' ∧
    (∀ q, q ≠ id → choiceNow w q = choiceNow x q) ∧
    w.spray.map (·.departed) = x.spray.map (·.departed) := by
  obtain ⟨e, f, rt, st, leaf, i, j, port, next, _, rfl, _, _, _, step⟩ := change
  have old : storeMap choiceOf rt.packets e.descriptor.id.val = some ⟨e.descriptor.id, r⟩ := step.ranks.2
  have loaded : x.spray = some rt := step.runtime
  obtain ⟨ps, _, effect, put⟩ := step.changed
  change storeMap choiceOf ps = (storeMap choiceOf rt.packets).put e.descriptor.id.val ⟨e.descriptor.id, r'⟩ at effect
  change w = {x with spray := some {rt with packets := ps, switches := _}} at put
  rw [put]
  refine ⟨by simp [choiceNow, loaded, old], by simp [choiceNow, effect, StoreSpec.Map.put], ?_, by rw [loaded]; rfl⟩
  intro q ne
  have other : q.val ≠ e.descriptor.id.val := fun eq => ne (UScalar.eq_of_val_eq eq)
  simp [choiceNow, loaded, effect, StoreSpec.Map.put, other]

/-- New ranks are traceable through this call to the previous live
    rank of the very same packet. Departed records remain historical. -/
def RefinedAt (plan : spray.SprayImage) (x w : Rust) (n : image.NodeDescriptor)
    (h : model.TransitionHandler) (a : Raw) (p : event.PayloadId) (value : U32) : Prop :=
  h = .SwitchRemoteArrival ∧ plan.config.mode = .Adaptive ∧ p = a.payload ∧
    ∃ old, Compared plan x w n p old value

theorem BeforeMoves.traces (first : BeforeMoves plan x n h a w) (held : Held w p value) :
    Held x p value ∨ RefinedAt plan x w n h a p value := by
  rcases first.change with rfl | ⟨remote, active, r, r', change⟩
  · exact .inl held
  obtain ⟨_, got, other, archive⟩ := change.frame
  rcases held with present | ⟨rt, has, record⟩
  · by_cases hit : p = a.payload
    · subst p
      cases got.symm.trans present
      exact .inr ⟨remote, active, rfl, r, change⟩
    · exact .inl (.inl ((other _ hit).symm.trans present))
  · rw [has, Option.map_some] at archive
    obtain ⟨prev, was, eq⟩ := Option.map_eq_some_iff.mp archive.symm
    exact .inl (.inr ⟨prev, was, by rw [eq]; exact record⟩)

end DispatchProof.OnSpec
