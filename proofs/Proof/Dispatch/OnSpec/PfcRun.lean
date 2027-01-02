import Proof.Dispatch.OnSpec.PfcDispatch
import Proof.Dispatch.OnSpec.AdaptiveTrail
import Proof.Dispatch.OnSpec.SwiftTicks

/-! # A PFC step for every switch visit in a run

Use the same index in the raw log and in the execution. This includes
silent visits, and a saved history needs no additional condition on
rank choices for the PFC step. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool} {B : model.TransitionHandler → Body Rows}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {mode : scalar.ObservationMode}

/-- Each switch transition reads the engine immediately before the
    indexed raw call and compares the result to that call's state
    and ordered event batch. The validated physical site is fixed
    by the image, the LP number and its switch slot. -/
def Steps (r : Setting H M A Y) (plan : spray.SprayImage) (frames : List (Frame Rows)) : Prop :=
  ∀ i id slot parent input res,
    frames[i]? = some ⟨⟨id, .switch, slot⟩, parent, input, res⟩ →
    ∃ v x node hand seq j, r.log[i]? = some v ∧ StartsAt r.d r.x₀ r.log i x ∧
      scalar.dispatch_target r.d.nodes v.parent = ok (.Ok (node, hand)) ∧
      node ∈ r.net.nodes.val ∧ node.kind = .Switch ∧ node.id = v.parent.target ∧
      id = v.parent.target.val ∧ slot = node.state_slot.val ∧
      parent = project r.c.marks v.parent ∧ res.children = v.children.val.map (project r.c.marks) ∧
      (siteOf r plan id slot).ports.Nodup ∧
      Step r plan x v.shown node v.parent input seq res j

theorem steps (tr : Trail r plan swift frames) (setup : Setup r) (routes : Routes r)
    (off : r.HPCC = false) (sub : SwitchBodies r B)
    (exec : Execution r.c r.d r.image (pinned (Dispatched B) origin)
      r.shape q before r.x₀ y last final r.log frames after)
    (counts : ∀ f ∈ frames, OnSwitch BalancedPorts f.node f.input)
    (single : ∀ f ∈ frames, OnSwitch SingleTotal f.node f.input)
    (sound : ∀ f ∈ frames, OnSwitch SoundPorts f.node f.input) :
    Steps r plan frames := by
  intro i id slot parent input res at'
  have net := tr.network
  have mem := List.mem_of_getElem? at'
  obtain ⟨v, x, s, row, eq, start, sync, pending, state, _, lookup, _⟩ :=
    OnSpec.indexed exec net.machine.takes at'
  obtain ⟨z, node, hand, f, found, initial, visit⟩ := tr.calls i v row
  cases same_start net.machine.takes initial start
  have batches := congrArg (·[i]?) exec.batches
  simp only [List.getElem?_map, row, at', Option.map_some, Option.some.injEq] at batches
  obtain ⟨member, owns⟩ := exec.loop.targeted _ mem
  obtain ⟨raw, owner, _⟩ := dispatch_target visit.target
  have seen : descriptor node ∈ r.image.nodes := by rw [← net.machine.nodes]; exact List.mem_map_of_mem raw
  have target : id = v.parent.target.val := owns.trans (congrArg DaysExecutor.Event.target eq.symm)
  have same : descriptor node = ⟨id, .switch, slot⟩ :=
    List.inj_on_of_nodup_map net.machine.ids seen member (owner.trans target.symm)
  have switch : node.kind = .Switch := by
    cases k : node.kind <;> simp [descriptor, role, k] at same ⊢
  have index : slot = node.state_slot.val := (congrArg NodeDescriptor.stateSlot same).symm
  have given : node ∈ r.net.nodes.val := by
    rw [← net.switching.nodes] at seen
    obtain ⟨_, there, match'⟩ := List.mem_map.mp seen
    exact descriptor_injective match' ▸ there
  have point := net.prepared.point net.checked given switch
  change project r.c.marks v.parent = parent at eq
  subst parent id slot
  have layout := layouts exec _ mem
  have length := layout_of sync _ member
  have h : VisitAt r plan _ s node v.parent input res :=
    ⟨net, setup, routes, point, UScalar.eq_of_val_eq owner, member, sync, pending, state,
      counts _ mem, single _ mem, sound _ mem, by
        change input = s.localState ⟨v.parent.target.val, .switch, node.state_slot.val⟩ at state
        rw [state]; exact layout.2.1.trans length.2.1.symm⟩
  obtain ⟨_, arm, a, mark, seq, rows, req, parent, _, called, cursor⟩ := exec.loop.called _ mem
  obtain ⟨rfl, _⟩ := wire_injective parent
  have pairs : PortPairs res.nextState := paired_after exec _ mem
  obtain ⟨j, action⟩ := h.dispatch visit off lookup pairs.1 layout.1 cursor (at_switch rfl (sub called))
  exact ⟨v, _, node, hand, seq, j, row, start, visit.target, given, switch, h.owner,
    rfl, rfl, rfl, (congrArg Prod.snd batches).symm, h.distinct, action⟩

end DispatchProof.OnSpec.Adaptive.Pause
