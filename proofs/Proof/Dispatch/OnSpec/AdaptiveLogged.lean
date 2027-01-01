import Proof.Dispatch.OnSpec.AdaptiveIndex
import Proof.Dispatch.OnSpec.AdaptiveOrder
import Proof.Dispatch.OnSpec.DepthRun

/-! # Every switch arrival in the raw log

A frame supplies its queue state, the driver supplies the states either
side of its decision. A one-queue node cannot compare two uplinks. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {frames : List (Frame Rows)} {body : Body Rows} {i : Nat}
    {v : Visit H M Rust} {n : image.NodeDescriptor} {x z : Rust}

theorem same_start (takes : Into.Takes r.d)
    (one : StartsAt r.d r.x₀ r.log i x) (two : StartsAt r.d r.x₀ r.log i z) : x = z := by
  cases i with
  | zero => exact Eq.trans one (Eq.symm two)
  | succ i =>
    obtain ⟨u, _, _, at', take⟩ := one
    obtain ⟨u', _, _, at'', take'⟩ := two
    cases at'.symm.trans at''
    rw [takes] at take take'
    exact (Into.take take).1.trans (Into.take take').1.symm

def Targeted (r : Setting H M A Y) (v : Visit H M Rust) (n : image.NodeDescriptor) : Prop :=
  scalar.dispatch_target r.d.nodes v.parent = ok (.Ok (n, .SwitchRemoteArrival))

/-- All indices, including a single directly connected output. -/
def Logged (r : Setting H M A Y) (plan : spray.SprayImage) (frames : List (Frame Rows)) : Prop :=
  ∀ i v x n, r.log[i]? = some v → StartsAt r.d r.x₀ r.log i x → Targeted r v n →
    Point r.net plan n ∧
    ∃ s e w input res, Incoming r x s n v.parent (r.c.marks v.parent) e ∧
      frames[i]? = some ⟨⟨n.id.val, .switch, n.state_slot.val⟩, project r.c.marks v.parent, input, res⟩ ∧
      input = s.localState ⟨n.id.val, .switch, n.state_slot.val⟩ ∧
      scalar.adaptive.TransitionState.adaptive_choice x n v.parent.payload = ok (.Ok (), w) ∧
      memories v.shown = memories w ∧
      DecisionAt x w e.descriptor (input.privateState.rest.queues.length ≠ 1 →
        AtOutput r.net x w n plan e.descriptor input (r.values.slot v.parent))

private theorem frame_target {f : Frame Rows}
    (across : Through (Across r.image body r.shape r.d.cut) before frames after)
    (at' : frames[i]? = some f) : f.node ∈ r.image.nodes ∧ f.parent.target = f.node.id := by
  induction across generalizing i with
  | done => simp at at'
  | next first _ ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      exact ⟨first.step.2.2.1.1, first.step.2.2.1.2.1⟩
    | succ => exact ih at'

theorem Targeted.kind (target : Targeted r v n) : n.kind = .Switch ∧ v.parent.kind = .RemoteArrival := by
  have branch := (dispatch_target target).2.2.2
  constructor
  · cases k : n.kind <;> simp [descriptor, role, k, handler] at branch ⊢
  · have eq := congrArg Prod.snd branch
    revert eq
    cases v.parent.kind <;> intro eq <;> first | rfl | cases eq

theorem logged (net : Network r plan)
    (exec : Execution r.c r.d r.image body r.shape q before r.x₀ y last final r.log frames after)
    (across : Through (Across r.image body r.shape r.d.cut) before frames after)
    (charged : ∀ f ∈ frames, OnSwitch BalancedPorts f.node f.input) : Logged r plan frames := by
  intro i v x n at' start target
  obtain ⟨switch, remote⟩ := target.kind
  obtain ⟨raw, owner, _⟩ := dispatch_target target
  have seen : descriptor n ∈ r.image.nodes := by rw [← net.machine.nodes]; exact List.mem_map_of_mem raw
  have member : n ∈ r.net.nodes.val := by
    rw [← net.switching.nodes] at seen
    obtain ⟨_, here, matched⟩ := List.mem_map.mp seen
    exact descriptor_injective matched ▸ here
  have point := net.prepared.point net.checked member switch
  have pairs := congrArg (·[i]?) exec.batches
  simp only [List.getElem?_map, at', Option.map_some] at pairs
  obtain ⟨f, there, _⟩ := Option.map_eq_some_iff.mp pairs.symm
  obtain ⟨m, hit⟩ := frame_target across there
  obtain ⟨v', x', s, row, parent, initial, sync, pending, state,
    ⟨n', h, old, sel, run⟩, lookup, _⟩ := indexed exec net.machine.takes there
  cases row.symm.trans at'
  cases same_start net.machine.takes initial start
  unfold Targeted at target
  cases Completion.same (sel.symm.trans target)
  have same : descriptor n = f.node := List.inj_on_of_nodup_map net.machine.ids seen m
    (owner.trans ((congrArg Event.target parent).trans hit))
  obtain ⟨node, event, input, res⟩ := f
  simp only [descriptor, switch, role] at same
  subst node
  change project r.c.marks v.parent = event at parent
  subst event
  have charges : BalancedPorts input := charged _ (List.mem_of_getElem? there)
  change wire v.parent (r.c.marks v.parent) ∈ s.pending at pending
  have during : r.During x s := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨_, e, _, stored, _⟩ := content_stored during pending (.inl (congrArg EventProof.kind remote))
  have incoming : Incoming r x s n v.parent (r.c.marks v.parent) e :=
    ⟨sync, pending, remote, UScalar.eq_of_val_eq owner, stored⟩
  obtain ⟨swift, ops⟩ := net.ops
  obtain ⟨w, blank, choose, call, kept⟩ := split_call switch ops run
  refine ⟨point, s, e, w, input, res, incoming, there, state, choose, kept, ?_⟩
  have known : Given r.net ((factsOf e.descriptor).original r.net) ∨ r.fits ((factsOf e.descriptor).original r.net) :=
    (during.fits _ _ (SwitchArm.identity_of stored)).imp (·.2) id
  rw [net.fits] at known
  exact incoming.output net point (eligible net.woven net.checked.present net.checked.policy net.original known)
    lookup state charges choose call

end DispatchProof.OnSpec.Adaptive
