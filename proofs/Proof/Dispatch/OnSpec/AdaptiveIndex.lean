import Proof.Dispatch.OnSpec.AdaptiveOutput
import Proof.Dispatch.Determinism

/-! # Reading a multi-port admission in the execution that produced its frame -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {frames : List (Frame Rows)} {body : Body Rows}
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .switch}
    {res : TransitionResult Rows .switch}

theorem routed (net : Network r plan)
    (exec : Execution r.c r.d r.image body r.shape q before r.x₀ y last final r.log frames after)
    (charges : BalancedPorts input)
    (mem : (⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames)
    (member : ⟨id, .switch, slot⟩ ∈ r.image.nodes) (owns : id = a.target.val)
    (remote : a.kind = .RemoteArrival) (many : input.privateState.rest.queues.length ≠ 1) :
    RoutedAt r a mark input (r.values.slot a) := by
  obtain ⟨i, row⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨v, x, s, visit, parent, start, sync, pending, state, ⟨n, h, old, hit, run⟩, lookup, logged⟩ :=
    OnSpec.indexed exec net.machine.takes row
  have same : v.parent = a := (wire_injective parent).1
  rw [same] at hit run lookup logged
  obtain ⟨raw, target, _, branch⟩ := dispatch_target hit
  have seen : descriptor n ∈ r.image.nodes := by rw [← net.machine.nodes]; exact List.mem_map_of_mem raw
  have eq : descriptor n = ⟨id, .switch, slot⟩ :=
    List.inj_on_of_nodup_map net.machine.ids seen member (target.trans owns.symm)
  have switch : n.kind = .Switch := by cases k : n.kind <;> simp [descriptor, k, role] at eq ⊢
  have arrive : h = .SwitchRemoteArrival := by
    rw [eq, remote] at branch
    cases h <;> simp [handler, EventProof.kind] at branch ⊢
  subst h
  obtain ⟨swift, ops⟩ := net.ops
  obtain ⟨w, blank, choose, admitAt, kept⟩ := split_call switch ops run
  rw [← net.switching.nodes] at seen
  obtain ⟨m, given, matched⟩ := List.mem_map.mp seen
  have given : n ∈ r.net.nodes.val := descriptor_injective matched ▸ given
  have point := net.prepared.point net.checked given switch
  change input = s.localState ⟨id, .switch, slot⟩ at state
  have localState : input = s.localState ⟨n.id.val, .switch, n.state_slot.val⟩ := by
    simp only [descriptor, switch, role, NodeDescriptor.mk.injEq] at eq
    rw [eq.1, eq.2.2]; exact state
  change wire a mark ∈ s.pending at pending
  have during : r.During x s := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨time, d⟩, e, content, stored, desc⟩ := content_stored during pending (.inl (congrArg EventProof.kind remote))
  change e.descriptor = d at desc
  subst d
  have known : Given r.net ((factsOf e.descriptor).original r.net) ∨ r.fits ((factsOf e.descriptor).original r.net) :=
    (during.fits _ _ (SwitchArm.identity_of stored)).imp (·.2) (fun h => h)
  rw [net.fits] at known
  have valid := eligible net.woven net.checked.present net.checked.policy net.original known
  have owner : n.id = a.target := UScalar.eq_of_val_eq target
  have incoming : Incoming r x s n a mark e := ⟨sync, pending, remote, owner, stored⟩
  refine ⟨i, v, x, w, s, n, plan, time, e.descriptor, visit, same, logged,
    lookup.trans (Into.idle sync.valid.1), start, sync, pending, owner, switch,
    localState, net.checked.present, net.checked.policy, incoming.named, content, choose, ?_, kept⟩
  exact (incoming.output net point valid lookup localState charges choose admitAt).imp_right
    fun ⟨routed, port⟩ => ⟨routed, port many⟩

end DispatchProof.OnSpec.Adaptive
