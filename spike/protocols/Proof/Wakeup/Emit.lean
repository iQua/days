import Proof.Wakeup.Replay

namespace WakeupProof

open Aeneas Aeneas.Std Result RustWakeup RustWakeup.image RustWakeup.scalar RustWakeup.event

abbrev Children := alloc.vec.Vec Event

variable (s : TransitionState) (n : NodeDescriptor) (parent : Event) (before : Children)

def proposal (payload : U64) : ChildEmission :=
  ⟨n.id, .TxReady, payload, parent.key.time_ns⟩

def readyChild (payload seq : U64) : Event :=
  ⟨⟨parent.key.time_ns, 2#u16, n.id, seq⟩, n.id, .TxReady, payload⟩

theorem later (payload seq : U64) (phase : parent.key.phase.val < 2) :
    core.cmp.PartialOrd.le.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey
      (readyChild n parent payload seq).key parent.key = ok false := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp,
    EventKey.Insts.CoreCmpOrd.cmp, lift, bind_ok, bind_tc_ok, readyChild,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU16.cmp,
    Nat.compare_eq_eq.mpr (rfl : parent.key.time_ns.val = parent.key.time_ns.val),
    Nat.compare_eq_gt.mpr (show parent.key.phase.val < (2#u16).val from phase)]
  rfl

theorem append_ready (payload seq : U64) (phase : parent.key.phase.val < 2)
    (capacity : before.val.length < Usize.max) :
    ∃ out, TransitionState.insert_child parent (readyChild n parent payload seq) before = ok (.Ok (), out) ∧
      out.val = before.val ++ [readyChild n parent payload seq] := by
  obtain ⟨out, push, val⟩ := Protocols.success
    (alloc.vec.Vec.push_spec before (readyChild n parent payload seq) capacity)
  exact ⟨out, by simp only [TransitionState.insert_child, later n parent payload seq phase,
    bind_ok, Bool.false_eq_true, ite_false, push], val⟩

theorem emit_ready (payload : U64) (h : HostState) (i : Usize)
    (slot : s.local_state_slot n = ok (.Ok i))
    (present : (View.hosts s.hosts)[i.val]? = some h)
    (phase : parent.key.phase.val < 2)
    (capacity : before.val.length < Usize.max)
    (cursor : h.next_origin_seq.val < U64.max) :
    ∃ (next : U64) (out : Children), next.val = h.next_origin_seq.val + 1 ∧
      s.emit_from_host n parent (proposal n parent payload) before =
        ok (.Ok (), replace s i {h with next_origin_seq := next}, out) ∧
      out.val = before.val ++ [readyChild n parent payload h.next_origin_seq] := by
  obtain ⟨back, read, put⟩ := borrow s n i h slot present
  obtain ⟨out, ins, val⟩ := append_ready n parent before payload h.next_origin_seq phase capacity
  have check := U64.checked_add_bv_spec h.next_origin_seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at check
  cases add : U64.checked_add h.next_origin_seq 1#u64 <;> rw [add] at check
  · omega
  rename_i next
  refine ⟨next, out, by omega, ?_, val⟩
  unfold readyChild at ins
  simp only [TransitionState.emit_from_host, read, bind_ok,
    RustWakeup.core.result.Result.Insts.CoreOpsTry.RustWakeup.branch,
    core.result.Result.Insts.CoreOpsTry.branch, lift, add, core.option.Option.ok_or,
    proposal, event_phase, ins, put, Aeneas.Std.uncurry]

theorem emit_overflow (e : ChildEmission) (h : HostState) (back : Store)
    (read : s.host_state_mut n = ok (.Ok h, back)) (limit : h.next_origin_seq.val = U64.max) :
    s.emit_from_host n parent e before =
      ok (.Err (.OriginSequenceOverflow n.id), back (.Ok h), before) := by
  have check := U64.checked_add_bv_spec h.next_origin_seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at check
  cases add : U64.checked_add h.next_origin_seq 1#u64 <;> rw [add] at check
  · simp [TransitionState.emit_from_host, read, lift, add,
      RustWakeup.core.result.Result.Insts.CoreOpsTry.RustWakeup.branch,
      core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · omega

end WakeupProof
