import Proof.Local.State
import Proof.Dispatch.Library

/-! # The end of a transmission at a host

`host_tx_complete` at LP `n`: the call on the worker's state does what the serial call does. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-! ## Reading the packets of a queue -/

theorem member_slice {α : Type} {part : Slice α} {i p} (read : Slice.index_usize part i = ok p) : p ∈ part.val := by
  unfold Slice.index_usize at read
  split at read
  · simp at read
  · next h => cases same read; exact List.mem_of_getElem? h

theorem member_slices {q : Library.Ids} {left right p} (cut : Library.queueOps.slices q = ok (left, right))
    (mem : p ∈ left.val ++ right.val) : p ∈ q.contents := by
  change alloc.collections.vec_deque.VecDeque.as_slices q = _ at cut
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  · cases same cut; simpa [Slice.from_val] using mem
  · simp at cut

theorem member_head {q : Library.Ids} {p} (read : Library.queueOps.head q = ok (some p)) : p ∈ q.contents := by
  cases h : q.contents.head? <;>
    simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
      alloc.collections.vec_deque.VecDeque.front, core.option.OptionShared0T.copied, h] at read
  subst read; exact List.mem_of_mem_head? h

abbrev Fetch := core.result.Result Usize scalar.ExecutionError

/-- The scan for the first packet of a class that is not paused. -/
@[agree] theorem scan_slice_agree {T : Type} {F : core.ops.function.Fn T event.PayloadId Fetch} {c c' : T} {part base paused i}
    (same : ∀ p ∈ part.val, Agree (Both Eq) (F.call c p) (F.call c' p)) :
    Agree (Both Eq) (scalar.pfc.scan_slice_loop F part base paused c i) (scalar.pfc.scan_slice_loop F part base paused c' i) := by
  refine scalar.pfc.scan_slice_loop.fixpoint_induct F part base paused c (fun f => ∀ i, Agree (Both Eq) (f i) _) Agree.loop₁ (fun f ih i => ?_) i
  rw [scalar.pfc.scan_slice_loop]
  walk; exact member_slice ‹_›

@[agree] theorem scan_agree {T : Type} {F : core.ops.function.Fn T event.PayloadId Fetch} {c c' : T} {left right paused}
    (same : ∀ p ∈ left.val ++ right.val, Agree (Both Eq) (F.call c p) (F.call c' p)) :
    Agree (Both Eq) (scalar.pfc.scan F left right paused c) (scalar.pfc.scan F left right paused c') := by
  unfold scalar.pfc.scan scalar.pfc.scan_slice
  walk <;> simp_all

variable {F : core.ops.function.Fn (packet_store.PacketStore scalar.ResidentPacket) event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
  {C : Type} {G : core.ops.function.Fn C (event.FlowId × image.PacketKind) Fetch} {q : Library.Ids} {t t' : packet_store.PacketStore scalar.ResidentPacket}

@[agree] theorem first_agree {sets c} (same : ∀ p ∈ q.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Both Eq) (scalar.pfc.host.first Library.queueOps
      alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G q sets t c)
      (scalar.pfc.host.first Library.queueOps
      alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G q sets t' c) := by
  unfold scalar.pfc.host.first
  walk; exact member_slices ‹_› ‹_›

@[agree] theorem credit_head_agree {credit} (same : ∀ p ∈ q.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Both Eq) (scalar.pfc.host.credit_head Library.queueOps F q credit t) (scalar.pfc.host.credit_head Library.queueOps F q credit t') := by
  unfold scalar.pfc.host.credit_head
  walk; exact member_head ‹_›

@[agree] theorem complete_agree {parent busy pending departed control} {c : C} (same : ∀ p ∈ q.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Step fun a b x y => a = b ∧ x = y) (scalar.pfc.host.complete Library.queueOps
      alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G parent q busy pending departed control t c)
      (scalar.pfc.host.complete Library.queueOps
      alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G parent q busy pending departed control t' c) := by
  unfold scalar.pfc.host.complete
  walk

/-! ## The handler -/

@[agree] theorem host_tx_complete_agree {HPCC S : Bool} {parent children} (T : Twin n A o g l) (over : A.ends parent.payload.val) (first : l.packets = o.2.packets) (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.host_tx_complete HPCC S g n parent children)
      (scalar.host.TransitionState.host_tx_complete HPCC S l n parent children) := by
  unfold scalar.host.TransitionState.host_tx_complete
  walk

section
variable {HPCC S : Bool} {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- **A completion at host `n` does the same on the state of its worker**: the same events, the same
    records, and the worker's state is still the part of the serial state. -/
theorem host_tx_complete_same (P : Part n g l) (on : S = g.spray.isSome)
    (serial : scalar.host.TransitionState.host_tx_complete HPCC S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_tx_complete HPCC S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (.finishes parent.payload) (g, l) g' l' :=
  (host_tx_complete_agree (P.twin (.finishes _) fun _ h => h.elim) rfl rfl on _ _ serial local' _ _ rfl rfl).symm

/-- **A completion at another host keeps the part of `n`.** -/
theorem host_tx_complete_elsewhere (P : Part n g l) (Q : Part m g k) (on : S = g.spray.isSome) (apart : Apart m n)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (serial : scalar.host.TransitionState.host_tx_complete HPCC S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_tx_complete HPCC S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (host_tx_complete_same Q on serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

end

end LocalProof
