import Proof.Local.State
import Proof.Dispatch.Library

/-! # The end of a transmission at a host

`host_tx_complete` at LP `n`: the call on the worker's state does what the serial call does. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets saved)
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

/-- The packet that a search returns is one of `ps`. -/
def Names (ps : List event.PayloadId) (r : Option (Usize × event.PayloadId)) : Prop := ∀ i p, r = some (i, p) → p ∈ ps

theorem Names.one {ps i p} (h : p ∈ ps) : Names ps (some (i, p)) := fun _ _ e => (Prod.mk.inj (Option.some.inj e)).2 ▸ h
theorem Names.none {ps} : Names ps none := nofun

/-- The scan for the first packet of a class that is not paused. -/
@[agree] theorem scan_slice_agree {T : Type} {F : core.ops.function.Fn T event.PayloadId Fetch} {c c' : T} {part base paused i}
    (same : ∀ p ∈ part.val, Agree (Both Eq) (F.call c p) (F.call c' p)) :
    Agree (Both fun a b => a = b ∧ Names part.val b.1) (scalar.pfc.scan_slice_loop F part base paused c i) (scalar.pfc.scan_slice_loop F part base paused c' i) := by
  refine scalar.pfc.scan_slice_loop.fixpoint_induct F part base paused c (fun f => ∀ i, Agree (Both fun a b => a = b ∧ Names part.val b.1) (f i) _) Agree.loop₁ (fun f ih i => ?_) i
  rw [scalar.pfc.scan_slice_loop]
  walk <;> first | exact member_slice ‹_› | exact .one (member_slice ‹_›) | exact .none

@[agree] theorem scan_agree {T : Type} {F : core.ops.function.Fn T event.PayloadId Fetch} {c c' : T} {left right paused}
    (same : ∀ p ∈ left.val ++ right.val, Agree (Both Eq) (F.call c p) (F.call c' p)) :
    Agree (Both fun a b => a = b ∧ Names (left.val ++ right.val) b.1) (scalar.pfc.scan F left right paused c) (scalar.pfc.scan F left right paused c') := by
  unfold scalar.pfc.scan scalar.pfc.scan_slice
  walk <;> first
    | exact List.mem_append_left _ ‹_›
    | exact List.mem_append_right _ ‹_›
    | exact fun i p h => List.mem_append_left _ (‹Names left.val _› i p h)
    | exact fun i p h => List.mem_append_right _ (‹Names right.val _› i p h)

theorem named_at {left right : Slice event.PayloadId} {i p} (read : scalar.pfc.at event.PayloadId.Insts.CoreMarkerCopy left right i = ok p) : p ∈ left.val ++ right.val := by
  unfold scalar.pfc.at at read
  dsimp only at read
  split at read
  · exact List.mem_append_left _ (member_slice read)
  · obtain ⟨_, _, read⟩ := bound read; exact List.mem_append_right _ (member_slice read)

/-! ## What the card sends next

The card reads the packets of its queue. The other things that it reads are parts of the host, and both engines have the same host. -/

section card
variable {T C : Type} {F : core.ops.function.Fn T event.PayloadId (core.result.Result Packet scalar.ExecutionError)} {G : core.ops.function.Fn C (event.FlowId × image.PacketKind) Fetch}
  {t t' : T} {c : C} {left right : Slice event.PayloadId} {q : Library.Ids}

/-- The packet that the card takes from its queue is one of `ps`. -/
def Queued (ps : List event.PayloadId) (r : Option scalar.card.Choice) : Prop := ∀ i p, r = some (.Queue i p) → p ∈ ps

theorem Queued.one {ps i p} (h : p ∈ ps) : Queued ps (some (.Queue i p)) := fun _ _ e => (scalar.card.Choice.Queue.inj (Option.some.inj e)).2 ▸ h
theorem Queued.none {ps} : Queued ps none := nofun
theorem Queued.sender {ps i k} : Queued ps (some (.Sender i k)) := nofun

theorem first_named {r} (run : scalar.card.first_packet left right = ok r) : Names (left.val ++ right.val) r := by
  have : Agree (fun a _ => Names (left.val ++ right.val) a) (scalar.card.first_packet left right) (scalar.card.first_packet left right) := by
    unfold scalar.card.first_packet
    walk <;> first | exact .one (named_at ‹_›) | exact .none
  exact this _ _ run run

@[agree] theorem card_head_agree {link} (same : ∀ p ∈ left.val ++ right.val, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Both fun a b => a = b ∧ Names (left.val ++ right.val) b) (scalar.card.head F G (left, right) link t c) (scalar.card.head F G (left, right) link t' c) := by
  unfold scalar.card.head
  walk; exact first_named ‹_›

theorem queued_named {r x} (run : scalar.card.queued r = ok x) {ps} (named : Names ps r) : Queued ps x := by
  unfold scalar.card.queued at run
  rcases r with _ | ⟨i, p⟩ <;> cases same run
  · exact .none
  · rintro _ _ ⟨⟩; exact named _ _ rfl

@[agree] theorem choose_agree {link} (same : ∀ p ∈ left.val ++ right.val, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Both fun a b => a = b ∧ Queued (left.val ++ right.val) b) (scalar.card.choose F G (left, right) link t c) (scalar.card.choose F G (left, right) link t' c) := by
  unfold scalar.card.choose
  walk <;> first
    | exact queued_named ‹_› (first_named ‹_›)
    | exact queued_named ‹_› ‹_›
    | exact ‹Names _ _› _ _ rfl
    | exact .one (‹Names _ _› _ _ rfl)
    | exact .none
    | exact .sender

@[agree] theorem sends_agree {at' : event.NodeId} {s : image.HostState} (same : ∀ p ∈ s.queue.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Both fun a b => a = b ∧ Queued s.queue.contents b) (scalar.card.sends F G at' s t c) (scalar.card.sends F G at' s t' c) := by
  unfold scalar.card.sends
  walk <;> first
    | exact .none
    | exact fun i p h => member_slices ‹_› (‹Queued _ _› i p h)
    | exact member_slices ‹_› ‹_›
    | exact member_slices ‹_› (‹Queued _ _› _ _ rfl)

/-- **The card asks for a transmission in both engines, or in neither.** -/
@[agree] theorem ask_agree {at' : event.NodeId} {s : image.HostState} (same : ∀ p ∈ s.queue.contents, Agree (Both Eq) (F.call t p) (F.call t' p)) :
    Agree (Step fun a b x y => a = b ∧ ∃ w, x = { s with tx_ready_pending := w } ∧ y = { s with tx_ready_pending := w })
      (scalar.card.ask F G at' s t c) (scalar.card.ask F G at' s t' c) := by
  unfold scalar.card.ask
  walk

end card

/-- After an event that may let a sender go on, the host asks its card. -/
@[agree] theorem ask_card_agree {parent children} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2) (scalar.host.TransitionState.ask_card g n parent children) (scalar.host.TransitionState.ask_card l n parent children) := by
  unfold scalar.host.TransitionState.ask_card
  walk

/-! ## The handler -/

@[agree] theorem host_tx_complete_agree {S : Bool} {parent children} (T : Twin n A o g l) (over : A.ends parent.payload.val) (first : l.packets = o.2.packets) (on : S = o.1.spray.isSome)
    (single : saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.TransitionState.host_tx_complete S g n parent children)
      (scalar.host.TransitionState.host_tx_complete S l n parent children) := by
  unfold scalar.host.TransitionState.host_tx_complete
  walk
  exact single ‹_›

section
variable {S : Bool} {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {m : Node} {g' l' k k' : State}

/-- **A completion at host `n` does the same on the state of its worker**: the same events, the same
    records, and the worker's state is still the part of the serial state. `single`: a packet with a saved length has one transmission. -/
theorem host_tx_complete_same (P : Part n g l) (on : S = g.spray.isSome)
    (single : saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1)
    (serial : scalar.host.TransitionState.host_tx_complete S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_tx_complete S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (.finishes parent.payload) (g, l) g' l' :=
  (host_tx_complete_agree (P.twin (.finishes _) fun _ h => h.elim) rfl rfl on single _ _ serial local' _ _ rfl rfl).symm

/-- **A completion at another host keeps the part of `n`.** -/
theorem host_tx_complete_elsewhere (P : Part n g l) (Q : Part m g k) (on : S = g.spray.isSome) (apart : Apart m n)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (single : ∀ p, saved g.packets p ≠ 0#u32 → sent (packets g p) = 1)
    (serial : scalar.host.TransitionState.host_tx_complete S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_tx_complete S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (host_tx_complete_same Q on (single _) serial local').2.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) single

end

end LocalProof
