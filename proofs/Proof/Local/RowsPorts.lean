import Proof.Local.RowsForward

/-! # Queue controls and searches with SACK rows in flight

A control can carry both a reply table and auxiliary state. Returning a loan of the latter
preserves all the replies in the original control. -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (same)

variable {F : Rows} {H : Bool} {j : Nat}

section queue
variable {c : Option image.SwitchLinkControl} {q : image.SwitchQueueState}

@[agree] theorem port_credit : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => filterLink F j (b c)) ∧ ∀ a, SwitchArm.optionsOf (b a) = SwitchArm.optionsOf c)
    (image.SwitchLinkControl.credit_in_mut H c) (image.SwitchLinkControl.credit_in_mut H (filterLink F j c)) := by
  rintro x one -
  cases j <;> rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [image.SwitchLinkControl.credit_in_mut] at one ⊢ <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩)

@[agree] theorem port_pfc : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => filterLink F j (b c)) ∧ ∀ a, SwitchArm.optionsOf (b a) = SwitchArm.optionsOf c)
    (image.SwitchLinkControl.pfc_in_mut H c) (image.SwitchLinkControl.pfc_in_mut H (filterLink F j c)) := by
  rintro x one -
  cases j <;> rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;> simp only [image.SwitchLinkControl.pfc_in_mut] at one ⊢ <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩)

@[agree] theorem credit_in : Follow (Calls Eq) (image.SwitchLinkControl.credit_in H c) (image.SwitchLinkControl.credit_in H (filterLink F j c)) := by
  rintro x one -
  cases j <;> rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> exact ⟨_, one, rfl⟩

@[agree] theorem pfc_in : Follow (Calls Eq) (image.SwitchLinkControl.pfc_in H c) (image.SwitchLinkControl.pfc_in H (filterLink F j c)) := by
  rintro x one -
  cases j <;> rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> exact ⟨_, one, rfl⟩

@[agree] theorem pfc_state : Follow (Calls Eq) (image.SwitchQueueState.pfc_state q) (image.SwitchQueueState.pfc_state { q with pfc := filterLink F j q.pfc }) := pfc_in

@[agree] theorem trim_state : Follow (Calls Eq) (image.SwitchQueueState.trim_state q) (image.SwitchQueueState.trim_state { q with pfc := filterLink F j q.pfc }) := by
  rintro x one -
  cases j <;> rcases q with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩), _, _, _⟩ <;> exact ⟨_, one, rfl⟩

@[agree] theorem port_trim : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => filterLink F j (b c)) ∧ ∀ a, SwitchArm.optionsOf (b a) = SwitchArm.optionsOf c)
    (image.SwitchLinkControl.trim_mut c) (image.SwitchLinkControl.trim_mut (filterLink F j c)) := by
  rintro x one -
  cases j <;> rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> simp only [image.SwitchLinkControl.trim_mut] at one ⊢ <;> cases same one <;>
    exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩

@[agree] theorem int_state : Follow (Calls Eq) (image.SwitchQueueState.int_state q)
    (image.SwitchQueueState.int_state { q with pfc := filterLink F j q.pfc }) := by
  rintro x one -
  cases j <;> rcases q with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | _), _, _, _⟩ <;> exact ⟨_, one, rfl⟩

@[agree] theorem int_mut : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧
    y = (o, fun a => { b a with pfc := filterLink F j (b a).pfc }) ∧
    ∀ a, SwitchArm.optionsOf (b a).pfc = SwitchArm.optionsOf q.pfc)
    (image.SwitchQueueState.int_state_mut q) (image.SwitchQueueState.int_state_mut { q with pfc := filterLink F j q.pfc }) := by
  rintro x one -
  cases j <;> rcases q with ⟨_, _, _, _, _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _ | _, _⟩), _, _, _⟩ <;>
    simp only [image.SwitchQueueState.int_state_mut] at one ⊢ <;> cases same one <;>
    exact ⟨_, rfl, _, _, rfl, rfl, fun _ => rfl⟩

end queue

section search
variable {v v' : alloc.vec.Vec image.SwitchQueueState}

theorem slice (Q : FilterQueues F v v') : Slice.len (alloc.vec.Vec.deref v') = Slice.len (alloc.vec.Vec.deref v) := by
  have := congrArg List.length Q.rows
  exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using this)

theorem port_at (Q : FilterQueues F v v') (i : Usize) : Follow (Calls fun q y => y = { q with pfc := filterLink F i.val q.pfc })
    (Slice.index_usize (alloc.vec.Vec.deref v) i) (Slice.index_usize (alloc.vec.Vec.deref v') i) := by
  rintro q x -
  have here := slice_get x
  have here' := atQueue Q (show v.val[i.val]? = some q by simpa [alloc.vec.Vec.deref, Slice.from_val] using here)
  refine ⟨_, ?_, rfl⟩
  have : (alloc.vec.Vec.deref v').val[i.val]? = some { q with pfc := filterLink F i.val q.pfc } := by simpa [alloc.vec.Vec.deref, Slice.from_val] using here'
  unfold Slice.index_usize
  generalize alloc.vec.Vec.deref v' = w at this ⊢
  have : w[i]? = _ := this
  rw [this]

@[agree] theorem egress {link : event.LinkId} (Q : FilterQueues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.egress_slot_loop (alloc.vec.Vec.deref v) link i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i) := by
  refine scalar.egress_slot_loop.fixpoint_induct (alloc.vec.Vec.deref v) link (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.egress_slot_loop, slice Q]
  have step := port_at Q
  walk

@[agree] theorem port (Q : FilterQueues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.port_slot_loop (alloc.vec.Vec.deref v) i) (scalar.port_slot_loop (alloc.vec.Vec.deref v') i) := by
  refine scalar.port_slot_loop.fixpoint_induct (alloc.vec.Vec.deref v) (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.port_slot_loop (alloc.vec.Vec.deref v') i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.port_slot_loop, slice Q]
  have step := port_at Q
  walk

@[agree] theorem serving {p : event.PayloadId} (Q : FilterQueues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v) p i) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v') p i) := by
  refine scalar.switch.serving_queue_loop.fixpoint_induct (alloc.vec.Vec.deref v) p (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v') p i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.switch.serving_queue_loop, slice Q]
  have step := port_at Q
  walk

end search

end LocalProof.Rows
