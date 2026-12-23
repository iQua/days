import Proof.Local.SwitchState

/-! # The choice among waiting packets

DRR and WRR read the flow and the size of the packets that wait. Two lists of packets that differ only in
congestion bits give the same choice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

/-- The same packets, up to their congestion bits. -/
abbrev Nears (a b : List Packet) : Prop := List.Forall₂ Near a b

variable {s s' : Slice Packet} {v v' : alloc.vec.Vec Packet}

theorem near_len (h : Nears s.val s'.val) : Slice.len s' = Slice.len s :=
  UScalar.eq_of_val_eq (by simpa using h.length_eq.symm)

theorem near_empty (h : Nears s.val s'.val) : core.slice.Slice.is_empty s' = core.slice.Slice.is_empty s := by
  simp only [core.slice.Slice.is_empty, Slice.length, h.length_eq]

theorem near_get {a b : List Packet} (h : Nears a b) {i : Nat} {x y : Packet} (one : a[i]? = some x) (two : b[i]? = some y) : Near x y := by
  obtain ⟨i', e⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨j', f⟩ := List.getElem?_eq_some_iff.mp two
  exact e ▸ f ▸ h.get i' j'

theorem near_deref (h : Nears v.val v'.val) : Nears (alloc.vec.Vec.deref v).val (alloc.vec.Vec.deref v').val := by simpa [alloc.vec.Vec.deref] using h

@[agree] theorem near_index {i} (h : Nears s.val s'.val) : Agree Near (Slice.index_usize s i) (Slice.index_usize s' i) :=
  fun _ _ x y => near_get h (slice_get x) (slice_get y)

@[agree] theorem near_index_vec {i} (h : Nears v.val v'.val) : Agree Near (alloc.vec.Vec.index one v i) (alloc.vec.Vec.index one v' i) :=
  fun _ _ x y => near_get h (vec_get x) (vec_get y)

/-- A row pushed to a table that is outside the relation. -/
@[agree] theorem push_agree {α : Type} {v w : alloc.vec.Vec α} {a b : α} : Agree (fun _ _ => True) (alloc.vec.Vec.push v a) (alloc.vec.Vec.push w b) :=
  fun _ _ _ _ => trivial

@[agree] theorem near_push {a b : Packet} (h : Nears v.val v'.val) (near : Near a b) :
    Agree (fun x y => Nears x.val y.val) (alloc.vec.Vec.push v a) (alloc.vec.Vec.push v' b) := fun x y one two => by
  have grow : ∀ {v : alloc.vec.Vec Packet} {a x}, alloc.vec.Vec.push v a = ok x → x.val = v.val ++ [a] := fun {v a x} h => by
    unfold alloc.vec.Vec.push at h
    dsimp only at h
    split at h
    · cases same h; simp
    · simp at h
  show Nears x.val y.val
  rw [grow one, grow two]
  exact List.rel_append h (.cons near .nil)

open scalar.round_robin

@[agree] theorem head_agree {count k i} (h : Nears s.val s'.val) : Agree Eq (head_loop s count k i) (head_loop s' count k i) := by
  refine head_loop.fixpoint_induct s count k (fun f => ∀ i, Agree Eq (f i) (head_loop s' count k i)) Agree.loop₁ (fun f ih i => ?_) i
  rw [head_loop, near_len h]
  walk

@[agree] theorem refill_agree {v d node count k} (h : Nears s.val s'.val) : Agree Eq (refill_loop v d s node count k) (refill_loop v d s' node count k) := by
  refine refill_loop.fixpoint_induct v s node count (fun f => ∀ d k, Agree Eq (f d k) (refill_loop v d s' node count k)) Agree.loop₂ (fun f ih d k => ?_) d k
  rw [refill_loop]
  walk

@[agree] theorem drr_agree {current state node count steps} (h : Nears s.val s'.val) :
    Agree Eq (drr_loop current state s node count steps) (drr_loop current state s' node count steps) := by
  refine drr_loop.fixpoint_induct s node count (fun f => ∀ c t k, Agree Eq (f c t k) (drr_loop c t s' node count k)) Agree.loop₃ (fun f ih c t k => ?_) current state steps
  rw [drr_loop]
  walk

@[agree] theorem wrr_agree {v d count current} (h : Nears s.val s'.val) : Agree Eq (wrr_loop v d s count current) (wrr_loop v d s' count current) := by
  refine wrr_loop.fixpoint_induct v s count (fun f => ∀ d k, Agree Eq (f d k) (wrr_loop v d s' count k)) Agree.loop₂ (fun f ih d k => ?_) d current
  rw [wrr_loop]
  walk

@[agree] theorem select_agree {Fair : Type} {scheduler : model.SchedulerKind Fair} {node} (h : Nears s.val s'.val) :
    Agree Eq (scalar.scheduler_select_position scheduler s node) (scalar.scheduler_select_position scheduler s' node) := by
  unfold scalar.scheduler_select_position
  rw [near_empty h]
  walk

end LocalProof
