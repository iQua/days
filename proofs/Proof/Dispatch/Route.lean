import Proof.Dispatch.Completion

/-! # An accepted route visits every LP once

`validate::route::check` (`executor/src/validate/route.rs`) accepts a route
only if its links lead from start to terminal and no physical node repeats.
`distinct` proves the consequence that `Course.lean` needs: the LPs that the
route passes are all different. -/

namespace DispatchProof.Route

open Aeneas Aeneas.Std Result RustTime Completion

variable {links : Slice image.LinkDescriptor} {nodes : Slice image.NodeDescriptor}
  {switches : Slice image.SwitchState} {path : Slice event.LinkId}
  {start terminal : event.NodeId}

/-- The LP where a link starts, as the table gives it. -/
def sourceOf (links : Slice image.LinkDescriptor) (id : event.LinkId) : event.NodeId :=
  (links.val[id.val]?.map (·.source)).getD 0#u64

/-- The LPs of a route: the source of each link, then the terminal. -/
def lps (links : Slice image.LinkDescriptor) (path : List event.LinkId) (terminal : event.NodeId) :
    List event.NodeId := path.map (sourceOf links) ++ [terminal]

/-- The physical node of an LP. -/
abbrev Place (nodes : Slice image.NodeDescriptor) (switches : Slice image.SwitchState)
    (id : event.NodeId) (p : validate.PhysicalLocation) : Prop :=
  validate.route.location nodes switches id = ok p

theorem slice_at {α : Type} {s : Slice α} {i : Usize} {a : α}
    (run : Slice.index_usize s i = ok a) : s.val[i.val]? = some a := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i x found
    cases same run
    simpa using found

theorem expected {α : Type} {o : Option α} {message : Str} {a : α}
    (run : core.option.Option.expect o message = ok a) : o = some a := by
  cases o with
  | none => simp [core.option.Option.expect] at run
  | some x => simp [core.option.Option.expect] at run; rw [run]

theorem same_node {a b : event.NodeId}
    (run : core.cmp.PartialEq.ne.trait_default event.NodeId.Insts.CoreCmpPartialEqNodeId a b =
      ok false) : a = b := by
  simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.NodeId.Insts.CoreCmpPartialEqNodeId, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    core.cmp.impls.PartialEqU64.eq] using run

deriving instance DecidableEq for validate.PhysicalLocation

theorem places_equal (a b : validate.PhysicalLocation) :
    validate.PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [validate.PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation.eq,
      validate.PhysicalLocation.read_discriminant, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
      core.cmp.impls.PartialEqU64.eq, lift]

theorem places_differ (a b : validate.PhysicalLocation) :
    core.cmp.PartialEq.ne.trait_default
      validate.PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    validate.PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation, places_equal]

theorem link_at {id : event.LinkId} {found : image.LinkDescriptor}
    (run : validate.route.link_at links id = ok (some found)) :
    sourceOf links id = found.source := by
  unfold validate.route.link_at at run
  simp only [lift, bind_ok] at run
  split at run
  · rename_i index
    split at run
    · obtain ⟨d, read, run⟩ := bound run
      obtain ⟨b, _, run⟩ := bound run
      split at run
      · cases same run
        have at' := slice_at read
        have value : (UScalar.cast .Usize id).val = id.val := by
          have := congrArg UScalar.val index; simpa using this
        rw [value] at at'
        simp [sourceOf, at']
      · simp at run
    · simp at run
  · simp at run

theorem seen_from (left : Nat) : ∀ {visited : Slice validate.PhysicalLocation}
    {place : validate.PhysicalLocation} {index last : Usize}, visited.val.length - index.val = left →
    validate.route.seen_loop visited place index = ok last → visited.val.length ≤ last.val →
    place ∉ visited.val.drop index.val := by
  induction left with
  | zero =>
    intro visited place index last gap _ _
    rw [List.drop_eq_nil_of_le (by omega)]; exact List.not_mem_nil
  | succ left ih =>
    intro visited place index last gap run out
    rw [validate.route.seen_loop] at run
    have inside : index.val < visited.val.length := by omega
    have here : index < visited.len := by simpa [UScalar.lt_equiv] using inside
    simp only [here, ite_true] at run
    obtain ⟨x, read, run⟩ := bound run
    rw [places_differ, bind_ok] at run
    by_cases eq : x = place
    · simp [eq] at run
      subst run; omega
    · simp [eq] at run
      obtain ⟨next, add, run⟩ := bound run
      have value : next.val = index.val + 1 := by
        obtain ⟨j, add', eq'⟩ := StoreProof.succ_usize index (by scalar_tac)
        cases same (add.symm.trans add'); exact eq'
      have later := ih (by omega) run out
      rw [value] at later
      rw [List.drop_eq_getElem_cons inside, List.mem_cons, not_or]
      have at' := slice_at read
      rw [List.getElem?_eq_getElem inside] at at'
      exact ⟨fun hit => eq ((Option.some.inj at').symm.trans hit.symm), later⟩

theorem seen {visited : Slice validate.PhysicalLocation} {place : validate.PhysicalLocation}
    (run : validate.route.seen visited place = ok false) : place ∉ visited.val := by
  unfold validate.route.seen at run
  obtain ⟨last, loop, run⟩ := bound run
  have out : visited.val.length ≤ last.val := by
    have := same run; simpa [UScalar.lt_equiv] using this
  simpa using seen_from _ (index := 0#usize) rfl loop out

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {a : α}
    (run : alloc.vec.Vec.push v a = ok w) : w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

theorem next_step {step next : Usize} (run : step + 1#usize = ok next) : next.val = step.val + 1 := by
  by_cases room : step.val + 1 ≤ Usize.max
  · obtain ⟨j, add, eq⟩ := StoreProof.succ_usize step room
    cases same (run.symm.trans add); exact eq
  · have := UScalar.add_equiv step 1#usize
    simp only [run] at this
    exact this.2.1

theorem direct {step : Usize} {target : event.NodeId}
    (run : validate.route.direct_target links path step terminal = ok target) :
    (lps links (path.val.drop (step.val + 1)) terminal).head? = some target := by
  unfold validate.route.direct_target at run
  obtain ⟨next, add, run⟩ := bound run
  have value := next_step add
  dsimp only at run
  split at run
  · rename_i inside
    have inside : step.val + 1 < path.val.length := by
      simpa [UScalar.lt_equiv, value] using inside
    obtain ⟨id, read, run⟩ := bound run
    obtain ⟨o, look, run⟩ := bound run
    obtain ⟨d, got, run⟩ := bound run
    cases same run
    obtain rfl := expected got
    have at' := slice_at read
    rw [value, List.getElem?_eq_getElem inside] at at'
    rw [List.drop_eq_getElem_cons inside, Option.some.inj at']
    simp [lps, link_at look]
  · rename_i outside
    have outside : path.val.length ≤ step.val + 1 := by
      simpa [UScalar.lt_equiv, value] using outside
    cases same run
    simp [lps, List.drop_eq_nil_of_le outside]

/-- One accepted step. -/
theorem hop {step : Usize} {source target : event.NodeId}
    {visited : Slice validate.PhysicalLocation} {place : validate.PhysicalLocation}
    (run : validate.route.hop links nodes switches path step source terminal visited =
      ok (.Ok (place, target))) :
    path.val[step.val]?.map (sourceOf links) = some source ∧
      (lps links (path.val.drop (step.val + 1)) terminal).head? = some target ∧
      Place nodes switches target place ∧ place ∉ visited.val := by
  unfold validate.route.hop at run
  obtain ⟨id, read, run⟩ := bound run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨link, got, run⟩ := bound run
  rw [expected got] at look
  obtain ⟨b, differs, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  have from' := same_node differs
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨next, add, run⟩ := bound run
  obtain ⟨aim, leads, run⟩ := bound run
  obtain ⟨spot, lies, run⟩ := bound run
  have head := direct leads
  have here : path.val[step.val]?.map (sourceOf links) = some source := by
    rw [slice_at read]; simp [link_at look, from']
  by_cases last : next = path.len
  · simp only [last, ite_true] at run
    obtain ⟨b, ends, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, visits, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    have final : target = terminal := by
      have size : path.val.length = step.val + 1 := by
        have := next_step add; rw [last] at this; simpa using this
      have := head
      rw [List.drop_eq_nil_of_le size.le] at this
      simpa [lps] using this.symm
    exact ⟨here, head, by rw [Place, final, ← same_node ends]; exact lies, seen visits⟩
  · simp only [last, ite_false] at run
    obtain ⟨other, stands, run⟩ := bound run
    rw [places_differ, bind_ok] at run
    by_cases eq : spot = other
    · subst eq
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at run
      obtain ⟨b, visits, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      simp only [ite_true] at run
      cases same run
      exact ⟨here, head, stands, seen visits⟩
    · simp [eq] at run

/-- The rest of an accepted route: its LPs lie at places that are new and
    different. -/
theorem walk (left : Nat) : ∀ {visited : alloc.vec.Vec validate.PhysicalLocation}
    {source : event.NodeId} {step last : Usize}, path.val.length - step.val = left →
    step.val ≤ path.val.length → (step.val = path.val.length → source = terminal) →
    validate.route.check_loop1 links nodes switches path terminal visited source step =
      ok (none, last) →
    ∃ tail places, lps links (path.val.drop step.val) terminal = source :: tail ∧
      List.Forall₂ (Place nodes switches) tail places ∧ places.Nodup ∧
      ∀ p ∈ places, p ∉ visited.val := by
  induction left with
  | zero =>
    intro visited source step last gap le ends _
    have done : step.val = path.val.length := by omega
    refine ⟨[], [], ?_, .nil, List.nodup_nil, by simp⟩
    rw [List.drop_eq_nil_of_le done.ge, ends done]; rfl
  | succ left ih =>
    intro visited source step last gap le _ run
    have inside : step.val < path.val.length := by omega
    rw [validate.route.check_loop1] at run
    have here : step < path.len := by simpa [UScalar.lt_equiv] using inside
    simp only [here, ite_true] at run
    obtain ⟨r, moved, run⟩ := bound run
    cases r with
    | Err rule => simp at run
    | Ok pair =>
    obtain ⟨place, target⟩ := pair
    obtain ⟨leaves, head, stands, new⟩ := hop moved
    obtain ⟨visited', push, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    have grown : visited'.val = visited.val ++ [place] := pushed push
    have ends : next.val = path.val.length → target = terminal := by
      intro all
      rw [← value, List.drop_eq_nil_of_le all.ge] at head
      simpa [lps] using head.symm
    obtain ⟨tail, places, eq, lie, nodup, fresh⟩ := ih (by omega) (by omega) ends run
    rw [grown] at fresh
    refine ⟨target :: tail, place :: places, ?_, .cons stands lie, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons inside]
      rw [List.getElem?_eq_getElem inside] at leaves
      rw [value] at eq
      have : sourceOf links path.val[step.val] = source := Option.some.inj leaves
      change sourceOf links path.val[step.val] :: lps links (path.val.drop (step.val + 1)) terminal = _
      rw [this, eq]
    · exact List.nodup_cons.mpr ⟨fun again => fresh place again (by simp), nodup⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact fun old => new (by simpa [alloc.vec.Vec.deref] using old)
      · exact fun old => fresh p later (List.mem_append_left _ old)

/-- **The LPs of an accepted route are all different.** -/
theorem distinct (some' : path.val ≠ [])
    (run : validate.route.check links nodes switches path start terminal = ok (.Ok ())) :
    (lps links path.val terminal).head? = some start ∧ (lps links path.val terminal).Nodup := by
  unfold validate.route.check at run
  obtain ⟨known, _, run⟩ := bound run
  dsimp only at run
  split at run
  · simp at run
  obtain ⟨size, _, run⟩ := bound run
  obtain ⟨place, stands, run⟩ := bound run
  obtain ⟨visited, push, run⟩ := bound run
  obtain ⟨⟨broken, last⟩, loop, run⟩ := bound run
  cases broken with
  | some rule => simp at run
  | none =>
  have first : visited.val = [place] := by
    rw [pushed push]; simp [alloc.vec.Vec.with_capacity]
  have full : path.val.length ≠ 0 := fun none' => some' (List.length_eq_zero_iff.mp none')
  obtain ⟨tail, places, eq, lie, nodup, fresh⟩ :=
    walk _ (step := 0#usize) rfl (by simp) (fun none' => absurd (by simpa using none'.symm) full) loop
  have eq : lps links path.val terminal = start :: tail := by simpa using eq
  rw [eq]
  refine ⟨rfl, List.nodup_cons.mpr ⟨fun again => ?_, ?_⟩⟩
  · obtain ⟨i, bound, at'⟩ := List.mem_iff_getElem.mp again
    have placed := (List.forall₂_iff_get.mp lie).2 i bound ((List.Forall₂.length_eq lie) ▸ bound)
    simp only [List.get_eq_getElem, at'] at placed
    have hit : places[i]'((List.Forall₂.length_eq lie) ▸ bound) = place := same (placed.symm.trans stands)
    exact fresh place (hit ▸ List.getElem_mem _) (by rw [first]; simp)
  · rw [List.nodup_iff_injective_get] at nodup ⊢
    intro i j same'
    have lengths := List.Forall₂.length_eq lie
    have one := (List.forall₂_iff_get.mp lie).2 i i.2 (lengths ▸ i.2)
    have two := (List.forall₂_iff_get.mp lie).2 j j.2 (lengths ▸ j.2)
    have places' := same (one.symm.trans ((congrArg _ same').trans two))
    have := nodup places'
    exact Fin.ext (by simpa using this)

/-- The course that the route gives, as `Course.lean` takes it. -/
theorem course_distinct (some' : path.val ≠ [])
    (run : validate.route.check links nodes switches path start terminal = ok (.Ok ())) :
    ((lps links path.val terminal).map (·.val)).Nodup :=
  (distinct some' run).2.map fun _ _ eq => UScalar.eq_of_val_eq eq

end DispatchProof.Route
