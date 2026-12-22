import Proof.Dispatch.Placed
import Proof.Dispatch.Wired

/-! # A completion and an arrival of one transmission

`one_transmission` accepts a pending completion and a pending arrival of one
packet only if the completing LP is on the packet's path and the arrival is at
the LP right after it, one propagation delay later. -/

namespace DispatchProof.Placed

open Aeneas Aeneas.Std Result RustTime DispatchProof.Start DispatchProof.SwitchArm

variable {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId}
  {completion arrival : Ev}

private theorem same_id {a b : event.NodeId} (run : event.NodeId.Insts.CoreCmpPartialEqNodeId.eq a b = ok true) :
    a = b := by
  simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using run

theorem leaves {id : event.LinkId} {source : event.NodeId}
    (run : validate.placement.leaves links id source = ok true) :
    ∃ l, validate.route.link_at links id = ok (some l) ∧ l.source = source := by
  unfold validate.placement.leaves at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp at run
  | some l => exact ⟨l, look, same_id run⟩

theorem adds {a b c : U64} (run : validate.placement.adds a b c = ok true) : a.val + b.val = c.val := by
  unfold validate.placement.adds at run
  obtain ⟨o, sum, run⟩ := bound run
  cases same sum
  have spec := U64.checked_add_bv_spec a b
  cases total : U64.checked_add a b with
  | none => simp [total] at run
  | some t =>
    simp only [total] at spec run
    have eq : t = c := by simpa using run
    rw [← eq, spec.2.1]

/-- **What `one_transmission` accepts**: two neighbours on the path, and one departure. -/
structure Transmission (links : Slice image.LinkDescriptor) (path : List event.LinkId) (terminal : event.NodeId)
    (completion arrival : Ev) : Prop where
  hop : ∃ front back, Route.lps links path terminal = front ++ completion.target :: arrival.target :: back
  origin : completion.target = arrival.key.origin_node
  order : completion.key.origin_seq.val + 1 = arrival.key.origin_seq.val
  later : completion.key.time_ns.val ≤ arrival.key.time_ns.val

theorem leaving_loop {source : event.NodeId} {found : Usize} (n : Nat) : ∀ {step : Usize},
    path.val.length - step.val = n → validate.placement.leaving_loop links path source step = ok (some found) →
    ∃ id l, path.val[found.val]? = some id ∧ validate.route.link_at links id = ok (some l) ∧ l.source = source := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro step size run
    unfold validate.placement.leaving_loop at run
    dsimp only at run
    split at run
    next less =>
      obtain ⟨id, read, run⟩ := bound run
      obtain ⟨b, test, run⟩ := bound run
      have here := slice_at read
      have inside := (List.getElem?_eq_some_iff.mp here).1
      cases b with
      | true =>
        obtain ⟨l, look, source'⟩ := leaves test
        cases same run
        exact ⟨id, l, here, look, source'⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨next', add, run⟩ := bound run
        have add := next add
        exact ih _ (by omega) rfl run
    next => cases same run

/-- The path is a part before `source`, then `source`, then what follows step `found`. -/
theorem leaving {source : event.NodeId} {found : Usize}
    (run : validate.placement.leaving links path source = ok (some found)) :
    Route.lps links path.val terminal = (path.val.take found.val).map (Route.sourceOf links) ++
      source :: Route.lps links (path.val.drop (found.val + 1)) terminal := by
  obtain ⟨id, l, here, look, source'⟩ := leaving_loop _ rfl run
  have shape : path.val = path.val.take found.val ++ id :: path.val.drop (found.val + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp here).2, List.getElem_cons_drop, List.take_append_drop]
  conv_lhs => rw [shape]
  simp [Route.lps, Route.link_at look, source']

/-- **An LP from which the path leaves is on the packet's course.** -/
theorem leaving_on {source : event.NodeId} {found : Usize} {course : Course} {p : Nat}
    (run : validate.placement.leaving links path source = ok (some found))
    (here : course p = (Route.lps links path.val terminal).map (·.val)) : source.val ∈ course p := by
  rw [here, leaving run]; simp

/-- The path of an accepted transmission leaves the completing LP. -/
theorem transmission_leaves
    (run : validate.placement.one_transmission links path terminal completion arrival = ok true) :
    ∃ step, validate.placement.leaving links path completion.target = ok (some step) := by
  unfold validate.placement.one_transmission at run
  obtain ⟨o, first, run⟩ := bound run
  cases o with
  | none => simp at run
  | some step => exact ⟨step, first⟩

theorem one_transmission
    (run : validate.placement.one_transmission links path terminal completion arrival = ok true) :
    Transmission links path.val terminal completion arrival := by
  unfold validate.placement.one_transmission at run
  obtain ⟨o, first, run⟩ := bound run
  cases o with
  | none => simp at run
  | some step =>
    simp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨link, _, run⟩ := bound run
    obtain ⟨b, one, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    simp only [ite_true] at run
    obtain ⟨target, leads, run⟩ := bound run
    obtain ⟨b, two, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    simp only [ite_true] at run
    obtain ⟨b, takes, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    simp only [ite_true] at run
    have takes := adds takes
    have head := Route.direct leads
    obtain ⟨back, rest⟩ : ∃ back, Route.lps links (path.val.drop (step.val + 1)) terminal = target :: back := by
      cases tail : Route.lps links (path.val.drop (step.val + 1)) terminal with
      | nil => simp [tail] at head
      | cons t back => rw [tail] at head; exact ⟨back, by rw [Option.some.inj head]⟩
    exact ⟨⟨_, back, by rw [leaving first, rest, same_id two]⟩, same_id one, by simpa using adds run, by omega⟩

/-- **The arrival is after the completing LP on the packet's course**, if the course is the
    path that the check was given. -/
theorem Transmission.after {route : List event.LinkId} (sent : Transmission links route terminal completion arrival)
    {course : Course} {p : Nat} (here : course p = (Route.lps links route terminal).map (·.val))
    (distinct : (course p).Nodup) : After course p completion.target.val arrival.target.val := by
  obtain ⟨front, back, shape⟩ := sent.hop
  exact Next.after distinct ⟨front.map (·.val), back.map (·.val), by rw [here, shape]; simp⟩

end DispatchProof.Placed
