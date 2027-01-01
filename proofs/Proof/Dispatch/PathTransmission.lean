import Proof.Dispatch.PathStand

/-! # The two events of a saved transmission

The egress link, the destination and hence the delay are fixed by the
time the service starts. In particular a downstream choice cannot turn
a pair of pending events into events of different transmissions. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Route HostArm SprayProof

variable {net : Network} {x y : Path} {i : Nat} {step : Usize} {path : Slice event.LinkId}
  {terminal : event.NodeId} {u v : Option Path} {a b : Raw} {q : Start.Packet} {s : Scope}

theorem Simple.direct (simple : Simple net x) (is : path.val = decodedLinks x) (inside : step.val < path.val.length)
    (terminal : event.NodeId) :
    validate.route.direct_target net.links.deref path step terminal =
      ok (((sources net x)[step.val + 1]?.map (fun n => (⟨BitVec.ofNat _ n⟩ : U64))).getD terminal) := by
  have cap := path.property
  obtain ⟨next, run, advance⟩ := Protocols.success (Usize.add_spec (x := step) (y := 1#usize) (by simp; omega))
  have val : next.val = step.val + 1 := by simpa using advance
  unfold validate.route.direct_target
  simp only [run, bind_ok, ← val]
  split
  · rename_i low
    obtain ⟨id, l, read, link, src⟩ := simple.read is (show next.val < path.val.length by simpa using low)
    simp only [read, bind_ok, link, core.option.Option.expect, ofOption, src, Option.map_some, Option.getD_some]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · rename_i high
    have bound : (sources net x).length ≤ next.val := by
      simpa [sources, ← is] using high
    rw [List.getElem?_eq_none bound]; rfl

theorem Common.transmitted (h : Common net (.outgoing a.target.val) x y) (is : path.val = decodedLinks x)
    (run : validate.placement.one_transmission net.links.deref path terminal a b = ok true) :
    validate.placement.one_transmission net.links.deref (asSlice y) terminal a b = ok true := by
  unfold validate.placement.one_transmission at run ⊢
  obtain ⟨o, left, run⟩ := Start.bound run
  cases o with
  | none => cases Start.same run
  | some step =>
    have right := h.leaving is left (.inr (.inl rfl))
    have idx := index_at h.left.distinct (leaving_position is left)
    have first := h.same
    simp only [span, idx] at first
    obtain ⟨id, read, run⟩ := Start.bound run
    have here := slice_at read
    have there : (asSlice y).val[step.val]? = some id := by
      rw [slice_links, ← here, is]
      have eq := congrArg (·[step.val]?) first.links
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_take_of_lt (Nat.lt_succ_self _)] at eq
      exact eq.symm
    have eq := congrArg (·[step.val+1]?) first.targets
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_take_of_lt (Nat.lt_succ_self _)] at eq
    have next : validate.route.direct_target net.links.deref (asSlice y) step terminal =
        validate.route.direct_target net.links.deref path step terminal := by
      rw [h.right.direct (slice_links y) (List.getElem?_eq_some_iff.mp there).1,
        h.left.direct is (List.getElem?_eq_some_iff.mp here).1, eq]
    simp only [right, bind_ok, PfcControl.Validated.at_index there, next]
    exact run

theorem queued {n : event.NodeId} (same : Matches (Shares net) (.outgoing n.val) u v)
    (way : ∃ path terminal step, Start.Way net u q path terminal ∧
      validate.placement.leaving net.links.deref path n = ok (some step)) :
    ∃ path terminal step, Start.Way net v q path terminal ∧
      validate.placement.leaving net.links.deref path n = ok (some step) := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, h⟩
  · exact way
  obtain ⟨path, last, j, ⟨f, mem, id, ends, onward, is⟩, run⟩ := way
  exact ⟨_, last, j, ⟨f, mem, id, ends, onward, slice_links y⟩, h.leaving is run (.inr (.inl rfl))⟩

theorem siblings (same : Matches (Shares net) (.outgoing a.target.val) u v)
    (way : ∃ path terminal, Start.Way net u q path terminal ∧
      validate.placement.one_transmission net.links.deref path terminal a b = ok true) :
    ∃ path terminal, Start.Way net v q path terminal ∧
      validate.placement.one_transmission net.links.deref path terminal a b = ok true := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, h⟩
  · exact way
  obtain ⟨path, last, ⟨f, mem, id, ends, onward, is⟩, run⟩ := way
  exact ⟨_, last, ⟨f, mem, id, ends, onward, slice_links y⟩, h.transmitted is run⟩

theorem nonempty (same : Matches (Shares net) .origin u v)
    (is : u = some x) (new : v = some y) (ne : decodedLinks x ≠ []) : decodedLinks y ≠ [] := by
  subst u v
  rcases same with eq | ⟨_, _, _, eq, eq', h⟩
  · cases eq; exact ne
  cases eq; cases eq'
  have one := h.same.links
  intro empty
  rw [empty] at one
  cases l : decodedLinks x with
  | nil => exact ne l
  | cons id rest => rw [l] at one; cases one

theorem arriving {n : event.NodeId} (same : Matches (Shares net) (.incoming n.val) u v)
    (origin : Matches (Shares net) .origin u v)
    (way : ∃ path terminal, Start.Way net u q path terminal ∧ path.val ≠ [] ∧
      (n = terminal ∨ ∃ step, validate.placement.leaving net.links.deref path n = ok (some step))) :
    ∃ path terminal, Start.Way net v q path terminal ∧ path.val ≠ [] ∧
      (n = terminal ∨ ∃ step, validate.placement.leaving net.links.deref path n = ok (some step)) := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, h⟩
  · exact way
  obtain ⟨path, last, ⟨f, mem, id, ends, onward, is⟩, ne, at'⟩ := way
  refine ⟨asSlice y, last, ⟨f, mem, id, ends, onward, slice_links y⟩, ?_, at'.imp_right ?_⟩
  · rw [slice_links]; exact nonempty origin rfl rfl (by rw [is] at ne; exact ne)
  · rintro ⟨j, run⟩
    exact ⟨j, h.leaving is run (.inl rfl)⟩

end DispatchProof.Trip
