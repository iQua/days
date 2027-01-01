import Proof.Dispatch.Returned
import Proof.Dispatch.RunImage
import Proof.Dispatch.StartPorts

/-! # The ports of the run image

The model image of a run marks at departure and cuts packets as the ports of the Rust image say
(`Tuned`). `Choosing` has the checks of the validator for this: all ports cut to one positive size. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm Assembly

variable {im : Image} {TRIM : Bool}

/-- An entry of the table of switch ports is one of a queue. -/
theorem of_wires {ws : List (Option event.LinkId × Bool × Tuning)} (mem : ws ∈ HostArm.wires im.switch_states.val)
    {w : Option event.LinkId × Bool × Tuning} (inside : w ∈ ws) :
    ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, w.2.2 = tuningOf q := by
  obtain ⟨s, own, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, here, rfl⟩ := List.mem_map.mp inside
  exact ⟨s, own, q, here, rfl⟩

/-- **The header size of the image is the one of each port that cuts.** -/
theorem Choosing.header (choosing : Choosing TRIM im) {ws : List (Option event.LinkId × Bool × Tuning)}
    (mem : ws ∈ HostArm.wires im.switch_states.val) {w : Option event.LinkId × Bool × Tuning} (inside : w ∈ ws) {size : U64}
    (cut : w.2.2.cut = some size) : headerSize im = size.val := by
  obtain ⟨all, same⟩ := choosing.alike
  have each {w' : Option event.LinkId × Bool × Tuning} (there : w' ∈ (HostArm.wires im.switch_states.val).flatten) :
      w'.2.2.cut = all := by
    obtain ⟨ws', mem', inside'⟩ := List.mem_flatten.mp there
    obtain ⟨s, own, q, here, is⟩ := of_wires mem' inside'
    rw [is]; exact same s own q here
  have own := List.mem_flatten.mpr ⟨ws, mem, inside⟩
  have is : all = some size := (each own).symm.trans cut
  unfold headerSize
  cases found : (HostArm.wires im.switch_states.val).flatten.findSome? fun w => w.2.2.cut with
  | none => rw [List.findSome?_eq_none_iff.mp found w own] at cut; cases cut
  | some first =>
    obtain ⟨w', there, eq⟩ := List.exists_of_findSome?_eq_some found
    rw [each there, is] at eq
    cases eq; rfl

/-- A header size is the size of some port. -/
theorem cut_of_header (some' : headerSize im ≠ 0) :
    ∃ s ∈ im.switch_states.val, ∃ q ∈ s.queues.val, trimOf q.pfc ≠ none := by
  unfold headerSize at some'
  cases found : (HostArm.wires im.switch_states.val).flatten.findSome? fun w => w.2.2.cut with
  | none => rw [found] at some'; exact absurd rfl some'
  | some size =>
    obtain ⟨w, there, eq⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨ws, mem, inside⟩ := List.mem_flatten.mp there
    obtain ⟨s, own, q, here, is⟩ := of_wires mem inside
    rw [is] at eq
    exact ⟨s, own, q, here, fun no => by simp [tuningOf, no] at eq⟩

private theorem marks_at_one_point {qs : List image.SwitchQueueState} (same : AdaptiveProof.OneMark qs)
    {w : Option event.LinkId × Bool × Tuning} (member : w ∈ HostArm.wiresOf qs)
    (arrival : w.2.2.arrives = true) : (HostArm.wiresOf qs).any (·.2.2.departs) = false := by
  obtain ⟨a, first, rfl⟩ := List.mem_map.mp member
  obtain ⟨r, ramp⟩ : ∃ r, a.drop_mark = .EcnRamp r := by
    change (tuningOf a).arrives = true at arrival
    cases rule : a.drop_mark <;> simp [tuningOf, rule] at arrival ⊢
  apply Bool.eq_false_iff.mpr
  intro has
  obtain ⟨v, mem, leaves⟩ := List.any_eq_true.mp has
  obtain ⟨d, second, rfl⟩ := List.mem_map.mp mem
  change (atDeparture d.drop_mark).isSome = true at leaves
  cases rule : d.drop_mark with
  | EcnRampAtDeparture t => exact same a first d second r t ramp rule
  | _ => rw [rule] at leaves; cases leaves

/-- **The model image of a run marks and cuts as the ports of the Rust image.** -/
theorem Choosing.tuned (choosing : Choosing TRIM im) (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (homed : Homed im) {sides : Sides} {values : Values}
    {x₀ : State} : Tuned (runImage sides values im x₀) im TRIM where
  nodes := rfl
  points n mem switch ws at' := by
    have here := nodeOf_mem ids mem
    have raw : n ∈ im.nodes.val.map descriptor := mem
    obtain ⟨d, member, rfl⟩ := List.mem_map.mp raw
    have kind : d.kind = .Switch := by cases k : d.kind <;> simp [descriptor, EventProof.role, k] at switch ⊢
    have value : departs im (descriptor d).id = ws.any (·.2.2.departs) := by
      rw [departs, here]
      simp only [descriptor, EventProof.role, kind] at at' ⊢
      rw [at']; rfl
    refine ⟨value, fun w inside arrival => value.trans ?_⟩
    obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
    exact marks_at_one_point (homed.one_mark member kind found) inside arrival
  trims some' ws mem w inside := by
    have cuts : headerSize im ≠ 0 := fun no => some' (by simp [runImage, CutMap.attach, no])
    obtain ⟨s, own, q, here, trims⟩ := cut_of_header cuts
    obtain ⟨all, same⟩ := choosing.alike
    obtain ⟨s', own', q', here', is⟩ := of_wires mem inside
    have eq := (same s' own' q' here').trans (same s own q here).symm
    rw [is]
    cases trim' : trimOf q'.pfc with
    | some _ => simp [tuningOf, trim']
    | none =>
      rw [trim', Option.map_none] at eq
      exact absurd (Option.map_eq_none_iff.mp eq.symm) trims
  cuts ws mem w inside size cut := by
    have same := choosing.header mem inside cut
    obtain ⟨s, own, q, here, is⟩ := of_wires mem inside
    rw [is] at cut
    obtain ⟨p, trim', rfl⟩ := Option.map_eq_some_iff.mp cut
    have positive := choosing.positive s own q here p trim'
    refine ⟨_, by simp only [runImage, CutMap.attach]; rw [if_neg (by omega)], same⟩
  plain off ws mem w inside := by
    obtain ⟨s, own, q, here, is⟩ := of_wires mem inside
    obtain ⟨mark, trim', sacks⟩ := choosing.plain off s own q here
    exact is ▸ ⟨by simp [tuningOf, mark], by simp [tuningOf, trim'], sacks⟩

end DispatchProof.Start
