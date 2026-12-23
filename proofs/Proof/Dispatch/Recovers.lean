import Proof.Dispatch.HostInjected
import Proof.Dispatch.TimeoutRoute

/-! # Go-back-N pairs in runs with spraying

The shipped timer of a Go-back-N pair gives its new packet no path, also in a run with
per-packet spraying. That is right because the validator routes no such flow over the
sprayed fabric. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion SwitchArm

/-- The sprayer chooses no path for the packets of this flow. -/
def Unrouted (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  net.spray.any (fun plan => (plan.flows.val[(UScalar.cast .Usize flow).val]?).any (·.routed)) = false

theorem Unrouted.plain {net : image.SimulationImage} {d : image.PacketDescriptor} (unrouted : Unrouted net d.flow) :
    sprays net d = false := by
  unfold sprays; rw [show Option.any _ net.spray = false from unrouted, Bool.and_false]

/-- The sprayer injects no packet of this flow: the image has no sprayer, or the entry of the flow is not routed. -/
theorem Unrouted.unsprayed {x : scalar.TransitionState} {flow : event.FlowId} (unrouted : Unrouted x.image flow) (steered : Steered x) :
    x.image.spray = none ∨ ∀ f, entryNow x flow = some f → f.routed ≠ true := by
  cases has : x.image.spray with
  | none => exact .inl rfl
  | some plan =>
  refine .inr fun f here on => ?_
  cases is : x.spray with
  | none => simp [entryNow, is] at here
  | some runtime =>
  obtain ⟨flows, caches, dense, _, aims, _⟩ := steered plan runtime has is
  simp only [entryNow, is, Option.bind_some, dense] at here
  have same := congrArg (·[(UScalar.cast .Usize flow).val]?) aims
  simp only [List.getElem?_map, here, Option.map_some] at same
  obtain ⟨g, there, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have routed : g.routed = f.routed := congrArg Prod.fst eq
  unfold Unrouted at unrouted
  rw [has, Option.any_some, there, Option.any_some, routed, on] at unrouted
  cases unrouted

/-- **A RoCE sender without a selective record has no sprayed flow.** The validator checks it
    (`gbn_roce_flows`, `validate_flow_spray_state`). -/
def Recovers (net : image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r →
    scalar.selective.find_sender h.roce_selective g.flow = ok none → Unrouted net g.flow

/-- The search for a flow reads only the flows. -/
private theorem loop_same {l l' : Slice roce_selective.RoceSelectiveSenderState} {flow : event.FlowId}
    (same : l.val.map (·.flow) = l'.val.map (·.flow)) : ∀ (n : Nat) (low high : Usize), high.val - low.val ≤ n → high.val ≤ l.val.length →
      scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow l flow low high =
        scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow l' flow low high := by
  intro n
  induction n with
  | zero =>
    intro low high near _
    have done : ¬low < high := by scalar_tac
    rw [scalar.flow_position_loop, scalar.flow_position_loop, if_neg done, if_neg done]
  | succ n ih =>
    intro low high near inside
    have size : l'.val.length = l.val.length := by simpa using (congrArg List.length same).symm
    rw [scalar.flow_position_loop, scalar.flow_position_loop.eq_def _ l']
    by_cases more : low < high
    · simp only [more, ite_true]
      obtain ⟨i, sub, hi⟩ := Protocols.success (Usize.sub_spec (x := high) (y := low) (by scalar_tac))
      obtain ⟨half, div, hh⟩ := Protocols.success (Usize.div_spec i (y := 2#usize) (by scalar_tac))
      obtain ⟨middle, add, hm⟩ := Protocols.success (Usize.add_spec (x := low) (y := half) (by scalar_tac))
      have here : middle.val < high.val := by scalar_tac
      obtain ⟨t, read, ht⟩ := Protocols.success (Slice.index_usize_spec l middle (by scalar_tac))
      obtain ⟨t', read', ht'⟩ := Protocols.success (Slice.index_usize_spec l' middle (by scalar_tac))
      have named : t.flow = t'.flow := by
        have at' := congrArg (·[middle.val]?) same
        have one : l.val[middle.val]? = some t := by rw [ht]; exact List.getElem?_eq_getElem _
        have two : l'.val[middle.val]? = some t' := by rw [ht']; exact List.getElem?_eq_getElem _
        simpa [List.getElem?_map, one, two] using at'
      simp only [sub, div, add, read, read', bind_ok, roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok, named]
      split
      · obtain ⟨next, one, hn⟩ := Protocols.success (Usize.add_spec (x := middle) (y := 1#usize) (by scalar_tac))
        simp only [one, bind_ok]
        exact ih next high (by scalar_tac) inside
      · exact ih low middle (by scalar_tac) (by scalar_tac)
    · simp only [more, ite_false]

theorem position_same {l l' : Slice roce_selective.RoceSelectiveSenderState} (flow : event.FlowId)
    (same : l.val.map (·.flow) = l'.val.map (·.flow)) :
    scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow l flow =
      scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow l' flow := by
  have size : l'.val.length = l.val.length := by simpa using (congrArg List.length same).symm
  have len : Slice.len l' = Slice.len l := by apply UScalar.eq_of_val_eq; simpa using size
  unfold scalar.flow_position
  dsimp only
  rw [loop_same same _ 0#usize (Slice.len l) (Nat.le_refl _) (by simp), len]
  congr 1
  funext ⟨f, low⟩
  simp only [uncurry]
  split
  · rename_i inside
    have inside : low.val < l.val.length := by simpa [UScalar.lt_equiv] using inside
    obtain ⟨t, read, ht⟩ := Protocols.success (Slice.index_usize_spec l low inside)
    obtain ⟨t', read', ht'⟩ := Protocols.success (Slice.index_usize_spec l' low (by rw [show l'.length = l'.val.length from rfl, size]; exact inside))
    have named : t.flow = t'.flow := by
      have at' := congrArg (·[low.val]?) same
      have one : l.val[low.val]? = some t := by rw [ht]; exact List.getElem?_eq_getElem _
      have two : l'.val[low.val]? = some t' := by rw [ht']; exact List.getElem?_eq_getElem _
      simpa [List.getElem?_map, one, two] using at'
    rw [read, read', bind_ok, bind_ok]
    simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok, named]
  · rfl

/-- No call changes which flows have a selective record. -/
theorem unfound_same {sel sel' : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (same : recorded sel = recorded sel') (none' : scalar.selective.find_sender sel flow = ok none) :
    scalar.selective.find_sender sel' flow = ok none := by
  unfold scalar.selective.find_sender at none' ⊢
  cases sel with
  | none =>
    cases sel' with
    | none => rfl
    | some _ => cases same
  | some s =>
    cases sel' with
    | none => cases same
    | some s' =>
      have flows : s.senders.val.map (·.flow) = s'.senders.val.map (·.flow) := congrArg Prod.fst (Option.some.inj same)
      dsimp only at none' ⊢
      rw [← position_same flow flows]
      obtain ⟨o, search, none'⟩ := bound none'
      rw [search, bind_ok]
      cases o with
      | none => rfl
      | some i => obtain ⟨_, _, none'⟩ := bound none'; cases Completion.same none'

/-- The same in a reached state. -/
theorem Recovers.here {net : image.SimulationImage} {x : Rust} (recovers : Recovers net) (still : Still net x) {slot : Nat}
    {h : image.HostState} (at' : (states x.hosts)[slot]? = some h) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val)
    {r : image.RoceGenerator} (kind : g.kind = .Roce r) (none' : scalar.selective.find_sender h.roce_selective g.flow = ok none) :
    Unrouted net g.flow := by
  have gens := congrArg (·[slot]?) still.fixed
  have records := congrArg (·[slot]?) still.records
  simp only [senders, others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at gens records
  cases first : net.host_states.val[slot]? with
  | none => rw [first] at gens; cases gens
  | some h0 =>
  rw [first] at gens records
  have same : recorded h.roce_selective = recorded h0.roce_selective := Option.some.inj records
  have gens : h.generators.val.map fixedOf = h0.generators.val.map fixedOf := Option.some.inj gens
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := gens ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  split at eq <;> try cases eq
  rename_i r0 kind0
  rw [← flow]
  exact recovers h0 (List.mem_of_getElem? first) g0 there r0 kind0 (unfound_same same (flow ▸ none'))

end DispatchProof.HostArm
