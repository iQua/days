import Proof.Endpoints.Funs
import Proof.Collective.DescriptorSpec
import Proof.Words

/-! `descriptors` gives every canonical flow its descriptor's shared fields, and `set_route`, the
only way the three routing policies write a descriptor, changes nothing but one flow's routes. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DescriptorSpec

abbrev Descriptor := days_executor.image.FlowDescriptor

instance : Inhabited Flow := ⟨⟨0, 0, 0, false, .data⟩⟩

theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, UScalar.max, Usize.numBits] <;> omega

theorem usize_cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; have := x.hBounds
  cases System.Platform.numBits_eq <;> simp_all [UScalar.max] <;> omega

/-- Whether a flow crosses the fabric: neither a compute stage nor an NVLink notification. -/
def routedOf (f : scenario.compile.FlowInput) : Bool :=
  f.compute.isNone && (match f.collective with
    | some stage => stage.notify_delay_ns
    | none => none).isNone

/-- RFC 8257 §§3.2, 4.1 and the joint endpoint profile in `Proof.Tcp.Dctcp`.
Only a routed DCTCP flow has a receiver that echoes each CE bit. -/
def dctcpOf (f : scenario.compile.FlowInput) : Bool :=
  routedOf f && match f.traffic.kind with
    | .Tcp .Dctcp _ => true
    | _ => false

/-- The class a queue pair's ACKs and NACKs ride, as its RoCE key records it. -/
def ackClass (k : scenario.compile.RoceTrafficKey) : Nat :=
  match k.control with
  | .Dcqcn d => d.feedback_priority.val
  | .LineRate p => p.val
  | .Swift s => s.feedback_priority.val
  | .Hpcc h => h.feedback_priority.val
  | .Nscc n => n.feedback_priority.val
  | .Falcon f => f.swift.feedback_priority.val

/-- The feedback a flow's traffic names. -/
def feedbackOf (roce : List scenario.compile.RoceTrafficKey) (t : scenario.compile.TrafficKey) :
    Feedback :=
  match t.kind with
  | .Constant | .Tcp _ _ => .data
  | .Roce o => match roce[o.val]? with
    | some k => .ack (ackClass k)
    | none => .data

/-- A canonical flow, as the spec reads it. -/
def flowOf (roce : List scenario.compile.RoceTrafficKey) (f : scenario.compile.FlowInput) : Flow :=
  ⟨f.source.val, f.target.val, f.priority.val, routedOf f, feedbackOf roce f.traffic⟩

/-- A descriptor's shared fields. -/
def fieldsOf (d : Descriptor) : Fields :=
  ⟨d.id.val, d.source.val, d.target.val, d.priority.val, d.feedback_priority.val⟩

/-- Every RoCE ordinal a flow names indexes the interned keys. -/
def Indexed (roce : List scenario.compile.RoceTrafficKey) (f : scenario.compile.FlowInput) : Prop :=
  ∀ o, f.traffic.kind = .Roce o → o.val < roce.length

theorem routed_spec (f : scenario.compile.FlowInput) :
    scenario.compile.FlowInput.routed f = ok (routedOf f) := by
  unfold scenario.compile.FlowInput.routed scenario.compile.FlowInput.notify_delay_ns routedOf
  cases f.compute <;> cases f.collective <;> simp [core.option.Option.is_none, Option.isNone]

theorem feedback_spec (roce : Slice scenario.compile.RoceTrafficKey) (f : scenario.compile.FlowInput)
    (hR : Indexed roce.val f) :
    ∃ p, scenario.compile.TrafficKey.feedback_priority f.traffic f.priority roce = ok p ∧
      (routedOf f = true → p.val = feedbackClass (flowOf roce.val f)) := by
  unfold scenario.compile.TrafficKey.feedback_priority
  cases hk : f.traffic.kind with
  | Constant => exact ⟨f.priority, by simp, fun h => by simp [feedbackClass, flowOf, feedbackOf, hk, h]⟩
  | Tcp _ _ => exact ⟨f.priority, by simp, fun h => by simp [feedbackClass, flowOf, feedbackOf, hk, h]⟩
  | Roce o =>
    have hlt : o.val < roce.val.length := hR o hk
    have lt : o < UScalar.cast .U64 (Slice.len roce) := by
      have : (UScalar.cast .U64 (Slice.len roce)).val = roce.val.length := by
        rw [usize_cast_u64]; simp [Slice.len]
      scalar_tac
    have ocast : (UScalar.cast .Usize o).val = o.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; scalar_tac
    obtain ⟨k, hkx, kv⟩ := success (Slice.index_usize_spec roce (UScalar.cast .Usize o) (by
      rw [ocast]; simpa [Slice.length] using hlt))
    have kget : roce.val[o.val]? = some k := by
      rw [List.getElem?_eq_getElem hlt]; congr 1
      rw [kv]; simp [ocast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    cases hc : k.control with
    | Dcqcn d =>
      refine ⟨d.feedback_priority, ?_, fun h => by
        simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]
    | LineRate p =>
      refine ⟨p, ?_, fun h => by simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]
    | Swift s =>
      refine ⟨s.feedback_priority, ?_, fun h => by
        simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]
    | Hpcc hp =>
      refine ⟨hp.feedback_priority, ?_, fun h => by
        simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]
    | Nscc n =>
      refine ⟨n.feedback_priority, ?_, fun h => by
        simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]
    | Falcon f =>
      refine ⟨f.swift.feedback_priority, ?_, fun h => by
        simp [feedbackClass, flowOf, feedbackOf, hk, h, kget, ackClass, hc]⟩
      simp [scenario.compile.roce_key, scenario.compile.entry, lift, massert, hkx,
        scenario.compile.RoceControlKey.feedback_priority, hc, hlt]

theorem descriptors_loop_spec {N : Type} (NodesInst : scenario.compile.descriptors.Nodes N)
    (nodes : N) (node : Nat → Nat)
    (flows : Slice scenario.compile.FlowInput) (roce : Slice scenario.compile.RoceTrafficKey)
    (hN : ∀ f ∈ flows.val, (∃ x, NodesInst.host nodes f.source = ok x ∧ x.val = node f.source.val) ∧
      ∃ x, NodesInst.host nodes f.target = ok x ∧ x.val = node f.target.val)
    (hR : ∀ f ∈ flows.val, Indexed roce.val f) :
    ∀ (index : Usize) (acc : alloc.vec.Vec Descriptor), index.val ≤ flows.length →
      acc.length = index.val →
      ∃ out, scenario.compile.descriptors.descriptors_loop NodesInst flows nodes roce acc index =
          ok out ∧
        out.val.map fieldsOf = acc.val.map fieldsOf ++
          ((List.range' index.val (flows.length - index.val)).map fun i =>
            describe node i (flows.val.map (flowOf roce.val))[i]!) ∧
        out.val.map (·.dctcp) = acc.val.map (·.dctcp) ++
          (flows.val.drop index.val).map dctcpOf ∧
        out.length = flows.length ∧
        ∀ d ∈ out.val, d ∈ acc.val ∨ (d.route.val = [] ∧ d.reverse_route.val = []) := by
  intro index acc hle hlen
  have sl : flows.length = flows.val.length := rfl
  by_cases hlt : index.val < flows.length
  · have lt : index < Slice.len flows := by
      have : index.val < (Slice.len flows).val := by simp [Slice.len]; exact hlt
      scalar_tac
    obtain ⟨flow, hf, fv⟩ := success (Slice.index_usize_spec flows index hlt)
    have icast : (UScalar.cast .U64 index).val = index.val := usize_cast_u64 index
    have fget : (flows.val.map (flowOf roce.val))[index.val]! = flowOf roce.val flow := by
      rw [fv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have fmem : flow ∈ flows.val := by
      rw [fv]; simp
    obtain ⟨⟨ns, hns, nsv⟩, ⟨nt, hnt, ntv⟩⟩ := hN flow fmem
    obtain ⟨p, hp, pv⟩ := feedback_spec roce flow (hR flow fmem)
    have bound : flows.length ≤ Usize.max := by
      have := flows.property; simpa [Slice.length] using this
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      simp; omega))
    simp at i1v
    have room : acc.length < Usize.max := by omega
    let fb : U8 := if routedOf flow then p else flow.priority
    let d : Descriptor := ⟨UScalar.cast .U64 index, ns, nt, flow.priority, fb, dctcpOf flow,
      alloc.vec.Vec.new days_executor.event.LinkId, alloc.vec.Vec.new days_executor.event.LinkId⟩
    obtain ⟨acc1, hpush, av⟩ := success (alloc.vec.Vec.push_spec acc d room)
    have len1 : acc1.length = i1.val := by
      have : acc1.val.length = acc.val.length + 1 := by rw [av]; simp
      simp only [alloc.vec.Vec.length] at *; omega
    obtain ⟨out, hout, ov, modes, olen, oroute⟩ :=
      descriptors_loop_spec NodesInst nodes node flows roce hN hR i1 acc1 (by omega) len1
    refine ⟨out, ?_, ?_, ?_, olen, ?_⟩
    · rw [scenario.compile.descriptors.descriptors_loop.eq_def]
      cases hr : routedOf flow
      · have e : fb = flow.priority := by simp [fb, hr]
        have hpush' : alloc.vec.Vec.push acc ⟨UScalar.cast .U64 index, ns, nt, flow.priority,
            flow.priority, false, alloc.vec.Vec.new days_executor.event.LinkId,
            alloc.vec.Vec.new days_executor.event.LinkId⟩ = ok acc1 := by
          rw [← hpush]; simp [d, e, dctcpOf, hr]
        simp [lt, hf, lift, hns, hnt, routed_spec, hr, hpush', hi1]; exact hout
      · have e : fb = p := by simp [fb, hr]
        have hpush' : alloc.vec.Vec.push acc ⟨UScalar.cast .U64 index, ns, nt, flow.priority, p, dctcpOf flow,
            alloc.vec.Vec.new days_executor.event.LinkId,
            alloc.vec.Vec.new days_executor.event.LinkId⟩ = ok acc1 := by
          rw [← hpush]; simp [d, e]
        cases hk : flow.traffic.kind
        case' Tcp algorithm _ => cases algorithm
        all_goals
          simp [dctcpOf, hr, hk] at hpush'
          simp [lt, hf, lift, hns, hnt, routed_spec, hr, hp, hk, hpush', hi1]
          exact hout
    · rw [ov, av]
      have split : List.range' index.val (flows.length - index.val) =
          index.val :: List.range' i1.val (flows.length - i1.val) := by
        rw [i1v, show flows.length - index.val = (flows.length - (index.val + 1)) + 1 by omega,
          List.range'_succ]
      rw [split]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.map_nil,
        List.singleton_append]
      congr 2
      simp only [fieldsOf, describe, d, Fields.mk.injEq, flowOf, fget]
      refine ⟨icast, nsv, ntv, by simp, ?_⟩
      cases hr : routedOf flow
      · simp [fb, hr, feedbackClass]
      · simp only [fb, hr, ite_true]; have := pv hr; simpa [flowOf, hr] using this
    · rw [modes, av, i1v, List.drop_eq_getElem_cons (show index.val < flows.val.length from hlt)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, d, fv]
    · intro e he
      rcases oroute e he with h | h
      · rw [av] at h
        rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp at h; subst h; exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr h
  · have heq : index.val = flows.length := by omega
    have nlt : ¬ index < Slice.len flows := by
      have : ¬ index.val < (Slice.len flows).val := by simp [Slice.len]; omega
      scalar_tac
    refine ⟨acc, ?_, by rw [← heq, Nat.sub_self]; simp, ?_, by rw [hlen, heq], fun d hd => Or.inl hd⟩
    · rw [scenario.compile.descriptors.descriptors_loop.eq_def]; simp [nlt]
    · simp [heq]
termination_by index => flows.length - index.val
decreasing_by all_goals (simp_wf; rw [← sl]; scalar_tac)

theorem range_describe (node : Nat → Nat) (flows : List Flow) :
    ((List.range' 0 flows.length).map fun i => describe node i flows[i]!) =
      DescriptorSpec.descriptors node flows := by
  apply List.ext_getElem
  · simp [DescriptorSpec.descriptors]
  · intro i h1 h2
    simp at h1
    simp [DescriptorSpec.descriptors, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- **The descriptors' shared fields.** For every canonical flow table whose RoCE ordinals index
the interned keys, and every node boundary that answers for each flow's two hosts (the shipped
`StableIds::node` is defined exactly at attached hosts), `descriptors` returns one descriptor per flow, in
order. Flow `i` has identity `i`, its hosts' nodes, its priority, the spec's feedback class,
the DCTCP echo mode for its transport and no route yet. -/
theorem descriptors_refines {N : Type} (NodesInst : scenario.compile.descriptors.Nodes N)
    (nodes : N) (node : Nat → Nat)
    (flows : Slice scenario.compile.FlowInput) (roce : Slice scenario.compile.RoceTrafficKey)
    (hN : ∀ f ∈ flows.val, (∃ x, NodesInst.host nodes f.source = ok x ∧ x.val = node f.source.val) ∧
      ∃ x, NodesInst.host nodes f.target = ok x ∧ x.val = node f.target.val)
    (hR : ∀ f ∈ flows.val, Indexed roce.val f) :
    ∃ out, scenario.compile.descriptors.descriptors NodesInst flows nodes roce = ok out ∧
      out.val.map fieldsOf = DescriptorSpec.descriptors node (flows.val.map (flowOf roce.val)) ∧
      out.val.map (·.dctcp) = flows.val.map dctcpOf ∧
      ∀ d ∈ out.val, d.route.val = [] ∧ d.reverse_route.val = [] := by
  obtain ⟨out, h, ov, modes, -, oroute⟩ := descriptors_loop_spec NodesInst nodes node flows roce hN hR
    0#usize (alloc.vec.Vec.with_capacity days_executor.image.FlowDescriptor (Slice.len flows))
    (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.length])
  refine ⟨out, by simp [scenario.compile.descriptors.descriptors, h], ?_, ?_, fun d hd => ?_⟩
  · rw [ov]; simp [alloc.vec.Vec.with_capacity]
    have := range_describe node (flows.val.map (flowOf roce.val))
    simpa [Slice.length] using this
  · simpa [alloc.vec.Vec.with_capacity] using modes
  · rcases oroute d hd with h | h
    · simp [alloc.vec.Vec.with_capacity] at h
    · exact h

/-- **Routes only.** `set_route` replaces flow `index`'s route and feedback route and leaves every
other field of every descriptor, and the table's length, unchanged. -/
theorem set_route_spec (table : Slice Descriptor) (index : Usize)
    (forward feedback : alloc.vec.Vec days_executor.event.LinkId) (h : index.val < table.length) :
    ∃ out, scenario.compile.descriptors.set_route table index forward feedback = ok out ∧
      out.val.map fieldsOf = table.val.map fieldsOf ∧
      out.val.map (·.dctcp) = table.val.map (·.dctcp) ∧
      (∀ j, j ≠ index.val → out.val[j]? = table.val[j]?) ∧
      ∃ d, out.val[index.val]? = some d ∧ d.route = forward ∧ d.reverse_route = feedback := by
  have hl : index.val < table.val.length := h
  let x := table.val[index.val]
  have get : ∀ (t : Slice Descriptor), t.val.length = table.val.length → ∀ y, t.val[index.val]? = some y →
      Slice.index_usize t index = ok y := by
    intro t _ y hy; simp [Slice.index_usize, hy]
  have g0 : table.val[index.val]? = some x := List.getElem?_eq_getElem hl
  let out : Slice Descriptor := Slice.set table index { x with route := forward, reverse_route := feedback }
  refine ⟨out, ?_, ?_, ?_, ?_, ?_⟩
  · have s1 : Slice.set table index x = table := by
      apply Slice.ext; simp [Slice.set_val_eq, x]
    have g2 : (Slice.set table index { x with route := forward }).val[index.val]? =
        some { x with route := forward } := by simp [Slice.set_val_eq, hl]
    have s3 : Slice.set (Slice.set table index { x with route := forward }) index
        { x with route := forward } = Slice.set table index { x with route := forward } := by
      apply Slice.ext; simp [Slice.set_val_eq]
    have s4 : Slice.set (Slice.set table index { x with route := forward }) index
        { x with route := forward, reverse_route := feedback } = out := by
      apply Slice.ext; simp [out, Slice.set_val_eq]
    simp only [scenario.compile.descriptors.set_route, Slice.index_mut_usize,
      get table rfl x g0, bind_tc_ok]
    simp [s1, get table rfl x g0, get _ (by simp [Slice.set_val_eq]) _ g2, s3, s4]
  · apply List.ext_getElem
    · simp [out, Slice.set_val_eq]
    · intro j h1 h2
      simp only [out, Slice.set_val_eq, List.getElem_map, List.getElem_set]
      split
      · next e => subst e; simp [fieldsOf, x]
      · rfl
  · apply List.ext_getElem
    · simp [out, Slice.set_val_eq]
    · intro j h1 h2
      simp only [out, Slice.set_val_eq, List.getElem_map, List.getElem_set]
      split
      · next e => subst e; rfl
      · rfl
  · intro j hj; simp [out, Slice.set_val_eq, List.getElem?_set, Ne.symm hj]
  · exact ⟨{ x with route := forward, reverse_route := feedback },
      by simp [out, Slice.set_val_eq, hl], rfl, rfl⟩

end CollectiveProof
