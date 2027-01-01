import Proof.Adaptive.Search

/-! # The queues of a switch are its outgoing links

The validator checks this for each switch under adaptive routing (`ports::outgoing`). So a link that leaves the switch
has exactly one queue there, whichever port the choice compares. -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime
open StoreProof (returned)

/-- The link starts at the switch with this state slot. -/
def Leaves (nodes : List image.NodeDescriptor) (slot : Nat) (l : image.LinkDescriptor) : Bool :=
  match nodes[(UScalar.cast .Usize l.source : Usize).val]? with
  | some ⟨_, .Switch, own⟩ => own.val == slot
  | _ => false

def outgoing (nodes : List image.NodeDescriptor) (links : List image.LinkDescriptor) (slot : Nat) : List event.LinkId :=
  (links.filter (Leaves nodes slot)).map (·.id)

/-- After some links, each switch has met its first queues. -/
def Met (nodes : List image.NodeDescriptor) (links : List image.LinkDescriptor) (switches : List image.SwitchState)
    (counts : List Usize) : Prop :=
  ∀ slot ss c, switches[slot]? = some ss → counts[slot]? = some c →
    (ss.queues.val.take c.val).map (·.egress_link) = (outgoing nodes links slot).map some

private theorem outgoing_next {nodes : List image.NodeDescriptor} {links : List image.LinkDescriptor} {i : Nat}
    {l : image.LinkDescriptor} (here : links[i]? = some l) (slot : Nat) :
    outgoing nodes (links.take (i + 1)) slot =
      outgoing nodes (links.take i) slot ++ if Leaves nodes slot l then [l.id] else [] := by
  rw [List.take_add_one, here]
  simp only [outgoing, List.filter_append, List.map_append, Option.toList]
  by_cases h : Leaves nodes slot l <;> simp [h]

private theorem link_ne (a : Option event.LinkId) (l : event.LinkId) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption event.LinkId.Insts.CoreCmpPartialEqLinkId)
      a (some l) = ok (decide (a ≠ some l)) := by
  cases a <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, UScalar.eq_equiv]

private theorem readSlice' {α : Type} {v : Slice α} {i : Usize} {a : α} (h : Slice.index_usize v i = ok a) :
    v.val[i.val]? = some a := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at h
  split at h <;> simp_all

private theorem readVec' {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) : v.val[i.val]? = some a := by
  cases at_i : v.val[i.val]? with
  | some b => rw [readVec at_i] at h; simpa using h
  | none =>
    have none' : v.slice.val[i.val]? = none := at_i
    simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, none'] at h

private theorem next {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this
  exact this.2.1

private theorem met_loop (nodes : Slice image.NodeDescriptor) (links : Slice image.LinkDescriptor)
    (switches : Slice image.SwitchState) {last : alloc.vec.Vec Usize} (k : Nat) :
    ∀ (counts : alloc.vec.Vec Usize) (i : Usize), links.val.length - i.val = k →
    validate.ports.outgoing_loop nodes links switches counts i = ok (.Ok last) →
    Met nodes.val (links.val.take i.val) switches.val counts.val →
    Met nodes.val links.val switches.val last.val := by
  induction k with
  | zero =>
    intro counts i gap run met
    rw [validate.ports.outgoing_loop.eq_def] at run
    have out : ¬ i < Slice.len links := by
      intro inside
      have : i.val < links.val.length := inside
      omega
    simp only [out, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run
    rwa [List.take_of_length_le (by omega)] at met
  | succ k ih =>
    intro counts i gap run met
    rw [validate.ports.outgoing_loop.eq_def] at run
    have inside : i < Slice.len links := show i.val < links.val.length by omega
    simp only [inside, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨l, read, run⟩ := returned run
    obtain ⟨n, source, run⟩ := returned run
    have at_l := readSlice' read
    have at_n := readSlice' source
    obtain ⟨id, kind, own⟩ := n
    cases kind with
    | Host =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨j, add, run⟩ := returned run
      refine ih counts j (by rw [next add]; omega) run ?_
      intro slot ss c at_s at_c
      have other : Leaves nodes.val slot l = false := by unfold Leaves; rw [at_n]
      rw [next add, outgoing_next at_l, other, met slot ss c at_s at_c]
      simp
    | Switch =>
      simp only [bind_ok, ↓reduceIte] at run
      obtain ⟨here, eq⟩ : ∃ s : Usize, s = UScalar.cast .Usize own := ⟨_, rfl⟩
      have value : here.val = own.val := by simp [eq]
      rw [← eq] at run
      obtain ⟨ss, state, run⟩ := returned run
      obtain ⟨c, count, run⟩ := returned run
      have at_s := readSlice' state
      have at_c := readVec' count
      split at run
      · simp at run
      rename_i room
      obtain ⟨q, queue, run⟩ := returned run
      have at_q := readVec' queue
      simp only [link_ne, bind_ok, decide_eq_true_eq, ne_eq] at run
      split at run
      · simp at run
      rename_i same
      have egress := not_not.mp same
      obtain ⟨c', add, run⟩ := returned run
      have small : here.val < counts.val.length := (List.getElem?_eq_some_iff.mp at_c).1
      rw [StoreProof.vindex_mut _ _ small] at run
      simp only [bind_ok] at run
      obtain ⟨j, step, run⟩ := returned run
      refine ih _ j (by rw [next step]; omega) run ?_
      intro slot s' c'' at_s' at_c'
      rw [next step, outgoing_next at_l]
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at at_c'
      by_cases at_here : here.val = slot
      · subst at_here
        cases at_s.symm.trans at_s'
        simp only [small, ↓reduceIte, Option.some.injEq] at at_c'
        subst at_c'
        rw [next add, List.take_add_one, at_q, List.map_append, met _ _ _ at_s at_c]
        have own' : Leaves nodes.val here.val l = true := by unfold Leaves; rw [at_n]; simp [value]
        simp [own', egress]
      · simp only [at_here, ↓reduceIte] at at_c'
        rw [met slot s' c'' at_s' at_c']
        have other : Leaves nodes.val slot l = false := by
          unfold Leaves; rw [at_n]; simp [← value, at_here]
        simp [other]

/-- **The queues of a switch are the links that start there, in their order.** The validator read each queue: `outgoing`
counted this many for the switch, and `every_port` found no other. -/
theorem outgoing_queues {nodes : Slice image.NodeDescriptor} {links : Slice image.LinkDescriptor}
    {switches : Slice image.SwitchState} {counts : alloc.vec.Vec Usize}
    (run : validate.ports.outgoing nodes links switches = ok (.Ok counts)) {slot : Nat} {ss : image.SwitchState} {c : Usize}
    (state : switches.val[slot]? = some ss) (count : counts.val[slot]? = some c) (all : c.val = ss.queues.val.length) :
    ss.queues.val.map (·.egress_link) = (outgoing nodes.val links.val slot).map some := by
  unfold validate.ports.outgoing at run
  obtain ⟨first, made, run⟩ := returned run
  obtain ⟨v, made', zero, _⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize (Slice.len switches) rfl)
  obtain rfl : first = v := by simpa using made.symm.trans made'
  have met := met_loop nodes links switches _ first 0#usize rfl run (by
    intro slot ss c _ at_c
    have : c = 0#usize := List.eq_of_mem_replicate (zero ▸ List.mem_of_getElem? at_c)
    simp [this, outgoing])
  have := met slot ss c state count
  rwa [List.take_of_length_le (by omega)] at this

/-- A switch may have nonmarking ports. Its ramps use one marking point. -/
def OneMark (qs : List image.SwitchQueueState) : Prop :=
  ∀ a ∈ qs, ∀ d ∈ qs, ∀ r t, a.drop_mark = .EcnRamp r → d.drop_mark ≠ .EcnRampAtDeparture t

theorem OneMark.single {q : image.SwitchQueueState} : OneMark [q] := by
  rintro a ha d hd r t eq
  simp only [List.mem_singleton] at ha hd
  subst a d
  simp [eq]

private theorem negative {qs : Slice image.SwitchQueueState}
    {f : Usize → Result Bool} {test : image.SwitchQueueState → Result Bool}
    (step : ∀ i, f i = if i < Slice.len qs then (do
      let q ← Slice.index_usize qs i
      let b ← test q
      if b then ok true else do let j ← i + 1#usize; f j) else ok false)
    {i : Usize} (run : f i = ok false) :
    ∀ j ≥ i.val, ∀ q, qs.val[j]? = some q → test q = ok false := by
  intro j low q at_j
  rw [step] at run
  have inside : i < Slice.len qs := show i.val < qs.val.length from
    lt_of_le_of_lt low (List.getElem?_eq_some_iff.mp at_j).1
  rw [ite_eq_left inside] at run
  obtain ⟨p, read, run⟩ := returned run
  obtain ⟨b, tested, run⟩ := returned run
  cases b with
  | true => simp at run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    rcases Nat.eq_or_lt_of_le low with rfl | lt
    · cases (readSlice' read).symm.trans at_j
      exact tested
    · obtain ⟨k, add, run⟩ := returned run
      have later := next add
      have bound : i.val < qs.val.length := inside
      exact negative step run j (by omega) q at_j
termination_by qs.val.length - i.val
decreasing_by omega

private theorem oneMark {qs : alloc.vec.Vec image.SwitchQueueState}
    (checked : image.marks_at_departure qs.deref = ok false ∨ validate.ports.marks_on_arrival qs.deref = ok false) :
    OneMark qs.val := by
  intro a ha d hd r t arrive depart
  rcases checked with run | run
  · rw [← viewVec qs] at hd
    obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.mp hd
    have never := negative (qs := qs.deref) (f := image.marks_at_departure_loop qs.deref)
      (test := fun q => match q.drop_mark with
        | .TailDrop => ok false | .EcnRamp _ => ok false | .EcnRampAtDeparture _ => ok true)
      (fun i => by rw [image.marks_at_departure_loop]; rfl) (i := 0#usize) run j (Nat.zero_le _) d at_j
    simp [depart] at never
  · rw [← viewVec qs] at ha
    obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.mp ha
    have never := negative (qs := qs.deref) (f := validate.ports.marks_on_arrival_loop qs.deref)
      (test := fun q => match q.drop_mark with
        | .TailDrop => ok false | .EcnRamp _ => ok true | .EcnRampAtDeparture _ => ok false)
      (fun i => by rw [validate.ports.marks_on_arrival_loop]; rfl) (i := 0#usize) run j (Nat.zero_le _) a at_j
    simp [arrive] at never

section Check

variable {E A B C : Type}
  {room : core.ops.function.Fn A (image.NodeDescriptor × Usize × image.SwitchQueueState) (core.result.Result Unit E)}
  {claim : core.ops.function.FnMut B (image.NodeDescriptor × event.LinkId) (core.result.Result Unit E)}
  {service : core.ops.function.Fn C (image.NodeDescriptor × Usize × image.SwitchQueueState × event.LinkId) (core.result.Result Unit E)}
  {nodes : Slice image.NodeDescriptor} {links : Slice image.LinkDescriptor} {switches : Slice image.SwitchState}

private theorem counted {counts : alloc.vec.Vec Usize} {r : A} {v : C} (k : Nat) :
    ∀ (b t : B) (i : Usize), nodes.val.length - i.val = k →
    validate.ports.check_switches_loop room claim service nodes links switches r b v counts i = ok (.Ok (), t) →
    ∀ j ≥ i.val, ∀ n, nodes.val[j]? = some n → n.kind = .Switch → ∃ ss c, switches.val[n.state_slot.val]? = some ss ∧
      counts.val[n.state_slot.val]? = some c ∧ c.val = ss.queues.val.length ∧
      OneMark ss.queues.val ∧ ∃ x y,
        validate.ports.every_port_loop0 room claim service links n.id n.kind n.state_slot r x v ss.queues 0#usize =
          ok (.Ok (), y) ∨
        validate.ports.every_port_loop1 room claim service links n.id n.kind n.state_slot r x v ss.queues 0#usize =
          ok (.Ok (), y) := by
  induction k with
  | zero =>
    intro b t i gap run j low n here
    have := (List.getElem?_eq_some_iff.mp here).1
    omega
  | succ k ih =>
    intro b t i gap run j low n here kind
    rw [validate.ports.check_switches_loop.eq_def] at run
    have inside : i < Slice.len nodes := show i.val < nodes.val.length by omega
    simp only [inside, ↓reduceIte] at run
    obtain ⟨d, read, run⟩ := returned run
    have at_i := readSlice' read
    cases is : d.kind with
    | Host =>
      simp only [is, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨i', add, run⟩ := returned run
      rcases Nat.eq_or_lt_of_le low with rfl | above
      · cases at_i.symm.trans here
        exact nomatch is.symm.trans kind
      · exact ih b t i' (by rw [next add]; omega) run j (by rw [next add]; omega) n here kind
    | Switch =>
      simp only [is, bind_ok, ↓reduceIte] at run
      obtain ⟨⟨o, b'⟩, port, run⟩ := returned run
      cases o with
      | Err => simp at run
      | Ok =>
      obtain ⟨i', add, run⟩ := returned run
      rcases Nat.eq_or_lt_of_le low with rfl | above
      · cases at_i.symm.trans here
        unfold validate.ports.every_port at port
        simp only [lift, bind_ok] at port
        obtain ⟨ss, state, port⟩ := returned port
        obtain ⟨c, count, port⟩ := returned port
        have at_s := readSlice' state
        have at_c := readSlice' count
        rw [show (UScalar.cast .Usize n.state_slot : Usize).val = n.state_slot.val by simp] at at_s at_c
        rw [viewVec] at at_c
        refine ⟨ss, c, at_s, at_c, ?_⟩
        split at port
        · simp at port
        · rename_i equal
          refine ⟨by simpa [UScalar.eq_equiv] using equal, ?_⟩
          obtain ⟨dep, departs, port⟩ := returned port
          cases dep with
          | false => exact ⟨oneMark (.inl departs), b, b', .inr port⟩
          | true =>
            simp only [ite_true] at port
            obtain ⟨arr, arrives, port⟩ := returned port
            cases arr with
            | true => simp at port
            | false => exact ⟨oneMark (.inr arrives), b, b', .inl port⟩
      · exact ih b' t i' (by rw [next add]; omega) run j (by rw [next add]; omega) n here kind

/-- In addition to counting the links, the validator visits each queue. -/
theorem check_switches_ports {r : A} {b t : B} {v : C}
    (run : validate.ports.check_switches room claim service nodes links switches r b v = ok (.Ok (), t))
    {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (kind : n.kind = .Switch) {ss : image.SwitchState}
    (state : switches.val[n.state_slot.val]? = some ss) :
    ss.queues.val.map (·.egress_link) = (outgoing nodes.val links.val n.state_slot.val).map some ∧
      OneMark ss.queues.val ∧ ∃ x y,
        validate.ports.every_port_loop0 room claim service links n.id n.kind n.state_slot r x v ss.queues 0#usize =
          ok (.Ok (), y) ∨
        validate.ports.every_port_loop1 room claim service links n.id n.kind n.state_slot r x v ss.queues 0#usize =
          ok (.Ok (), y) := by
  unfold validate.ports.check_switches at run
  obtain ⟨o, made, run⟩ := returned run
  cases o with
  | Err => simp at run
  | Ok counts =>
  obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s', c, at_s, at_c, all, port⟩ := counted _ b t 0#usize rfl run j (Nat.zero_le _) n here kind
  cases state.symm.trans at_s
  exact ⟨outgoing_queues made state at_c all, port⟩

/-- **Each switch of an accepted image has exactly one queue for each link that starts there, in the order of the links**
(`ports::check_switches`, with any of the caller's own checks). -/
theorem check_switches_queues {r : A} {b t : B} {v : C}
    (run : validate.ports.check_switches room claim service nodes links switches r b v = ok (.Ok (), t))
    {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (kind : n.kind = .Switch) {ss : image.SwitchState}
    (state : switches.val[n.state_slot.val]? = some ss) :
    ss.queues.val.map (·.egress_link) = (outgoing nodes.val links.val n.state_slot.val).map some :=
  (check_switches_ports run mem kind state).1

end Check

end AdaptiveProof
