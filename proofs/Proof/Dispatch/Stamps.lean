import Proof.Dispatch.Started
import Proof.Dispatch.Clock

/-! # The WFQ clock of an image

The validator counts the held packets of each class, looks for the finish tag of each
packet, and compares the tags of neighbours in the queue. So the clock is valid, it
counts each held packet once, and the queue is in the order of its tags. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime
open Model SwitchArm

abbrev Wfq := WfqProof.State Library.Finish

/-! ## The tables of the classes -/

theorem classes_loop {v w : alloc.vec.Vec U64} {f : alloc.vec.Vec WfqProof.Q} (n : Nat) : ∀ {i : Usize},
    v.val.length - i.val = n → (∀ (j : Nat) x, j < i.val → v.val[j]? = some x → 0 < x.val) →
    validate.wfq.classes_loop v f w i = ok (.Ok ()) →
    (∀ x ∈ v.val, 0 < x.val) ∧ f.val.length = v.val.length ∧ w.val.length = v.val.length := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left done run
    rw [validate.wfq.classes_loop] at run
    simp only at run
    split at run
    · next more =>
      have inside : i.val < v.val.length := by simpa using more
      obtain ⟨x, read, run⟩ := bound run
      split at run
      · simp at run
      next positive =>
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      refine ih _ (by omega) rfl (fun k y less here => ?_) run
      rcases Nat.lt_or_ge k i.val with before | after
      · exact done k y before here
      · obtain rfl : k = i.val := by omega
        cases Option.some.inj ((vec_at read).symm.trans here)
        exact Nat.pos_of_ne_zero fun zero => positive (UScalar.eq_of_val_eq (by simpa using zero))
    · next past =>
      have past : v.val.length ≤ i.val := by simpa using past
      split at run
      · simp at run
      next finishes =>
      split at run
      · simp at run
      next counts =>
      refine ⟨fun x mem => ?_, ?_, ?_⟩
      · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
        exact done j _ (by omega) (List.getElem?_eq_getElem inside)
      · simpa using finishes
      · simpa using counts

theorem classes {wfq : Wfq} (run : validate.wfq.classes wfq = ok (.Ok ())) :
    0 < wfq.weights.val.length ∧ (∀ x ∈ wfq.weights.val, 0 < x.val) ∧
      wfq.finish_times.val.length = wfq.weights.val.length ∧
      wfq.active_packets.val.length = wfq.weights.val.length := by
  unfold validate.wfq.classes at run
  obtain ⟨empty, test, run⟩ := bound run
  cases empty with
  | true => simp at run
  | false =>
    obtain ⟨positive, finishes, counts⟩ := classes_loop _ rfl (by simp) run
    refine ⟨?_, positive, finishes, counts⟩
    unfold alloc.vec.Vec.is_empty at test
    cases here : wfq.weights.val with
    | nil => simp_all
    | cons _ _ => simp

/-! ## The counts -/

variable {T : Type} {read : core.ops.function.Fn T event.PayloadId event.FlowId} {s : T}
  {flow : event.PayloadId → event.FlowId}

/-- The packets of class `c` in `l`, among `n` classes. -/
def inClass (flow : event.PayloadId → event.FlowId) (n c : Nat) (l : List event.PayloadId) : Nat :=
  l.countP fun p => (flow p).val % n = c

/-- **`count` adds each packet of the block to its class.** -/
theorem count_loop {block : Slice event.PayloadId} (reads : ∀ p ∈ block.val, read.call s p = ok (flow p))
    (n : Nat) : ∀ {i : Usize} {a b : Slice U64}, block.val.length - i.val = n →
    validate.wfq.count_loop read a block s i = ok (.Ok (), b) →
    b.val.length = a.val.length ∧ ∀ c < a.val.length, (b.val.map UScalar.val).getD c 0 =
      (a.val.map UScalar.val).getD c 0 + inClass flow a.val.length c (block.val.drop i.val) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left run
    rw [validate.wfq.count_loop] at run
    simp only at run
    split at run
    · next more =>
      obtain ⟨p, get, run⟩ := bound run
      have at' := slice_at get
      obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
      obtain ⟨f, call, run⟩ := bound run
      cases same ((reads p (List.mem_of_getElem? at')).symm.trans call)
      obtain ⟨size, cast, run⟩ := bound run
      obtain ⟨rest, rem, run⟩ := bound run
      obtain ⟨k, cast', run⟩ := bound run
      obtain ⟨old, old', run⟩ := bound run
      have here := slice_at old'
      obtain ⟨sum, add, run⟩ := bound run
      have width : a.val.length < 2 ^ 64 := by
        have : a.val.length ≤ Usize.max := a.length_ineq
        rcases Usize.bounds_eq with w | w <;> rw [w] at this <;> scalar_tac
      have sizeVal : size.val = a.val.length := by
        cases same cast
        simpa [UScalar.cast_val_eq] using width
      have kVal : k.val = (flow p).val % a.val.length := by
        have big : 0 < a.val.length := by have := (List.getElem?_eq_some_iff.mp here).1; omega
        have nonzero : size.val ≠ 0 := by omega
        obtain ⟨r, run', val⟩ := Protocols.success (UScalar.rem_spec (flow p) nonzero)
        cases same (rem.symm.trans run')
        cases same cast'
        rw [UScalar.cast_val_eq, val, sizeVal]
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ big) ?_)
        have := a.property; scalar_tac
      cases same add
      cases sum' : U64.checked_add old 1#u64 with
      | none => rw [sum'] at run; simp at run
      | some new =>
        rw [sum'] at run
        have newVal : new.val = old.val + 1 := by
          have spec := U64.checked_add_bv_spec old 1#u64
          rw [sum'] at spec; simpa using spec.2.1
        obtain ⟨a', update, run⟩ := bound run
        obtain ⟨j, step, run⟩ := bound run
        have stepped := next step
        have written : a'.val = a.val.set k.val new := by
          have low := (List.getElem?_eq_some_iff.mp here).1
          obtain ⟨u, run', val⟩ := Protocols.success (Slice.update_spec a k new (by simpa using low))
          cases same (update.symm.trans run'); simp [val]
        obtain ⟨size', counts⟩ := ih _ (by omega) rfl run
        have length : a'.val.length = a.val.length := by simp [written]
        refine ⟨size'.trans length, fun c inside' => ?_⟩
        rw [counts c (length ▸ inside'), length, List.drop_eq_getElem_cons inside, is, stepped]
        unfold inClass
        rw [List.countP_cons]
        have low := (List.getElem?_eq_some_iff.mp here).1
        have value := (List.getElem?_eq_some_iff.mp here).2
        simp only [written, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set, decide_eq_true_eq]
        by_cases mine : (flow p).val % a.val.length = c
        · have : k.val = c := kVal.trans mine
          subst this
          simp [mine, low, value, newVal]; omega
        · have : k.val ≠ c := fun eq => mine (kVal.symm.trans eq)
          simp [mine, this]
    · next past =>
      have past : block.val.length ≤ i.val := by simpa using past
      rw [List.drop_eq_nil_of_le past]
      cases same run; simp [inClass]

/-- The validator counts the two parts of the ring and the packet in service, from zero. -/
structure Counted (read : core.ops.function.Fn T event.PayloadId event.FlowId) (s : T) (size : Nat)
    (blocks : List (Slice event.PayloadId)) (last : Slice U64) : Prop where
  runs : ∃ states : List (Slice U64), states.length = blocks.length + 1 ∧
    (∀ a, states[0]? = some a → a.val = List.replicate size 0#u64) ∧ states[blocks.length]? = some last ∧
    ∀ (i : Nat) a block b, states[i]? = some a → blocks[i]? = some block → states[i + 1]? = some b →
      validate.wfq.count read a block s = ok (.Ok (), b)

theorem Counted.counts {size : Nat} {blocks : List (Slice event.PayloadId)} {last : Slice U64}
    (counted : Counted read s size blocks last)
    (reads : ∀ block ∈ blocks, ∀ p ∈ block.val, read.call s p = ok (flow p)) :
    last.val.length = size ∧ ∀ c < size, (last.val.map UScalar.val).getD c 0 =
      inClass flow size c (blocks.flatMap (·.val)) := by
  obtain ⟨states, length, zero, final, steps⟩ := counted.runs
  have each : ∀ k ≤ blocks.length, ∀ a, states[k]? = some a → a.val.length = size ∧ ∀ c < size,
      (a.val.map UScalar.val).getD c 0 = inClass flow size c ((blocks.take k).flatMap (·.val)) := by
    intro k
    induction k with
    | zero =>
      intro _ a here
      rw [zero a here]
      refine ⟨by simp, fun c inside => ?_⟩
      simp [inClass, List.getD_eq_getElem?_getD, inside]
    | succ k ih =>
      intro low b here
      have low : k < blocks.length := by omega
      have there : k < states.length := by omega
      obtain ⟨size', before⟩ := ih (by omega) _ (List.getElem?_eq_getElem there)
      have run := steps k _ _ b (List.getElem?_eq_getElem there) (List.getElem?_eq_getElem low) here
      unfold validate.wfq.count at run
      obtain ⟨same', counts⟩ := count_loop (reads _ (List.getElem_mem low)) _ rfl run
      refine ⟨same'.trans size', fun c inside => ?_⟩
      rw [counts c (by omega), before c inside, size', List.take_succ_eq_append_getElem low]
      have zero : (0#usize : Usize).val = 0 := rfl
      simp only [inClass, zero, List.drop_zero, List.flatMap_append, List.countP_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  have all := each blocks.length le_rfl last final
  rwa [List.take_length] at all

/-! ## The tags -/

/-- The validator refuses a zero denominator. -/
theorem defined {x : WfqProof.Q} (run : validate.wfq.defined x = ok true) : WfqProof.Good x := by
  unfold validate.wfq.defined at run
  simp only [num_rational.Ratio.impl.denom, num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from, bind_ok,
    core.cmp.PartialEq.ne.trait_default] at run
  refine Nat.pos_of_ne_zero fun zero => ?_
  simp [zero, core.cmp.PartialEq.ne.default, num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq] at run

theorem tagged_loop {wfq : Wfq} {block : Slice event.PayloadId} (n : Nat) : ∀ {i : Usize}, block.val.length - i.val = n →
    validate.wfq.tagged_loop Library.tagOps wfq block i = ok true →
    ∀ p ∈ block.val.drop i.val, Library.tag wfq.packet_finish_times p.val ≠ none := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run p mem
    rw [validate.wfq.tagged_loop] at run
    simp only at run
    split at run
    · next more =>
      have inside : i.val < block.val.length := by simpa using more
      obtain ⟨x, read, run⟩ := bound run
      obtain ⟨o, look, run⟩ := bound run
      cases same (look.symm.trans (Library.table.read _ _))
      split at run
      · simp at run
      next some' =>
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      rw [List.drop_eq_getElem_cons inside, List.mem_cons] at mem
      rcases mem with rfl | mem
      · cases Option.some.inj ((slice_at read).symm.trans (List.getElem?_eq_getElem inside))
        intro none'
        simp [none'] at some'
      · exact ih _ (by omega) rfl run p (by rwa [at'])
    · next past =>
      rw [List.drop_eq_nil_of_le (by simpa using past)] at mem
      cases mem

/-- Each packet of an accepted block has a tag. -/
theorem tagged {wfq : Wfq} {block : Slice event.PayloadId} (run : validate.wfq.tagged Library.tagOps wfq block = ok true) :
    ∀ p ∈ block.val, Library.tag wfq.packet_finish_times p.val ≠ none := by
  have := tagged_loop _ (i := 0#usize) rfl run
  simpa using this

/-! ## The first pending event -/

theorem earliest_loop {events : Slice event.Event} {first : Option U64} (n : Nat) : ∀ {i : Usize} {o : Option U64},
    events.val.length - i.val = n → validate.spray.earliest_loop events o i = ok first →
    (∀ t, o = some t → ∃ z, first = some z ∧ z.val ≤ t.val) ∧
    ∀ e ∈ events.val.drop i.val, ∃ z, first = some z ∧ z.val ≤ e.key.time_ns.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i o left run
    rw [validate.spray.earliest_loop] at run
    split at run
    · next more =>
      have inside : i.val < events.val.length := by simpa using more
      obtain ⟨e, read, run⟩ := bound run
      obtain ⟨t, least, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      obtain ⟨before, rest⟩ := ih _ (by omega) rfl run
      obtain ⟨z, is, le⟩ := before t rfl
      have small : t.val ≤ e.key.time_ns.val ∧ ∀ u, o = some u → t.val ≤ u.val := by
        cases o with
        | none => cases same least; exact ⟨le_rfl, by simp⟩
        | some u =>
          simp only at least
          split at least
          · next below => cases same least; exact ⟨by simpa using below, by simp⟩
          · next above =>
            cases same least
            refine ⟨le_rfl, ?_⟩
            rintro _ ⟨⟩
            exact le_of_lt (by simpa using above)
      refine ⟨fun u same' => ⟨z, is, le.trans (small.2 u same')⟩, fun x mem => ?_⟩
      rw [List.drop_eq_getElem_cons inside, List.mem_cons] at mem
      rcases mem with rfl | mem
      · cases Option.some.inj ((slice_at read).symm.trans (List.getElem?_eq_getElem inside))
        exact ⟨z, is, le.trans small.1⟩
      · exact rest x (by rwa [at'])
    · next past =>
      cases same run
      refine ⟨fun t same' => ⟨t, same', le_rfl⟩, fun e mem => ?_⟩
      rw [List.drop_eq_nil_of_le (by simpa using past)] at mem
      cases mem

/-- No event is before the first one. -/
theorem earliest {events : Slice event.Event} {first : Option U64} (run : validate.spray.earliest events = ok first) :
    ∀ e ∈ events.val, ∃ z, first = some z ∧ z.val ≤ e.key.time_ns.val := by
  have := (earliest_loop _ (i := 0#usize) rfl run).2
  simpa using this

/-! ## The clock and the order -/

/-- `agrees` accepts only equal counts. -/
theorem agrees {counts found : Slice U64} (run : validate.wfq.agrees counts found = ok true) : counts.val = found.val := by
  have loop : ∀ (n : Nat) {i : Usize}, counts.val.length - i.val = n → validate.wfq.agrees_loop counts found i = ok true →
      ∀ (k : Nat) a, i.val ≤ k → counts.val[k]? = some a → found.val[k]? = some a := by
    intro n
    induction n with
    | zero => intro i gap _ k a le at'; exact absurd (List.getElem?_eq_some_iff.mp at').1 (by omega)
    | succ n ih =>
      intro i gap run k a le at'
      rw [validate.wfq.agrees_loop] at run
      rw [if_pos (by simp only [UScalar.lt_equiv, Slice.len_val]; have : i.val < counts.val.length := by omega
                     simpa using this)] at run
      obtain ⟨x, one, run⟩ := Start.bound run
      obtain ⟨y, two, run⟩ := Start.bound run
      have one := Start.slice_at one
      have two := Start.slice_at two
      split at run
      · simp at run
      · rename_i equal
        obtain ⟨j, next, run⟩ := Start.bound run
        obtain ⟨_, next', val⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by have := counts.property; scalar_tac))
        cases Start.same (next.symm.trans next')
        rcases Nat.eq_or_lt_of_le le with rfl | less
        · cases one.symm.trans at'
          rw [two]; congr 1
          have : a = y := UScalar.eq_of_val_eq (by simpa [UScalar.neq_to_neq_val] using equal)
          exact this.symm
        · exact ih (by scalar_tac) run k a (by scalar_tac) at'
  unfold validate.wfq.agrees at run
  dsimp only at run
  split at run
  · simp at run
  · rename_i size
    have size : counts.val.length = found.val.length := by simpa [UScalar.neq_to_neq_val] using size
    refine List.ext_getElem size fun k one two => ?_
    have := loop _ rfl run k _ (Nat.zero_le _) (List.getElem?_eq_getElem one)
    exact (Option.some.inj ((List.getElem?_eq_getElem two).symm.trans this)).symm

/-- **What the validator checks of a WFQ port** that holds the packets `waiting` and `busy`: the results of its calls for
    the port. -/
structure Stamped (wfq : Wfq) (waiting busy : List event.PayloadId) (flow : event.PayloadId → event.FlowId) :
    Prop where
  classes : validate.wfq.classes wfq = ok (.Ok ())
  time : validate.wfq.defined wfq.virtual_time = ok true
  finishes : ∀ x ∈ wfq.finish_times.val, validate.wfq.defined x = ok true
  tags : ∀ p x, Library.tag wfq.packet_finish_times p = some x → validate.wfq.defined x = ok true
  named : ∃ blocks : List (Slice event.PayloadId), blocks.flatMap (·.val) = waiting ++ busy ∧
    ∀ block ∈ blocks, validate.wfq.tagged Library.tagOps wfq block = ok true
  counts : ∃ (T : Type) (read : core.ops.function.Fn T event.PayloadId event.FlowId) (s : T)
    (blocks : List (Slice event.PayloadId)) (last : Slice U64),
    (∀ block ∈ blocks, ∀ p ∈ block.val, read.call s p = ok (flow p)) ∧
    blocks.flatMap (·.val) = waiting ++ busy ∧ validate.wfq.agrees wfq.active_packets.deref last = ok true ∧
    Counted read s wfq.weights.val.length blocks last
  order : ∀ (i : Nat) a b, waiting[i]? = some a → waiting[i + 1]? = some b →
    ∃ x y, Library.tag wfq.packet_finish_times a.val = some x ∧ Library.tag wfq.packet_finish_times b.val = some y ∧
      validate.wfq.follows Rational.arithmetic (some x) y = ok true

variable {wfq : Wfq} {waiting busy : List event.PayloadId}

theorem Stamped.valid (h : Stamped wfq waiting busy flow) : WfqProof.Valid wfq := by
  obtain ⟨some', positive, finishes, counts⟩ := Start.classes h.classes
  exact ⟨some', positive, finishes, counts, defined h.time, fun x mem => defined (h.finishes x mem)⟩

theorem Stamped.bound (h : Stamped wfq waiting busy flow) {p : event.PayloadId} (mem : p ∈ waiting ++ busy) :
    WfqProof.Bound Library.tag wfq.packet_finish_times p.val := by
  obtain ⟨blocks, all, each⟩ := h.named
  rw [← all, List.mem_flatMap] at mem
  obtain ⟨block, inside, mem⟩ := mem
  obtain ⟨x, is⟩ := Option.ne_none_iff_exists'.mp (tagged (each block inside) p mem)
  exact ⟨x, is, defined (h.tags _ x is)⟩

/-- **The clock counts each packet of the port once**, in the class of its flow. -/
theorem Stamped.counted (h : Stamped wfq waiting busy flow) {ds : List image.PacketDescriptor}
    (ids : ds.map (·.id) = waiting ++ busy) (flows : ∀ d ∈ ds, flow d.id = d.flow) (c : Nat)
    (inside : c < wfq.weights.val.length) :
    (WfqProof.clock wfq).activePackets.getD c 0 = ds.countP fun d => WfqProof.classId wfq d = c := by
  obtain ⟨T, read, s, blocks, last, reads, all, active, counted⟩ := h.counts
  have sum := (counted.counts reads).2 c inside
  rw [all, show last.val = wfq.active_packets.val from (agrees active).symm.trans (by simp [alloc.vec.Vec.deref])] at sum
  change (wfq.active_packets.val.map UScalar.val).getD c 0 = _
  rw [sum, ← ids]
  unfold inClass
  rw [List.countP_map]
  refine List.countP_congr fun d mem => ?_
  simp only [Function.comp, flows d mem, decide_eq_true_eq]
  simp [WfqProof.classId, WfqProof.packet, WfqProof.weights, LeanGuard.Days.Semantics.packetClass]

/-- **The queue is in the order of its finish tags.** -/
theorem Stamped.ordered (h : Stamped wfq waiting busy flow) :
    WfqSpec.Ordered (WfqProof.tags Library.tag wfq.packet_finish_times) (waiting.map UScalar.val) := by
  unfold WfqSpec.Ordered
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  intro i inside
  simp only [List.length_map] at inside
  obtain ⟨x, y, tagX, tagY, run⟩ := h.order i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem inside)
  unfold validate.wfq.follows at run
  simp only at run
  obtain ⟨b, less, run⟩ := Start.bound run
  have less := same (less.symm.trans (Rational.exact.less (defined (h.tags _ _ tagY)) (defined (h.tags _ _ tagX))))
  subst less
  simp only [List.getElem_map, WfqProof.tags, tagX, tagY, Option.map_some, Option.getD_some]
  simpa using run

end DispatchProof.Start
