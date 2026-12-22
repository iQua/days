import Proof.Dispatch.Admitted
import Proof.Pfc.ValidatedOrigin

/-! # The origin cursors of an accepted image

`validate_origin_sequences` refuses a cursor that does not lie above the node's
initial events, and, at a switch, above the initial packets that the switch owns
(`validate::pfc::reserve::origin`). Two passes prepare its inputs: `latest` takes
the largest event sequence of each origin node, and `owned` groups the packet
sequences by owner. A packet ID is `sequence * nodes + owner`.

`Reserved` records the successful returns. `events_below` and `payloads_below`
state the two facts in terms of the Rust tables. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec Completion Route

/-- The checks accepted each node's cursor `next`. -/
structure Reserved (nodes : Slice Descriptor) (events : Slice RustTime.event.Event)
    (packets : Slice RustTime.image.PacketDescriptor) (next : event.NodeId → U64) where
  latest : alloc.vec.Vec (Option U64)
  owned : alloc.vec.Vec (alloc.vec.Vec U64)
  events : validate.pfc.reserve.latest events nodes.len = ok latest
  packets : validate.pfc.reserve.owned packets nodes.len = ok owned
  accepted : ∀ n ∈ nodes.val, ∃ maximum own count ordinary controls,
    latest.val[n.id.val]? = some maximum ∧ owned.val[n.id.val]? = some own ∧
    validate.pfc.reserve.origin n count (next n.id) maximum own.deref ordinary controls = ok (.Ok ())

/-! ## The two tables -/

private theorem vec_slot {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ ∀ x, (back x).val = v.val.set i.val x := by
  by_cases inside : i.val < v.val.length
  · refine ⟨?_, vec_write inside run⟩
    rw [alloc.vec.Vec.index_mut_slice_index] at run
    obtain ⟨⟨y, other⟩, get, eq, _⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec v i inside)
    rw [get] at run
    rw [List.getElem?_eq_getElem inside, ← (Prod.mk.inj (same run)).1, eq]
  · rw [alloc.vec.Vec.index_mut_slice_index] at run
    simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
      List.getElem?_eq_none (Nat.le_of_not_lt inside)] at run

/-- `latest` bounds each event of a node that has an entry. An entry only grows. -/
theorem latest_from (left : Nat) : ∀ {events : Slice RustTime.event.Event} {latest out : alloc.vec.Vec (Option U64)}
    {i : Usize}, events.length - i.val = left →
    validate.pfc.reserve.latest_loop events latest i = ok out →
    out.val.length = latest.val.length ∧
    (∀ (k : Nat) (m : U64), latest.val[k]? = some (some m) → ∃ m' : U64, out.val[k]? = some (some m') ∧ m.val ≤ m'.val) ∧
    ∀ j e, i.val ≤ j → events.val[j]? = some e → e.key.origin_node.val < latest.val.length →
      ∃ m : U64, out.val[e.key.origin_node.val]? = some (some m) ∧ e.key.origin_seq.val ≤ m.val := by
  induction left with
  | zero =>
    intro events latest out i gap run
    rw [validate.pfc.reserve.latest_loop] at run
    have stop : ¬ i < events.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨rfl, fun k m eq => ⟨m, eq, Nat.le_refl _⟩, fun j e le at' _ => by
      have : j < _ := (List.getElem?_eq_some_iff.mp at').1; simp only [Slice.length] at gap; omega⟩
  | succ left ih =>
    intro events latest out i gap run
    rw [validate.pfc.reserve.latest_loop] at run
    have here : i < events.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [here, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨e, read, run⟩ := bound run
    obtain ⟨mid, step, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨size, grown, later⟩ := ih (by omega) run
    -- One event keeps or raises its own entry.
    have one : mid.val.length = latest.val.length ∧
        (∀ (k : Nat) (m : U64), latest.val[k]? = some (some m) → ∃ m' : U64, mid.val[k]? = some (some m') ∧ m.val ≤ m'.val) ∧
        (e.key.origin_node.val < latest.val.length →
          ∃ m : U64, mid.val[e.key.origin_node.val]? = some (some m) ∧ e.key.origin_seq.val ≤ m.val) := by
      split at step
      · rename_i inside
        have inside : (UScalar.cast .Usize e.key.origin_node).val < latest.val.length := by
          simpa [UScalar.lt_equiv] using inside
        obtain ⟨seen, look, step⟩ := bound step
        have look := vec_read look
        have cast (small : e.key.origin_node.val < latest.val.length) :
            (UScalar.cast .Usize e.key.origin_node).val = e.key.origin_node.val :=
          cast_usize _ (alloc.vec.Vec.len latest) (by simpa using small)
        cases seen with
        | none =>
          obtain ⟨raise, test, step⟩ := bound step
          simp only [core.option.Option.is_none_or] at test
          cases same test
          simp only [↓reduceIte] at step
          obtain ⟨⟨_, back⟩, get, step⟩ := bound step
          cases same step
          obtain ⟨_, put⟩ := vec_slot get
          rw [put]
          refine ⟨by simp, fun k m eq => ?_, fun small => ?_⟩
          · by_cases at' : (UScalar.cast .Usize e.key.origin_node).val = k
            · subst at'; rw [look] at eq; cases eq
            · exact ⟨m, by rw [List.getElem?_set_ne at']; exact eq, Nat.le_refl _⟩
          · exact ⟨_, by rw [cast small, List.getElem?_set_self small], Nat.le_refl _⟩
        | some old =>
          obtain ⟨raise, test, step⟩ := bound step
          have test' : raise = decide (old.val < e.key.origin_seq.val) := by
            simp only [core.option.Option.is_none_or,
              validate.pfc.reserve.latest.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once] at test
            have := same test
            rw [← this]; exact decide_eq_decide.mpr (UScalar.lt_equiv _ _)
          by_cases less : old.val < e.key.origin_seq.val
          · simp only [test', less, decide_true, ↓reduceIte] at step
            obtain ⟨⟨_, back⟩, get, step⟩ := bound step
            cases same step
            obtain ⟨_, put⟩ := vec_slot get
            rw [put]
            refine ⟨by simp, fun k m eq => ?_, fun small => ?_⟩
            · by_cases at' : (UScalar.cast .Usize e.key.origin_node).val = k
              · subst at'
                rw [look] at eq
                cases eq
                exact ⟨_, List.getElem?_set_self inside, less.le⟩
              · exact ⟨m, by rw [List.getElem?_set_ne at']; exact eq, Nat.le_refl _⟩
            · exact ⟨_, by rw [cast small, List.getElem?_set_self small], Nat.le_refl _⟩
          · simp only [test', less, decide_false, Bool.false_eq_true, ↓reduceIte] at step
            cases same step
            exact ⟨rfl, fun k m eq => ⟨m, eq, Nat.le_refl _⟩, fun small =>
              ⟨old, by rw [← cast small]; exact look, Nat.le_of_not_lt less⟩⟩
      · rename_i outside
        cases same step
        refine ⟨rfl, fun k m eq => ⟨m, eq, Nat.le_refl _⟩, fun small => absurd ?_ outside⟩
        have := cast_usize e.key.origin_node (alloc.vec.Vec.len latest) (by simpa using small)
        simpa [UScalar.lt_equiv, this] using small
    refine ⟨size.trans one.1, fun k m eq => ?_, fun j f le at' small => ?_⟩
    · obtain ⟨m', eq', le⟩ := one.2.1 k m eq
      obtain ⟨m'', eq'', le'⟩ := grown k m' eq'
      exact ⟨m'', eq'', le.trans le'⟩
    · rcases Nat.lt_or_ge i.val j with after | before
      · exact later j f (by omega) at' (one.1 ▸ small)
      · obtain rfl : i.val = j := by omega
        obtain rfl : e = f := Option.some.inj ((slice_at read).symm.trans at')
        obtain ⟨m, eq, le⟩ := one.2.2 small
        obtain ⟨m', eq', le'⟩ := grown _ m eq
        exact ⟨m', eq', le.trans le'⟩

/-- `owned` lists the sequence of each packet at its owner. -/
theorem owned_from (left : Nat) : ∀ {packets : Slice RustTime.image.PacketDescriptor} {nodes : Usize}
    {owned out : alloc.vec.Vec (alloc.vec.Vec U64)} {i : Usize}, nodes.val ≠ 0 →
    owned.val.length = nodes.val → packets.length - i.val = left →
    validate.pfc.reserve.owned_loop packets nodes owned i = ok out →
    (∀ (k : Nat) (l : alloc.vec.Vec U64), owned.val[k]? = some l →
      ∃ l' : alloc.vec.Vec U64, out.val[k]? = some l' ∧ ∀ s ∈ l.val, s ∈ l'.val) ∧
    ∀ j p, i.val ≤ j → packets.val[j]? = some p →
      ∃ (l : alloc.vec.Vec U64) (s : U64), out.val[p.id.val % nodes.val]? = some l ∧ s ∈ l.val ∧
        s.val = p.id.val / nodes.val := by
  induction left with
  | zero =>
    intro packets nodes owned out i _ _ gap run
    rw [validate.pfc.reserve.owned_loop] at run
    have stop : ¬ i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨fun k l eq => ⟨l, eq, fun _ h => h⟩, fun j e le at' => by
      have : j < _ := (List.getElem?_eq_some_iff.mp at').1; simp only [Slice.length] at gap; omega⟩
  | succ left ih =>
    intro packets nodes owned out i some' size gap run
    rw [validate.pfc.reserve.owned_loop] at run
    have here : i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [here, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain ⟨owner, rem, run⟩ := bound run
    obtain ⟨⟨old, back⟩, get, run⟩ := bound run
    obtain ⟨sequence, div, run⟩ := bound run
    obtain ⟨grown, push, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    have wide := cast_u64 nodes
    have ownerV : owner.val = p.id.val % nodes.val := by
      obtain ⟨o, run', eq⟩ := Protocols.success
        (UScalar.rem_spec p.id (y := UScalar.cast .U64 nodes) (by rw [wide]; exact some'))
      cases same (rem.symm.trans run')
      rw [eq, wide]
    have sequenceV : sequence.val = p.id.val / nodes.val := by
      obtain ⟨o, run', eq⟩ := UScalar.div_spec p.id (y := UScalar.cast .U64 nodes)
        (by rw [wide]; exact some')
      cases same (div.symm.trans run')
      rw [eq, wide]
    have small : owner.val < nodes.val := ownerV ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero some')
    have slot := cast_usize owner nodes small
    obtain ⟨was, put⟩ := vec_slot get
    rw [slot] at was put
    have pushed := pushed push
    have inside : owner.val < owned.val.length := size ▸ small
    obtain ⟨kept, later⟩ := ih some' (by rw [put]; simpa using size) (by omega) run
    have mine : (back grown).val[owner.val]? = some grown := by
      rw [put, List.getElem?_set_self inside]
    refine ⟨fun k l eq => ?_, fun j q le at' => ?_⟩
    · by_cases at' : owner.val = k
      · subst at'
        obtain rfl : old = l := Option.some.inj (was.symm.trans eq)
        obtain ⟨l', eq', sub⟩ := kept _ _ mine
        exact ⟨l', eq', fun s h => sub s (by rw [pushed]; exact List.mem_append_left _ h)⟩
      · exact kept k l (by rw [put, List.getElem?_set_ne at']; exact eq)
    · rcases Nat.lt_or_ge i.val j with after | before
      · exact later j q (by omega) at'
      · obtain rfl : i.val = j := by omega
        obtain rfl : p = q := Option.some.inj ((slice_at read).symm.trans at')
        obtain ⟨l', eq', sub⟩ := kept _ _ mine
        exact ⟨l', sequence, ownerV ▸ eq', sub _ (by rw [pushed]; simp), sequenceV⟩

/-! ## The two facts -/

variable {nodes : Slice Descriptor} {events : Slice RustTime.event.Event}
  {packets : Slice RustTime.image.PacketDescriptor} {next : event.NodeId → U64}

/-- **Each initial event lies below the cursor of its origin node.** -/
theorem Reserved.events_below (r : Reserved nodes events packets next) :
    ∀ n ∈ nodes.val, ∀ e ∈ events.val, e.key.origin_node = n.id →
      e.key.origin_seq.val < (next n.id).val := by
  intro n mem e memE owner
  obtain ⟨maximum, own, count, ⟨transmissions, emissions⟩, controls, at', _, run⟩ := r.accepted n mem
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem memE
  have start := r.events
  unfold validate.pfc.reserve.latest at start
  obtain ⟨blank, make, start⟩ := bound start
  obtain ⟨size, _, facts⟩ := latest_from _ rfl start
  have small : (events.val[j]).key.origin_node.val < blank.val.length := by
    rw [← size, owner]; exact (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨m, eq, le⟩ := facts j _ (by simp) (List.getElem?_eq_getElem inside) small
  rw [owner] at eq
  obtain rfl := Option.some.inj (at'.symm.trans eq)
  exact Nat.lt_of_le_of_lt le ((PfcControl.Validated.origin_valid run).1 m rfl)

/-- **Each initial packet that a switch owns lies below that switch's cursor.** -/
theorem Reserved.payloads_below (r : Reserved nodes events packets next) :
    ∀ n ∈ nodes.val, n.kind = .Switch → ∀ p ∈ packets.val,
      p.id.val % nodes.val.length = n.id.val → p.id.val / nodes.val.length < (next n.id).val := by
  intro n mem switch p memP owner
  obtain ⟨maximum, own, count, ⟨transmissions, emissions⟩, controls, _, at', run⟩ := r.accepted n mem
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem memP
  have some' : nodes.len.val ≠ 0 := by
    have := List.length_pos_of_mem mem
    simp only [Slice.len_val, Slice.length]; omega
  have start := r.packets
  unfold validate.pfc.reserve.owned at start
  obtain ⟨blank, make, start⟩ := bound start
  have empty : (core.clone.CloneallocvecVec core.clone.CloneU64).clone (alloc.vec.Vec.new U64) =
      ok (alloc.vec.Vec.new U64) := by
    obtain ⟨s, run, eq⟩ := Protocols.success (Slice.clone_spec (clone := core.clone.CloneU64.clone)
      (s := (alloc.vec.Vec.new U64).slice) (fun _ _ => rfl))
    change (Slice.clone _ _ >>= fun s => ok _) = _
    rw [run, ← eq]
    simp only [bind_tc_ok]
  have fresh : blank.val.length = nodes.len.val := by
    obtain ⟨v, made, _, size⟩ := Protocols.success (alloc.vec.from_elem_global_spec
      (core.clone.CloneallocvecVec core.clone.CloneU64) (alloc.vec.Vec.new U64) nodes.len empty)
    cases same (make.symm.trans made)
    exact size
  have nonzero : nodes.len ≠ 0#usize := fun h => some' (by rw [h]; rfl)
  simp only [nonzero, ↓reduceIte] at start
  obtain ⟨_, facts⟩ := owned_from _ some' fresh rfl start
  obtain ⟨l, s, eq, held, value⟩ := facts j _ (by simp) (List.getElem?_eq_getElem inside)
  simp only [Slice.len_val] at eq value
  have owner' : (packets.val[j]).id.val % nodes.length = n.id.val := owner
  rw [owner'] at eq
  obtain rfl := Option.some.inj (at'.symm.trans eq)
  have := (PfcControl.Validated.origin_valid run).2.1 switch s (by simpa [alloc.vec.Vec.deref] using held)
  rw [value] at this
  exact this

end DispatchProof
