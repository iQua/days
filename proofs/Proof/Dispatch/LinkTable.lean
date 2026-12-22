import Proof.Dispatch.ChannelTable

/-! # The link and flow tables

Lookups in the node table, and what the shipped checks of the link and flow
tables establish: an ID is its position, and a link joins two declared nodes at
a positive rate. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

/-- A bound computation that succeeds ran its first step successfully. -/
private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (h : (m >>= f) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

private theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this
  calc x.val < 2 ^ System.Platform.numBits := this
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
        (by cases System.Platform.numBits_eq <;> simp_all)

private theorem cast_usize (x : U64) (y : Usize) (h : x.val < y.val) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := y.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this ⊢
  omega

theorem node_at_some {nodes : Slice Descriptor} {id : event.NodeId} {n : Descriptor}
    (found : validate.structure.node_at nodes id = ok (some n)) :
    n ∈ nodes.val ∧ n.id = id := by
  unfold validate.structure.node_at at found
  simp only [Slice.len, lift, bind_ok] at found
  split at found
  · rename_i below
    have bound : id.val < nodes.val.length := by
      have := cast_u64 nodes.len
      simp only [UScalar.lt_equiv] at below
      simpa [this] using below
    have cv := cast_usize id nodes.len (by simpa using bound)
    obtain ⟨x, get, xv⟩ := Protocols.success
      (Slice.index_usize_spec nodes (UScalar.cast .Usize id) (by rw [cv]; exact bound))
    simp only [get, bind_ok, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at found
    split at found
    · rename_i same
      have : x = n := by simpa using found
      subst this
      refine ⟨?_, by simpa using same⟩
      rw [xv]
      exact List.getElem_mem _
    · simp at found
  · simp at found

/-! ## The link table -/

theorem link_ids_loop_dense (links : Slice RustTime.image.LinkDescriptor) (count : U64) :
    ∀ (n : Nat) (i : Usize), links.val.length - i.val = n →
      validate.structure.link_ids_loop links count i = ok (.Ok ()) →
      ∀ j (h : j < links.val.length), i.val ≤ j → (links.val[j]).id.val = j := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j h hj
    omega
  | succ n ih =>
    intro i hn run j h hj
    have lt : i.val < links.val.length := by omega
    rw [validate.structure.link_ids_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec links i lt)
    simp only [get, bind_ok, lift] at run
    have c := cast_u64 i
    split at run
    · simp at run
    split at run
    · simp at run
    split at run
    · simp at run
    rename_i below above differ
    have same : x.id.val = i.val := by simpa [c] using differ
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok] at run
    by_cases at_i : j = i.val
    · subst at_i
      rw [← xv]; exact same
    · exact ih i1 (by omega) run j h (by omega)

/-- A successful link-ID check: every link's ID is its position. -/
theorem link_ids_dense {links : Slice RustTime.image.LinkDescriptor}
    (ok_ids : validate.structure.link_ids links = ok (.Ok ())) :
    ∀ j (h : j < links.val.length), (links.val[j]).id.val = j := by
  unfold validate.structure.link_ids at ok_ids
  simp only [lift, bind_ok] at ok_ids
  intro j h
  exact link_ids_loop_dense links _ _ 0#usize rfl ok_ids j h (by simp)

/-- What the endpoint and rate checks establish about one link. -/
structure LinkFacts (nodes : List Descriptor) (l : RustTime.image.LinkDescriptor) : Prop where
  source : ∃ n ∈ nodes, n.id = l.source
  target : ∃ n ∈ nodes, n.id = l.target
  rate : 0 < l.rate_bps.val

theorem links_loop_facts (nodes : Slice Descriptor) (links : Slice RustTime.image.LinkDescriptor) :
    ∀ (n : Nat) (i : Usize), links.val.length - i.val = n →
      validate.structure.links_loop nodes links i = ok (.Ok ()) →
      ∀ j (h : j < links.val.length), i.val ≤ j → LinkFacts nodes.val (links.val[j]) := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j h hj
    omega
  | succ n ih =>
    intro i hn run j h hj
    have lt : i.val < links.val.length := by omega
    rw [validate.structure.links_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec links i lt)
    simp only [get, bind_ok] at run
    obtain ⟨s, hs, run⟩ := bind_eq_ok run
    rcases s with _ | source
    · simp [core.option.Option.is_none] at run
    simp only [core.option.Option.is_none] at run
    obtain ⟨t, ht, run⟩ := bind_eq_ok run
    rcases t with _ | target
    · simp at run
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
    split at run
    · simp at run
    rename_i rate
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok] at run
    by_cases at_i : j = i.val
    · subst at_i
      rw [← xv]
      exact ⟨⟨source, node_at_some hs⟩, ⟨target, node_at_some ht⟩, by scalar_tac⟩
    · exact ih i1 (by omega) run j h (by omega)

/-! ## The flow table -/

theorem flow_ids_loop_dense (flows : Slice RustTime.image.FlowDescriptor) (count : U64) :
    ∀ (n : Nat) (i : Usize), flows.val.length - i.val = n →
      validate.structure.flow_ids_loop flows count i = ok (.Ok ()) →
      ∀ j (h : j < flows.val.length), i.val ≤ j → (flows.val[j]).id.val = j := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j h hj
    omega
  | succ n ih =>
    intro i hn run j h hj
    have lt : i.val < flows.val.length := by omega
    rw [validate.structure.flow_ids_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec flows i lt)
    simp only [get, bind_ok, lift] at run
    have c := cast_u64 i
    split at run
    · simp at run
    split at run
    · simp at run
    split at run
    · simp at run
    rename_i below above differ
    have same : x.id.val = i.val := by simpa [c] using differ
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok] at run
    by_cases at_i : j = i.val
    · subst at_i
      rw [← xv]; exact same
    · exact ih i1 (by omega) run j h (by omega)

/-- A successful flow-ID check: every flow's ID is its position. -/
theorem flow_ids_dense {flows : Slice RustTime.image.FlowDescriptor}
    (ok_ids : validate.structure.flow_ids flows = ok (.Ok ())) :
    ∀ j (h : j < flows.val.length), (flows.val[j]).id.val = j := by
  unfold validate.structure.flow_ids at ok_ids
  simp only [lift, bind_ok] at ok_ids
  intro j h
  exact flow_ids_loop_dense flows _ _ 0#usize rfl ok_ids j h (by simp)

theorem flow_ids_unique {flows : Slice RustTime.image.FlowDescriptor}
    (ok_ids : validate.structure.flow_ids flows = ok (.Ok ())) :
    (flows.val.map (·.id.val)).Nodup := by
  have : flows.val.map (·.id.val) = List.range flows.val.length := by
    apply List.ext_getElem (by simp)
    intro j h _
    simp only [List.getElem_map, List.getElem_range]
    exact flow_ids_dense ok_ids j (by simpa using h)
  rw [this]
  exact List.nodup_range

end DispatchProof
