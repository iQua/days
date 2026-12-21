import Proof.Broadcast.Validate

/-!
# Two linear scans of the position index

The sender scan records the one missing rank. The step table is shared
between channels, with a channel tag in place of clearing the table.
No uniqueness of senders or of steps is assumed here.
-/

namespace BroadcastProof

open Aeneas Aeneas.Std Result Protocols RustBroadcast BroadcastSpec

theorem gap_refines (i missing rank : U32) (hi : i.val+1 < 2^32) :
    ∃ out, validate.broadcast.gap i missing rank = ok out ∧
      out.map (·.val) = gap i.val missing.val rank.val := by
  obtain ⟨j,add,hj⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
  simp only [validate.broadcast.gap,add,bind_ok,UScalar.eq_equiv,hj,
    show (1#u32).val = 1 from rfl,gap]
  by_cases same : rank.val = i.val <;> by_cases empty : missing.val = i.val <;>
    by_cases next : rank.val = i.val+1 <;> simp [same,empty,next,hj]

/-- One row extends the sender prefix by one rank and changes the hole. -/
inductive GapScan : List Nat → Nat → Prop where
  | nil : GapScan [] 0
  | snoc {xs m r} {t : U32} (prior : GapScan xs m)
      (run : validate.broadcast.gap (word32 xs.length) (word32 m) (word32 r) = ok (some t)) :
      GapScan (xs ++ [r]) t.val

theorem gap_scan_iff {xs : List Nat} {t : Nat} (size : xs.length < 2^32)
    (ranks : ∀ r ∈ xs, r < 2^32) : GapScan xs t ↔ Prefix xs t := by
  have run {ys : List Nat} {r m : Nat} (short : ys.length + 1 < 2^32) (hr : r < 2^32)
      (hm : m ≤ ys.length) :
      ∃ out, validate.broadcast.gap (word32 ys.length) (word32 m) (word32 r) = ok out ∧
        out.map (·.val) = gap ys.length m r := by
    have len := word32_val (by omega : ys.length < 2^32)
    obtain ⟨out,eq,val⟩ := gap_refines (word32 ys.length) (word32 m) (word32 r) (by rwa [len])
    rw [len,word32_val (by omega : m < 2^32),word32_val hr] at val
    exact ⟨out,eq,val⟩
  constructor
  · intro scan
    induction scan with
    | nil => exact empty_prefix
    | @snoc ys m r t _ step ih =>
      simp only [List.length_append,List.length_cons,List.length_nil] at size
      have prev := ih (by omega) (fun x hx => ranks x (List.mem_append_left _ hx))
      obtain ⟨out,eq,val⟩ := run size (ranks r (by simp)) prev.bound
      rw [step,Result.ok.injEq] at eq
      rw [←eq] at val
      exact extend_prefix prev val.symm
  · intro valid
    induction xs using List.reverseRecOn generalizing t with
    | nil =>
      have := valid.bound
      have : t = 0 := Nat.eq_zero_of_le_zero this
      exact this.symm ▸ GapScan.nil
    | append_singleton ys r ih =>
      simp only [List.length_append,List.length_cons,List.length_nil] at size
      obtain ⟨prev,step⟩ := shorten_prefix valid
      obtain ⟨out,eq,val⟩ := run size (ranks r (by simp)) prev.bound
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp (val.trans step)
      rw [hv] at eq
      exact .snoc (ih (by omega) (fun x hx => ranks x (List.mem_append_left _ hx)) prev) eq

structure IndexedRow where
  stage : Stage
  source : U64
  target : U64
  bytes : U64
  transport : Option Bool
  localCount : U32
  inbound : Option Stage

def IndexedRow.edge (x : IndexedRow) := importedEdge x.stage

def Passed (channels previous : U32) (x : IndexedRow) : Prop :=
  validate.broadcast.policy x.stage = ok true ∧
  validate.broadcast.row x.stage channels previous = ok true ∧
  (validate.broadcast.entry x.stage = ok true ∨
    (validate.broadcast.entry x.stage = ok false ∧
      validate.broadcast.relay x.stage x.localCount x.inbound = ok true))

structure Ready (c : Nat) (x : IndexedRow) : Prop where
  tag : x.stage.phase = .Broadcast
  policy : Policy x.stage
  channel : x.stage.channel.val < c
  stripe : (x.stage.chunk_offset_bytes.val,x.stage.chunk_bytes.val) =
    BroadcastSpec.stripe x.stage.declared_total_bytes.val c x.stage.channel.val
  relay : x.stage.step.val ≠ 1 → Prior x.stage x.localCount x.inbound

theorem passed_iff (channels previous : U32) (x : IndexedRow) :
    Passed channels previous x ↔ previous ≠ x.stage.channel ∧ Ready channels.val x := by
  simp only [Passed,policy_iff,row_iff,entry_refines,relay_iff,Result.ok.injEq,
    decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨tag,policy⟩,⟨bound,fresh,chunk⟩,gate⟩
    exact ⟨fresh,tag,policy,bound,chunk,fun ne => (gate.resolve_left ne).2⟩
  · rintro ⟨fresh,h⟩
    refine ⟨⟨h.tag,h.policy⟩,⟨h.channel,fresh,h.stripe⟩,?_⟩
    by_cases first : x.stage.step.val = 1
    · exact Or.inl first
    · exact Or.inr ⟨first,h.relay first⟩

abbrev Marks := Nat → U32
abbrev Columns := Nat → List IndexedRow

inductive Tagged (channels k : U32) : Marks → List IndexedRow → Marks → Prop where
  | nil (first) : Tagged channels k first [] first
  | cons {first : Marks} {x : IndexedRow} {tail final}
      (tag : x.stage.channel = k)
      (check : Passed channels (first x.edge.step) x)
      (rest : Tagged channels k (Function.update first x.edge.step k) tail final) :
      Tagged channels k first (x::tail) final

variable {first final : Marks} {channels k : U32} {rows : List IndexedRow}

theorem Tagged.changed (run : Tagged channels k first rows final) (j : Nat) :
    final j = first j ∨ final j = k := by
  induction run with
  | nil => exact Or.inl rfl
  | @cons first x tail final tag check rest ih =>
    rcases ih with old|hit
    · rw [old]
      by_cases eq : j = x.edge.step <;> simp [eq]
    · exact Or.inr hit

def prepared (channels k : U32) (rows : List IndexedRow) : Prop :=
  (rows.map (fun x => x.edge.step)).Nodup ∧
    ∀ x ∈ rows, x.stage.channel = k ∧ Ready channels.val x

theorem tagged_iff :
    (∃ final, Tagged channels k first rows final) ↔
      prepared channels k rows ∧ ∀ x ∈ rows, first x.edge.step ≠ k := by
  induction rows generalizing first with
  | nil => exact ⟨fun _ => by simp [prepared],fun _ => ⟨_,.nil _⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨_,run⟩
      cases run with
      | cons tag check rest =>
        obtain ⟨⟨unique,ok⟩,unused⟩ := ih.mp ⟨_,rest⟩
        obtain ⟨fresh,ready⟩ := (passed_iff _ _ _).mp check
        rw [tag] at fresh
        have diff (y : IndexedRow) (hy : y ∈ xs) : y.edge.step ≠ x.edge.step :=
          fun eq => unused y hy (by simp [eq])
        refine ⟨⟨List.nodup_cons.mpr ⟨?_,unique⟩,List.forall_mem_cons.mpr ⟨⟨tag,ready⟩,ok⟩⟩,
          List.forall_mem_cons.mpr ⟨fresh,?_⟩⟩
        · intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          exact diff y hy eq
        · intro y hy
          simpa only [Function.update_of_ne (diff y hy)] using unused y hy
    · rintro ⟨⟨unique,ok⟩,unused⟩
      obtain ⟨head,tail⟩ := List.nodup_cons.mp unique
      obtain ⟨⟨tag,ready⟩,rest⟩ := List.forall_mem_cons.mp ok
      obtain ⟨fresh,more⟩ := List.forall_mem_cons.mp unused
      obtain ⟨final,run⟩ := (ih (first := Function.update first x.edge.step k)).mpr
        ⟨⟨tail,rest⟩,by
          intro y hy
          have diff : y.edge.step ≠ x.edge.step :=
            fun eq => head (List.mem_map.mpr ⟨y,hy,eq⟩)
          rw [Function.update_of_ne diff]; exact more y hy⟩
      exact ⟨final,.cons tag ((passed_iff _ _ _).mpr ⟨by rwa [tag],ready⟩) run⟩

inductive Visit (channels : U32) (cols : Columns) : Marks → List Nat → Marks → Prop where
  | nil (first : Marks) : Visit channels cols first [] first
  | cons {first : Marks} {j : Nat} {rest : List Nat} {mid final : Marks}
      (run : Tagged channels (word32 j) first (cols j) mid)
      (more : Visit channels cols mid rest final) : Visit channels cols first (j::rest) final

private theorem visit_iff {cols : Columns} {ks : List Nat}
    (nd : ks.Nodup) (bounds : ∀ k ∈ ks, k < channels.val)
    (unused : ∀ k ∈ ks, ∀ step, first step ≠ word32 k) :
    (∃ final, Visit channels cols first ks final) ↔
      ∀ k ∈ ks, prepared channels (word32 k) (cols k) := by
  induction ks generalizing first with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨_,.nil _⟩⟩
  | cons i ks ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨bound,other⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨fresh,more⟩ := List.forall_mem_cons.mp unused
    have next {mid} (step : Tagged channels (word32 i) first (cols i) mid) :
        ∀ k ∈ ks, ∀ j, mid j ≠ word32 k := by
      intro k hk j eq
      rcases step.changed j with old|hit
      · exact more k hk j (old.symm.trans eq)
      have same := congrArg (fun x : U32 => x.val) (hit.symm.trans eq)
      have lt := other k hk
      rw [word32_val (by scalar_tac : i < 2^32),word32_val (by scalar_tac : k < 2^32)] at same
      exact head (same.symm ▸ hk)
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_,run⟩
      cases run with
      | cons step rest =>
        exact ⟨(tagged_iff.mp ⟨_,step⟩).1,(ih tail other (next step)).mp ⟨_,rest⟩⟩
    · rintro ⟨prep,later⟩
      obtain ⟨mid,step⟩ := (tagged_iff (first := first)).mpr ⟨prep,fun _ _ => fresh _⟩
      obtain ⟨final,rest⟩ := (ih tail other (next step)).mpr later
      exact ⟨_,.cons step rest⟩

theorem visited_iff (channels : U32) (cols : Columns) :
    (∃ final, Visit channels cols (fun _ => core.num.U32.MAX) (List.range channels.val) final) ↔
      ∀ k < channels.val, prepared channels (word32 k) (cols k) := by
  rw [visit_iff List.nodup_range (fun _ hk => List.mem_range.mp hk)]
  · simp
  intro k hk step eq
  have lt := List.mem_range.mp hk
  have same := congrArg (fun x : U32 => x.val) eq
  rw [Admission.max32,word32_val (by scalar_tac : k < 2^32)] at same
  scalar_tac

end BroadcastProof
