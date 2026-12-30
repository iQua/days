import Proof.Endpoints.RankTable

namespace RankProof

open Aeneas Aeneas.Std Result alloc.vec
open RustEndpoints.scenario.compile RustEndpoints.scenario.compile.roce_keys
open KeyProof (roceWords trafficKind traffic)

def slot : TrafficKind → Option Nat
  | .Roce i => some i.val
  | _ => none

def erase : TrafficKind → TrafficKind
  | .Roce _ => .Roce 0#u64
  | k => k

/-- A total description of the new kind. Every RoCE lookup below succeeds. -/
def update (rank : Vec U64) : TrafficKind → TrafficKind
  | .Roce i => .Roce (rank.val[i.val]?.getD i)
  | k => k

variable {recorded sorted : List RoceTrafficKey} {rank : Vec U64}

private theorem addressed {k : TrafficKind} (present : (trafficKind recorded k).isSome) :
    ∀ i, slot k = some i → i < recorded.length := by
  intro i eq
  cases k <;> simp only [slot, Option.some.injEq] at eq
  all_goals try contradiction
  subst i
  simp only [trafficKind, Option.isSome_map] at present
  obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp present
  exact (List.getElem?_eq_some_iff.mp (Option.filter_eq_some_iff.mp selected).1).choose

private theorem remap_one
    (ranking : RankSpec.Ranking roceWords recorded sorted (rank.val.map (·.val)))
    (k : TrafficKind) (valid : ∀ i, slot k = some i → i < recorded.length) :
    remap k rank.deref = ok (update rank k) ∧
    slot (update rank k) = (slot k).bind (fun i => (rank.val.map (·.val))[i]?) ∧
    trafficKind sorted (update rank k) = trafficKind recorded k := by
  cases k with
  | Constant => exact ⟨rfl, rfl, rfl⟩
  | Tcp t sack => cases t <;> cases sack <;> exact ⟨rfl, rfl, rfl⟩
  | Roce i =>
    have found := List.getElem?_eq_getElem (valid i.val rfl)
    obtain ⟨_, at_i, at_j, _⟩ := ranking.lookup _ _ found
    rw [List.getElem?_map] at at_i
    obtain ⟨j, value, rfl⟩ := Option.map_eq_some_iff.mp at_i
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp value
    have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by scalar_tac)
    have idx : (UScalar.cast .Usize i).val < rank.deref.length := by
      change (UScalar.cast .Usize i).val < rank.deref.val.length
      rwa [cast, deref_val]
    obtain ⟨_, read, rfl⟩ := Protocols.success
      (Slice.index_usize_spec rank.deref (UScalar.cast .Usize i) idx)
    have actual : rank.deref.val[(UScalar.cast .Usize i).val] = j := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem idx, cast, deref_val, value]
    rw [actual] at read
    simp [remap, update, lift, read, slot, value, trafficKind, at_j, found]

theorem traffic_update
    (ranking : RankSpec.Ranking roceWords recorded sorted (rank.val.map (·.val)))
    (t : TrafficKey) (valid : (traffic recorded t).isSome) :
    traffic sorted { t with kind := update rank t.kind } = traffic recorded t := by
  simp only [traffic, Option.isSome_map] at valid
  simp only [traffic, (remap_one ranking t.kind (addressed valid)).2.2]

variable {D : Type}

/-- The three extracted loops have the same step with different structure updates. -/
def Step (get : D → TrafficKey) (put : D → TrafficKind → D)
    (loop : Slice D → Vec U64 → Usize → Result (Slice D)) : Prop :=
  ∀ s rank i, loop s rank i = do
    if i < s.len then
      let (d, back) ← Slice.index_mut_usize s i
      let k ← remap (get d).kind rank.deref
      let next ← i + 1#usize
      loop (back (put d k)) rank next
    else ok s

def rewrite (get : D → TrafficKey) (put : D → TrafficKind → D)
    (rank : Vec U64) (d : D) : D :=
  put d (update rank (get d).kind)

private theorem rewrite_from (get : D → TrafficKey) (put : D → TrafficKind → D)
    (loop : Slice D → Vec U64 → Usize → Result (Slice D)) (step : Step get put loop)
    (ranking : RankSpec.Ranking roceWords recorded sorted (rank.val.map (·.val)))
    (s : Slice D) (i : Usize) (done todo : List D)
    (state : s.val = done ++ todo) (index : i.val = done.length)
    (valid : ∀ d ∈ todo, ∀ j, slot (get d).kind = some j → j < recorded.length) :
    ∃ out, loop s rank i = ok out ∧
      out.val = done ++ todo.map (rewrite get put rank) := by
  induction todo generalizing done s i with
  | nil =>
    have stop : ¬i < s.len := by
      rw [UScalar.lt_equiv, Slice.len_val, index]
      change ¬done.length < s.val.length
      simp [state]
    rw [step, ite_eq_right stop]
    exact ⟨s, rfl, state⟩
  | cons d ds ih =>
    have idx : i.val < s.length := by
      change i.val < s.val.length
      simp [state, index]
    have lt : i < s.len := by rwa [UScalar.lt_equiv, Slice.len_val]
    obtain ⟨⟨x, back⟩, read, rfl, rfl⟩ :=
      Protocols.success (Slice.index_mut_usize_spec s i idx)
    have head : s.val[i.val]'idx = d := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem idx, state, index,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have mapped := (remap_one ranking (get d).kind (valid d List.mem_cons_self)).1
    obtain ⟨next, add, val⟩ := Protocols.success
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at val
    let d' := rewrite get put rank d
    have updated : (s.set i d').val = (done ++ [d']) ++ ds := by
      rw [Slice.set_val_eq, state, index, List.set_append_right _ _ (Nat.le_refl _)]
      simp
    obtain ⟨out, run, result⟩ := ih (s.set i d') next (done ++ [d']) updated
      (by simp [val, index]) (fun x mem => valid x (List.mem_cons_of_mem _ mem))
    refine ⟨out, ?_, ?_⟩
    · simp only [step s rank i, lt, ↓reduceIte, read, bind_ok, uncurry, head, mapped, add]
      exact run
    · simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
        using result


def getSlot (get : D → TrafficKey) (d : D) : Option Nat := slot (get d).kind

def fields (get : D → TrafficKey) (put : D → TrafficKind → D) (d : D) : D :=
  put d (erase (get d).kind)

/-- Every declaration with an in-bounds RoCE slot can be rewritten. This
includes SACK and PLB keys without a fixed-route manifest. -/
theorem rewrite_slots (get : D → TrafficKey) (put : D → TrafficKind → D)
    (getPut : ∀ d k, (get (put d k)).kind = k)
    (putPut : ∀ d k j, put (put d k) j = put d j)
    (loop : Slice D → Vec U64 → Usize → Result (Slice D)) (step : Step get put loop)
    (ranking : RankSpec.Ranking roceWords recorded sorted (rank.val.map (·.val)))
    (s : Slice D) (valid : RankSpec.Valid (getSlot get) recorded s.val) :
    ∃ out, loop s rank 0#usize = ok out ∧ out.val = s.val.map (rewrite get put rank) ∧
      RankSpec.Rewritten (getSlot get) (fields get put) (rank.val.map (·.val)) s.val out.val := by
  obtain ⟨out, run, result⟩ := rewrite_from get put loop step ranking s 0#usize [] s.val
    rfl rfl valid
  change out.val = s.val.map (rewrite get put rank) at result
  refine ⟨out, run, result, ?_, ?_⟩
  · rw [result, List.map_map]
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_apply, fields, rewrite, getPut, putPut]
    cases (get d).kind <;> rfl
  · rw [result, List.map_map]
    apply List.map_congr_left
    intro d mem
    simp only [Function.comp_apply, getSlot, rewrite, getPut]
    exact (remap_one ranking (get d).kind (valid d mem)).2.1

theorem valid_slots (get : D → TrafficKey) (ds : List D)
    (valid : ∀ d ∈ ds, (traffic recorded (get d)).isSome) :
    RankSpec.Valid (getSlot get) recorded ds := by
  intro d mem
  have present := valid d mem
  simp only [traffic, Option.isSome_map] at present
  exact addressed present

/-- The manifest's decoding condition supplies the required slot bounds. -/
theorem rewrite_loop (get : D → TrafficKey) (put : D → TrafficKind → D)
    (getPut : ∀ d k, (get (put d k)).kind = k)
    (putPut : ∀ d k j, put (put d k) j = put d j)
    (loop : Slice D → Vec U64 → Usize → Result (Slice D)) (step : Step get put loop)
    (ranking : RankSpec.Ranking roceWords recorded sorted (rank.val.map (·.val)))
    (s : Slice D) (valid : ∀ d ∈ s.val, (traffic recorded (get d)).isSome) :
    ∃ out, loop s rank 0#usize = ok out ∧ out.val = s.val.map (rewrite get put rank) ∧
      RankSpec.Rewritten (getSlot get) (fields get put) (rank.val.map (·.val)) s.val out.val := by
  exact rewrite_slots get put getPut putPut loop step ranking s (valid_slots get _ valid)

/-- When there is no table and all references resolve, no slot is present. -/
theorem no_slots (get : D → TrafficKey) (put : D → TrafficKind → D) (ds : List D)
    (valid : RankSpec.Valid (getSlot get) ([] : List RoceTrafficKey) ds) :
    RankSpec.Rewritten (getSlot get) (fields get put) [] ds ds := by
  refine ⟨rfl, List.map_congr_left ?_⟩
  intro d mem
  cases h : getSlot get d with
  | none => rfl
  | some i => exact (Nat.not_lt_zero i (valid d mem i h)).elim

end RankProof
