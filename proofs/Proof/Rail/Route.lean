import Proof.Rail.Select

/-! Switch paths become directed physical links, for any routing policy. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

/-- The physical node a key names. -/
def node : scenario.ids.PhysicalNodeKey → Node
  | .Host h => .host h.val
  | .Switch s => .switch s.val

/-- The directed physical link a key names. -/
def keyVal (key : scenario.ids.LinkKey) : Node × Node := (node key.source, node key.target)

/-- The dense-ID lookup boundary: for every key naming a link in `dom`, the lookup returns an
identity that is a function of the key. Other keys may fail (the shipped map panics). -/
def Lookup {L I : Type} (Inst : scenario.compile.routes.Links L I) (links : L)
    (id : scenario.ids.LinkKey → I) (dom : Node × Node → Prop) : Prop :=
  ∀ key, dom (keyVal key) → Inst.link links key = ok (id key)

/-- A switch reader that returns a fixed topology index for each switch. -/
def Reads {S : Type} (Inst : scenario.compile.routes.Switch S) (ix : S → U64) : Prop :=
  ∀ s, Inst.index s = ok (ix s)

theorem hops_length : ∀ xs : List Nat, (hops xs).length = xs.length - 1
  | _ :: b :: rest => by simp [hops, hops_length (b :: rest)]
  | [_] => rfl
  | [] => rfl

theorem hops_drop (xs : List Nat) (i : Nat) (hi : i + 1 < xs.length) :
    hops (xs.drop i) = (.switch xs[i], .switch xs[i + 1]) :: hops (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [hops]

private theorem route_loop {L S I : Type} (LI : scenario.compile.routes.Links L I)
    (SI : scenario.compile.routes.Switch S) (links : L) (id : scenario.ids.LinkKey → I)
    (dom : Node × Node → Prop) (hl : Lookup LI links id dom) (ix : S → U64) (hs : Reads SI ix)
    (switches : Slice S) (route : alloc.vec.Vec I) (hop : Usize) (h1 : 1 ≤ hop.val)
    (h2 : hop.val ≤ switches.length)
    (room : route.val.length + switches.length - hop.val < Usize.max)
    (hdom : ∀ l ∈ hops ((switches.val.map fun s => (ix s).val).drop (hop.val - 1)), dom l) :
    ∃ r, scenario.compile.routes.image_route_loop LI SI links switches route hop = ok r ∧
      ∃ keys : List scenario.ids.LinkKey, r.val = route.val ++ keys.map id ∧
        keys.map keyVal = hops ((switches.val.map fun s => (ix s).val).drop (hop.val - 1)) := by
  rw [scenario.compile.routes.image_route_loop.eq_def]
  have lenv : (Slice.len switches).val = switches.length := by simp [Slice.length]
  by_cases lt : hop.val < switches.length
  · have lt' : hop < Slice.len switches := by scalar_tac
    obtain ⟨i1, hi1, i1v, _⟩ := success (Usize.sub_spec (x := hop) (y := 1#usize) (by simp; omega))
    simp at i1v
    obtain ⟨t, ht, tv⟩ := success (Slice.index_usize_spec switches i1 (by omega))
    obtain ⟨t1, ht1, t1v⟩ := success (Slice.index_usize_spec switches hop lt)
    let key : scenario.ids.LinkKey :=
      { source := .Switch (ix t), target := .Switch (ix t1) }
    obtain ⟨r1, hr1, r1v⟩ := success (alloc.vec.Vec.push_spec route (id key) (by omega))
    obtain ⟨h1', hh1, h1v⟩ := success (Usize.add_spec (x := hop) (y := 1#usize) (by
      have := switches.property; simp [Slice.length] at this lt ⊢; scalar_tac))
    simp at h1v
    have dec : switches.length - h1'.val < switches.length - hop.val := by omega
    have room' : r1.val.length + switches.length - h1'.val < Usize.max := by
      rw [r1v, h1v, List.length_append, List.length_singleton]; omega
    have len : (switches.val.map fun s => (ix s).val).length = switches.length := by
      simp [Slice.length]
    have split := hops_drop (switches.val.map fun s => (ix s).val) i1.val (by rw [len]; omega)
    rw [show hop.val - 1 = i1.val by omega, split] at hdom
    obtain ⟨r, run, keys, rv, kv⟩ := route_loop LI SI links id dom hl ix hs switches r1 h1'
      (by omega) (by omega) room' (by
        rw [show h1'.val - 1 = i1.val + 1 by omega]
        exact fun l hl => hdom l (List.mem_cons_of_mem _ hl))
    have kval : keyVal key = (.switch (switches.val.map fun s => (ix s).val)[i1.val],
        .switch (switches.val.map fun s => (ix s).val)[i1.val + 1]) := by
      simp [keyVal, node, key, tv, t1v, show i1.val + 1 = hop.val by omega]
    have hk : LI.link links key = ok (id key) := hl key (by rw [kval]; exact hdom _ (by simp))
    unfold Reads at hs
    refine ⟨r, ?_, key :: keys, ?_, ?_⟩
    · dsimp only [key] at hr1 hk
      simp only [lt', ↓reduceIte, hi1, bind_ok, ht, hs, ht1, hk, hr1, hh1, run]
    · rw [rv, r1v]; simp
    · rw [show hop.val - 1 = i1.val by omega, split]
      simp only [List.map_cons, kv, kval, show h1'.val - 1 = i1.val + 1 by omega]
  · have ge : ¬ hop < Slice.len switches := by scalar_tac
    refine ⟨route, by simp only [ge, ↓reduceIte], [], by simp, ?_⟩
    have eq : hop.val = switches.length := by omega
    have len : (switches.val.map fun s => (ix s).val).length = switches.length := by
      simp [Slice.length]
    rw [eq]
    rw [List.drop_eq_getElem_cons (by rw [len]; omega)]
    rw [List.drop_eq_nil_of_le (by rw [len]; omega)]
    simp [hops]
termination_by switches.length - hop.val
decreasing_by simpa [Slice.length] using dec

/-- `image_route` links the source host to the first switch, every switch hop, and the last
switch to the target host, each by its dense identity. -/
theorem image_route_refines {L S I : Type} (LI : scenario.compile.routes.Links L I)
    (SI : scenario.compile.routes.Switch S) (links : L) (id : scenario.ids.LinkKey → I)
    (dom : Node × Node → Prop) (hl : Lookup LI links id dom) (ix : S → U64) (hs : Reads SI ix)
    (source target : U64) (switches : Slice S) (hne : 0 < switches.length)
    (room : switches.length < Usize.max)
    (hdom : ∀ l ∈ RailSpec.links source.val target.val (switches.val.map fun s => (ix s).val),
      dom l) :
    ∃ v, scenario.compile.routes.image_route LI SI links source target switches = ok v ∧
      ∃ keys : List scenario.ids.LinkKey, v.val = keys.map id ∧
        keys.map keyVal = RailSpec.links source.val target.val
          (switches.val.map fun s => (ix s).val) := by
  have lenv : (Slice.len switches).val = switches.length := by simp [Slice.length]
  have len : (switches.val.map fun s => (ix s).val).length = switches.length := by
    simp [Slice.length]
  obtain ⟨n1, hn1, n1v⟩ := success (Usize.add_spec (x := Slice.len switches) (y := 1#usize)
    (by rw [lenv]; simp; omega))
  obtain ⟨t, ht, tv⟩ := success (Slice.index_usize_spec switches 0#usize (by simp; omega))
  obtain ⟨l1, hl1, l1v, _⟩ := success (Usize.sub_spec (x := Slice.len switches) (y := 1#usize)
    (by rw [lenv]; have := hne; simp [Slice.length] at this ⊢; omega))
  obtain ⟨t2, ht2, t2v⟩ := success (Slice.index_usize_spec switches l1 (by rw [l1v, lenv]; simp; omega))
  have head : (switches.val.map fun s => (ix s).val).head? = some (ix t).val := by
    rw [List.head?_eq_getElem?]
    simp [tv]
    rw [List.getElem?_eq_getElem (by simp [Slice.length] at hne; omega)]
    simp
  have last : (switches.val.map fun s => (ix s).val).getLast? = some (ix t2).val := by
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_map]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [Slice.length] at hne ⊢; omega)]
    simp [t2v, l1v, lenv, Slice.length]
  have whole : RailSpec.links source.val target.val (switches.val.map fun s => (ix s).val) =
      (.host source.val, .switch (ix t).val) :: hops (switches.val.map fun s => (ix s).val) ++
        [(.switch (ix t2).val, .host target.val)] := by
    simp only [RailSpec.links, head, last]
  rw [whole] at hdom
  let up : scenario.ids.LinkKey := { source := .Host source, target := .Switch (ix t) }
  let down : scenario.ids.LinkKey := { source := .Switch (ix t2), target := .Host target }
  have hup : LI.link links up = ok (id up) := hl up (hdom _ (by simp [keyVal, node, up]))
  have hdown : LI.link links down = ok (id down) := hl down (hdom _ (by simp [keyVal, node, down]))
  obtain ⟨r1, hr1, r1v⟩ := success (alloc.vec.Vec.push_spec
    (alloc.vec.Vec.with_capacity I n1) (id up) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  obtain ⟨r2, run, keys, r2v, kv⟩ := route_loop LI SI links id dom hl ix hs switches r1 1#usize
    (by simp) (by have := hne; simp [Slice.length] at this ⊢; omega)
    (by rw [r1v]; simp [alloc.vec.Vec.with_capacity]; omega)
    (fun l hl => hdom l (by simp only [show (1#usize : Usize).val - 1 = 0 from rfl,
      List.drop_zero] at hl; simp [hl]))
  unfold Reads at hs
  obtain ⟨v, hv, vv⟩ := success (alloc.vec.Vec.push_spec r2 (id down) (by
    rw [r2v, r1v]
    have : keys.length = switches.length - 1 := by
      have := congrArg List.length kv
      simp only [List.length_map] at this
      rw [this, hops_length]
      simp [Slice.length]
    simp [alloc.vec.Vec.with_capacity]; omega))
  refine ⟨v, ?_, up :: keys ++ [down], ?_, ?_⟩
  · dsimp only [up] at hr1 hup
    dsimp only [down] at hv hdown
    simp only [scenario.compile.routes.image_route, hn1, bind_ok, ht, hs, hup, hr1, run, hl1, ht2,
      hdown, hv]
  · rw [vv, r2v, r1v]; simp [alloc.vec.Vec.with_capacity]
  · rw [whole]
    simp only [List.map_cons, List.map_append, List.map_nil, kv]
    simp [keyVal, node, up, down]

end RailProof
