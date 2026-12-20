import Proof.Collective.Expand

/-! `CollectiveLayout::of`: the layout a collective's expansion reads agrees with the spec. Explicit
channels become their rings and the inverse positions, a uniform all-to-all gets `⌊S/n⌋` off the
diagonal, and a seeded one the matrix the boundary returns. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

/-- The ranks of a Rust ring. -/
def ranksOf (ring : alloc.vec.Vec U32) : List Nat := ring.val.map (·.val)

theorem range_orders (n : Nat) : orders n (List.range n) := List.Perm.refl _

theorem posOf_range {n r : Nat} (hr : r < n) : posOf (List.range n) r = r := by
  have h := posOf_rankAt (range_orders n) hr
  rwa [rankAt_eq (range_orders n) hr, List.getElem_range] at h

theorem rankAt_range {n p : Nat} (hp : p < n) : rankAt (List.range n) p = p := by
  rw [rankAt_eq (range_orders n) hp, List.getElem_range]

/-- The identity layout reads channel 0 as the ranks in order. -/
theorem identity_channel (layout : Layout) (hr : layout.rings.val = []) (hp : layout.positions.val = [])
    (n : Nat) : ChannelIs layout 0#usize (List.range n) n := by
  constructor
  · intro r hrn
    refine ⟨r, ?_, (posOf_range hrn).symm⟩
    simp [scenario.compile.stages.CollectiveLayout.position, alloc.vec.Vec.len, hp]
  · intro p hpn
    refine ⟨p, ?_, (rankAt_range hpn).symm⟩
    simp [scenario.compile.stages.CollectiveLayout.rank_at, alloc.vec.Vec.len, hr]

private theorem bang_set_self {α} [Inhabited α] (l : List α) {i : Nat} (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  simp [h]

private theorem bang_set_ne {α} [Inhabited α] (l : List α) {i j : Nat} (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [h]

/-- Writing position `p` at rank `ring[p]` for every remaining position fills the inverse. -/
theorem fill_loop (order : alloc.vec.Vec U32) (ring : List Nat) (n : Nat)
    (hval : ranksOf order = ring) (ho : orders n ring) (hn : n ≤ 2 ^ 31) :
    ∀ (p : Usize) (positions : alloc.vec.Vec U32), p.val ≤ n → positions.length = n →
      (∀ q < p.val, (positions.val[ring[q]!]!).val = q) →
      ∃ out, scenario.compile.stages.ring_positions_loop0_loop0 order positions p = ok out ∧
        out.length = n ∧ ∀ q < n, (out.val[ring[q]!]!).val = q := by
  intro p positions hle hlen hinv
  have olen : order.val.length = n := by
    rw [← orders_length ho, ← hval, ranksOf, List.length_map]
  by_cases hlt : p.val < n
  · have lt : p < alloc.vec.Vec.len order := by
      have : p.val < (alloc.vec.Vec.len order).val := by simp [alloc.vec.Vec.len]; omega
      scalar_tac
    have hidx : order.val[p.val]!.val = ring[p.val]! := by
      rw [← hval, ranksOf]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show p.val < order.val.length by
        omega)]
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec order p (by
      simp [alloc.vec.Vec.length]; omega))
    have rlt : ring[p.val]! < n := by
      have : ring[p.val]! = ring[p.val]'(by rw [orders_length ho]; exact hlt) := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [orders_length ho]; exact hlt)]
      rw [this]; exact (orders_mem ho _).mp (List.getElem_mem _)
    have xval : x.val = ring[p.val]! := by
      rw [xv, ← hidx]; simp [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show p.val < order.val.length by omega)]
    have xcast : (UScalar.cast .Usize x).val = ring[p.val]! := by
      rw [U32.cast_Usize_val_eq, xval]
    obtain ⟨yb, hy, -, hback⟩ := success (alloc.vec.Vec.index_mut_usize_spec positions
      (UScalar.cast .Usize x) (by rw [xcast, hlen]; exact rlt))
    have pcast : (UScalar.cast .U32 p).val = p.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
    obtain ⟨p1, hp1, p1v⟩ := success (Usize.add_spec (x := p) (y := 1#usize) (by simp; scalar_tac))
    simp at p1v
    set positions1 := alloc.vec.Vec.set positions (UScalar.cast .Usize x) (UScalar.cast .U32 p)
    have len1 : positions1.length = n := by simp [positions1, hlen]
    have nodup := orders_nodup ho
    have inv1 : ∀ q < p1.val, (positions1.val[ring[q]!]!).val = q := by
      intro q hq
      have qlt : q < n := by omega
      have getq : ring[q]! = ring[q]'(by rw [orders_length ho]; exact qlt) := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [orders_length ho]; exact qlt)]
      have getp : ring[p.val]! = ring[p.val]'(by rw [orders_length ho]; exact hlt) := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [orders_length ho]; exact hlt)]
      have rq : ring[q]! < n := by rw [getq]; exact (orders_mem ho _).mp (List.getElem_mem _)
      simp only [positions1, alloc.vec.Vec.set_val_eq, xcast]
      by_cases hqp : q = p.val
      · subst hqp
        rw [bang_set_self _ _ (by simp [alloc.vec.Vec.length] at hlen; omega)]; exact pcast
      · have ne : ring[p.val]! ≠ ring[q]! := by
          rw [getq, getp]; intro h
          exact hqp ((nodup.getElem_inj_iff).mp h).symm
        rw [bang_set_ne _ _ ne]; exact hinv q (by omega)
    obtain ⟨out, hout, olen', oinv⟩ := fill_loop order ring n hval ho hn p1 positions1 (by omega) len1
      inv1
    refine ⟨out, ?_, olen', oinv⟩
    have plen : positions.val.length = n := by simpa [alloc.vec.Vec.length] using hlen
    obtain ⟨z, hz, -⟩ := success (alloc.vec.Vec.index_usize_spec positions (UScalar.cast .Usize x)
      (by have := rlt; rw [← xcast] at this; simp [alloc.vec.Vec.length]; omega))
    rw [scenario.compile.stages.ring_positions_loop0_loop0.eq_def]
    simp [lt, hx, lift, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_usize, hz, hp1]
    exact hout
  · have heq : p.val = n := by omega
    have nlt : ¬ p < alloc.vec.Vec.len order := by
      have : ¬ p.val < (alloc.vec.Vec.len order).val := by
        simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at *; omega
      scalar_tac
    refine ⟨positions, ?_, hlen, fun q hq => hinv q (by omega)⟩
    rw [scenario.compile.stages.ring_positions_loop0_loop0.eq_def]; simp [nlt]
termination_by p => n - p.val
decreasing_by all_goals (simp_wf; (try simp at p1v); omega)

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

/-- `v` lists each rank's position on `ring`. -/
def Inverse (v : alloc.vec.Vec U32) (ring : List Nat) (n : Nat) : Prop :=
  v.val.length = n ∧ ∀ r < n, (v.val[r]!).val = posOf ring r

theorem inverse_of_fill {v : alloc.vec.Vec U32} {ring : List Nat} {n : Nat} (ho : orders n ring)
    (hlen : v.length = n) (h : ∀ q < n, (v.val[ring[q]!]!).val = q) : Inverse v ring n := by
  refine ⟨by simpa [alloc.vec.Vec.length] using hlen, fun r hr => ?_⟩
  have hp := posOf_lt ho hr
  have := h (posOf ring r) hp
  have get : ring[posOf ring r]! = r := by
    have e := rankAt_posOf ho hr
    rw [rankAt_eq ho hp] at e
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show posOf ring r < ring.length by
      rw [orders_length ho]; exact hp), e]
  rwa [get] at this

theorem zero_vec (n : Usize) :
    ∃ v, alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n = ok v ∧ v.length = n.val ∧
      v.val = List.replicate n.val 0#u32 := by
  obtain ⟨v, hv, h1, h2⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n rfl)
  exact ⟨v, hv, h2, h1⟩

/-- Each remaining channel's inverse positions are appended in order. -/
theorem positions_loop (rings : Slice (alloc.vec.Vec U32)) (n : Usize) (hn : n.val ≤ 2 ^ 31)
    (ho : ∀ k < rings.length, orders n.val (ranksOf (rings.val[k]!))) :
    ∀ (channel : Usize) (all : alloc.vec.Vec (alloc.vec.Vec U32)), channel.val ≤ rings.length →
      all.val.length = channel.val →
      ∃ out, scenario.compile.stages.ring_positions_loop0 rings n all channel = ok out ∧
        out.val.length = rings.length ∧
        (∀ k < channel.val, out.val[k]! = all.val[k]!) ∧
        ∀ k, channel.val ≤ k → k < rings.length → Inverse (out.val[k]!) (ranksOf (rings.val[k]!)) n.val := by
  intro channel all hle hall
  have rl : rings.length = rings.val.length := rfl
  have rmax : rings.val.length ≤ Usize.max := rings.property
  by_cases hlt : channel.val < rings.length
  · have lt : channel < Slice.len rings := by
      have : channel.val < (Slice.len rings).val := by simp [Slice.len]; simpa [Slice.length] using hlt
      scalar_tac
    obtain ⟨order, hord, ordv⟩ := success (Slice.index_usize_spec rings channel hlt)
    obtain ⟨z, hz, zlen, zv⟩ := zero_vec n
    have hoc := ho channel.val hlt
    have orderk : order = rings.val[channel.val]! := by
      rw [ordv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show channel.val < rings.val.length from hlt)]
    obtain ⟨filled, hfill, flen, finv⟩ := fill_loop order (ranksOf order) n.val rfl
      (by rw [orderk]; exact hoc) hn 0#usize z (by simp) zlen (by simp)
    have hinv : Inverse filled (ranksOf (rings.val[channel.val]!)) n.val := by
      rw [← orderk]; exact inverse_of_fill (by rw [orderk]; exact hoc) flen finv
    obtain ⟨all1, hpush, pv⟩ := success (alloc.vec.Vec.push_spec all filled (by omega))
    obtain ⟨c1, hc1, c1v⟩ := success (Usize.add_spec (x := channel) (y := 1#usize) (by
      simp; omega))
    simp at c1v
    obtain ⟨out, hout, olen, opre, oinv⟩ := positions_loop rings n hn ho c1 all1 (by omega)
      (by rw [pv]; simp; omega)
    refine ⟨out, ?_, olen, ?_, ?_⟩
    · rw [scenario.compile.stages.ring_positions_loop0.eq_def]
      simp [lt, hord, hz, hfill, hpush, hc1]
      exact hout
    · intro k hk
      rw [opre k (by omega), pv]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show k < all.val.length by omega)]
    · intro k hk1 hk2
      by_cases hkc : k = channel.val
      · subst hkc
        rw [opre _ (by omega), pv]
        simpa [List.getElem!_eq_getElem?_getD, hall] using hinv
      · exact oinv k (by omega) hk2
  · have heq : channel.val = rings.length := by omega
    have nlt : ¬ channel < Slice.len rings := by
      have : ¬ channel.val < (Slice.len rings).val := by simp [Slice.len]; simpa [Slice.length] using hlt
      scalar_tac
    refine ⟨all, ?_, by omega, fun k _ => rfl, fun k h1 h2 => by omega⟩
    rw [scenario.compile.stages.ring_positions_loop0.eq_def]; simp [nlt]
termination_by channel => rings.length - channel.val
decreasing_by all_goals (simp_wf; (try simp at c1v); omega)

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

theorem vec_index {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, xv]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem ring_positions_spec (rings : Slice (alloc.vec.Vec U32)) (n : Usize) (hn : n.val ≤ 2 ^ 31)
    (ho : ∀ k < rings.length, orders n.val (ranksOf (rings.val[k]!))) :
    ∃ out, scenario.compile.stages.ring_positions rings n = ok out ∧
      out.val.length = rings.length ∧
      ∀ k < rings.length, Inverse (out.val[k]!) (ranksOf (rings.val[k]!)) n.val := by
  obtain ⟨out, h, olen, -, oinv⟩ := positions_loop rings n hn ho 0#usize
    (alloc.vec.Vec.with_capacity (alloc.vec.Vec U32) (Slice.len rings)) (by simp) (by
      simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  exact ⟨out, by simpa [scenario.compile.stages.ring_positions] using h, olen,
    fun k hk => oinv k (by simp) hk⟩

/-- An explicit layout's channel `k` is the `k`-th ring. -/
theorem explicit_channel (layout : Layout) (n : Nat) (hn : n ≤ 2 ^ 31) (k : Usize)
    (hk : k.val < layout.rings.val.length) (hkp : k.val < layout.positions.val.length)
    (ho : orders n (ranksOf (layout.rings.val[k.val]!)))
    (hinv : Inverse (layout.positions.val[k.val]!) (ranksOf (layout.rings.val[k.val]!)) n) :
    ChannelIs layout k (ranksOf (layout.rings.val[k.val]!)) n := by
  have rlen : (layout.rings.val[k.val]!).val.length = n := by
    rw [← orders_length ho, ranksOf, List.length_map]
  constructor
  · intro r hr
    have rc : (UScalar.cast .Usize r).val = r.val := U32.cast_Usize_val_eq r
    refine ⟨(layout.positions.val[k.val]!).val[r.val]!, ?_, hinv.2 r.val hr⟩
    have hlt : k < alloc.vec.Vec.len layout.positions := by
      have : k.val < (alloc.vec.Vec.len layout.positions).val := by simp [alloc.vec.Vec.len]; omega
      scalar_tac
    simp only [scenario.compile.stages.CollectiveLayout.position, hlt, ↓reduceIte,
      alloc.vec.Vec.index_slice_index, lift, bind_ok]
    rw [vec_index _ _ hkp]
    simp only [bind_ok]
    rw [vec_index _ _ (by rw [rc, hinv.1]; exact hr), rc]
  · intro p hp
    have pc : (UScalar.cast .Usize p).val = p.val := U32.cast_Usize_val_eq p
    refine ⟨(layout.rings.val[k.val]!).val[p.val]!, ?_, ?_⟩
    · have hlt : k < alloc.vec.Vec.len layout.rings := by
        have : k.val < (alloc.vec.Vec.len layout.rings).val := by simp [alloc.vec.Vec.len]; omega
        scalar_tac
      simp only [scenario.compile.stages.CollectiveLayout.rank_at, hlt, ↓reduceIte,
        alloc.vec.Vec.index_slice_index, lift, bind_ok]
      rw [vec_index _ _ hk]
      simp only [bind_ok]
      rw [vec_index _ _ (by rw [pc, rlen]; exact hp), pc]
    · rw [rankAt_eq ho hp]
      have plt : p.val < (layout.rings.val[k.val]!).val.length := by omega
      simp only [ranksOf, List.getElem_map]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem plt]; rfl

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

theorem clone_ring (v : alloc.vec.Vec U32) :
    (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s, hs, sv⟩ := success (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice)
    (fun x _ => rfl))
  simp [core.clone.CloneallocvecVec, alloc.vec.CloneVec.clone, hs, ← sv]

theorem fits_usize (semantic : Key) (hn : semantic.flow_count.val ≤ 2 ^ 31) :
    ∃ m, (lift (UScalar.cast .U64 core.num.Usize.MAX) : Result U64) = ok m ∧
      ¬ semantic.flow_count > m := by
  refine ⟨_, rfl, ?_⟩
  have : 2 ^ 31 < (UScalar.cast .U64 core.num.Usize.MAX).val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;>
      cases System.Platform.numBits_eq <;> simp [core.num.Usize.MAX, Usize.max, Usize.numBits, *]
  scalar_tac

/-- A layout without rings agrees with a collective that has no explicit channels. -/
theorem identity_agrees (semantic : Key) (S : U64) (pairs : List Nat)
    (hch : channelsOf semantic = []) (L : Layout) (hr : L.rings.val = []) (hp : L.positions.val = []) :
    Agrees L (specOf semantic S.val pairs) := by
  have hc : (specOf semantic S.val pairs).c = 1 := by
    simp [Collective.c, Collective.rings, specOf, hch]
  have rings : (specOf semantic S.val pairs).rings = [List.range semantic.flow_count.val] := by
    simp [Collective.rings, specOf, hch]
  refine ⟨⟨1#usize, by simp [scenario.compile.stages.CollectiveLayout.channels,
      alloc.vec.Vec.is_empty, hr], by rw [hc]; rfl⟩, ?_, ?_⟩
  · intro k hk
    rw [hc] at hk
    have : k = 0#usize := by apply UScalar.eq_of_val_eq; simp; omega
    subst this
    rw [rings]
    exact identity_channel _ hr hp _
  · intro k hk
    rw [hc] at hk
    rw [rings, show k = 0 by omega]
    exact range_orders _

theorem identity_rings : scenario.compile.stages.CollectiveLayout.IDENTITY.rings.val = [] := by
  simp [scenario.compile.stages.CollectiveLayout.IDENTITY, alloc.vec.Vec.new]

theorem identity_positions :
    scenario.compile.stages.CollectiveLayout.IDENTITY.positions.val = [] := by
  simp [scenario.compile.stages.CollectiveLayout.IDENTITY, alloc.vec.Vec.new]

/-- **A ring's layout.** Without channels it is the identity layout; with channels it holds the
rings and each rank's position on them. Either way it agrees with the spec. -/
theorem of_ring {T0 : Type} (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (semantic : Key) (S : U64) (pairs : List Nat) (hS : semantic.traffic.termination = .Bytes S)
    (hring : (algOf semantic.algorithm).phases ≠ []) (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (horders : ∀ ring ∈ channelsOf semantic, orders semantic.flow_count.val ring) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok layout) ∧ Agrees layout (specOf semantic S.val pairs) := by
  obtain ⟨m, hm, fit⟩ := fits_usize semantic hn
  have fit' : ¬ m.val < semantic.flow_count.val := by scalar_tac
  have hU : semantic.flow_count.val ≤ Usize.max := by scalar_tac
  have hS' := total_bytes_eq semantic S hS
  have ncast : (UScalar.cast .Usize semantic.flow_count).val = semantic.flow_count.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; cases System.Platform.numBits_eq <;> simp [*] <;> omega
  have n31 : (UScalar.cast .Usize semantic.flow_count).val ≤ 2 ^ 31 := by rw [ncast]; exact hn
  obtain ⟨sl, hsl, slv⟩ : ∃ sl, scenario.compile.CollectiveKey.channels semantic = ok sl ∧
      sl.val.map ranksOf = channelsOf semantic := by
    cases hshape : semantic.shape with
    | none => exact ⟨Array.to_slice (Std.Array.empty (alloc.vec.Vec U32)),
        by simp [scenario.compile.CollectiveKey.channels, hshape], by
        simp [channelsOf, hshape, Array.to_slice, Std.Array.empty]⟩
    | some shape => exact ⟨alloc.vec.Vec.deref shape.channels,
        by simp [scenario.compile.CollectiveKey.channels, hshape], by
        simp [channelsOf, hshape, alloc.vec.Vec.deref, ranksOf]⟩
  by_cases hempty : sl.val = []
  · have hch : channelsOf semantic = [] := by rw [← slv, hempty]; rfl
    refine ⟨_, ?_, identity_agrees semantic S pairs hch _ identity_rings identity_positions⟩
    cases ha : semantic.algorithm <;> simp [ha, algOf, Algorithm.phases] at hring <;>
      simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift, hsl,
        core.slice.Slice.is_empty, Slice.len, hempty]
  · have hch : channelsOf semantic = sl.val.map ranksOf := slv.symm
    obtain ⟨v, hv, vv⟩ := success (alloc.slice.Slice.to_vec_spec
      (core.clone.CloneallocvecVec core.clone.CloneU32) sl (fun x _ => clone_ring x))
    have hords : ∀ k < sl.length, orders (UScalar.cast .Usize semantic.flow_count).val
        (ranksOf (sl.val[k]!)) := by
      intro k hk
      rw [ncast]
      apply horders
      rw [hch]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < sl.val.length from hk)]
      exact List.mem_map_of_mem (List.getElem_mem _)
    obtain ⟨out, hout, olen, oinv⟩ := ring_positions_spec sl _ n31 hords
    have vval : v.val = sl.val := by rw [vv]; rfl
    refine ⟨{ scenario.compile.stages.CollectiveLayout.IDENTITY with rings := v, positions := out },
      ?_, ?_⟩
    · cases ha : semantic.algorithm <;> simp [ha, algOf, Algorithm.phases] at hring <;>
        simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift, hsl,
          core.slice.Slice.is_empty, Slice.len, hempty, hv, hout]
    · have rings : (specOf semantic S.val pairs).rings = sl.val.map ranksOf := by
        simp [Collective.rings, specOf, hch, hempty]
      have hc : (specOf semantic S.val pairs).c = sl.val.length := by
        simp [Collective.c, rings]
      refine ⟨⟨alloc.vec.Vec.len v, ?_, ?_⟩, ?_, ?_⟩
      · have : v.val ≠ [] := by rw [vval]; exact hempty
        simp [scenario.compile.stages.CollectiveLayout.channels, alloc.vec.Vec.is_empty, this]
      · rw [hc]; simp [alloc.vec.Vec.len, vval]
      · intro k hk
        rw [hc] at hk
        have getk : (specOf semantic S.val pairs).rings.getD k.val [] = ranksOf (v.val[k.val]!) := by
          rw [rings, vval]
          simp [List.getElem?_eq_getElem (show k.val < sl.val.length from hk),
            List.getElem!_eq_getElem?_getD]
        rw [getk]
        have hn' : (UScalar.cast .Usize semantic.flow_count).val = (specOf semantic S.val pairs).n := ncast
        have ok1 := oinv k.val (by simpa [Slice.length] using hk)
        have ord1 := hords k.val (by simpa [Slice.length] using hk)
        rw [hn'] at ok1 ord1
        have sv : sl.val[k.val]! = v.val[k.val]! := by rw [vval]
        rw [sv] at ok1 ord1
        exact explicit_channel _ _ (by simpa [specOf] using hn) k (by simpa [vval] using hk)
          (by simpa [olen, Slice.length] using hk) ord1 ok1
      · intro k hk
        rw [hc] at hk
        rw [rings]
        have ord1 := hords k (by simpa [Slice.length] using hk)
        rw [ncast] at ord1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show k < sl.val.length from hk)]
        simp only [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show k < sl.val.length from hk), Option.getD_some] at ord1
        exact ord1

/-- The diagonal is cleared from `rank` on; the rest of the row-major matrix keeps `b`. -/
theorem diagonal_loop (n : Usize) (b : U64) (hn : n.val ≤ 2 ^ 31) :
    ∀ (rank : Usize) (pairs : alloc.vec.Vec U64), rank.val ≤ n.val →
      pairs.val.length = n.val * n.val →
      (∀ i < n.val * n.val, pairs.val[i]! = if i / n.val = i % n.val ∧ i / n.val < rank.val
        then 0#u64 else b) →
      ∃ out, scenario.compile.stages.uniform_pairs_loop n pairs rank = ok out ∧
        out.val.length = n.val * n.val ∧
        ∀ i < n.val * n.val, out.val[i]! = if i / n.val = i % n.val then 0#u64 else b := by
  intro rank pairs hle hlen hinv
  have sq : n.val * n.val ≤ 2 ^ 62 := by
    have := Nat.mul_le_mul hn hn; simpa using this
  by_cases hlt : rank.val < n.val
  · have lt : rank < n := by scalar_tac
    have rn : rank.val * n.val + rank.val < n.val * n.val := by
      have : (rank.val + 1) * n.val ≤ n.val * n.val := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    obtain ⟨i, hi, iv⟩ := success (Usize.mul_spec (x := rank) (y := n) (by scalar_tac))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := rank) (by rw [iv]; scalar_tac))
    obtain ⟨z, hz, -⟩ := success (alloc.vec.Vec.index_usize_spec pairs i1 (by
      simp [alloc.vec.Vec.length]; omega))
    obtain ⟨r1, hr1, r1v⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by simp; scalar_tac))
    simp at r1v
    set pairs1 := alloc.vec.Vec.set pairs i1 0#u64
    have len1 : pairs1.val.length = n.val * n.val := by simp [pairs1, hlen]
    have inv1 : ∀ j < n.val * n.val, pairs1.val[j]! =
        if j / n.val = j % n.val ∧ j / n.val < r1.val then 0#u64 else b := by
      intro j hj
      simp only [pairs1, alloc.vec.Vec.set_val_eq]
      by_cases hji : i1.val = j
      · subst hji
        rw [bang_set_self _ _ (by omega)]
        have h0 : 0 < n.val := by omega
        have d1 : (rank.val * n.val + rank.val) / n.val = rank.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hlt]; simp
        have d2 : (rank.val * n.val + rank.val) % n.val = rank.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        rw [i1v, iv, d1, d2, r1v]; simp
      · rw [bang_set_ne _ _ hji, hinv j hj]
        have h0 : 0 < n.val := by omega
        by_cases hd : j / n.val = j % n.val ∧ j / n.val < rank.val
        · have : j / n.val < rank.val + 1 := by omega
          rw [if_pos hd, if_pos ⟨hd.1, by rw [r1v]; exact this⟩]
        · have : ¬ (j / n.val = j % n.val ∧ j / n.val < rank.val + 1) := by
            rintro ⟨h1, h2⟩
            have hq : j / n.val = rank.val := by
              by_contra hne; exact hd ⟨h1, by omega⟩
            have hm : j % n.val = rank.val := by rw [← h1]; exact hq
            have e := Nat.div_add_mod j n.val
            rw [hq, hm, Nat.mul_comm] at e
            apply hji; rw [i1v, iv]; exact e
          simp only [hd, r1v, this, ite_false]
    obtain ⟨out, hout, olen, oinv⟩ := diagonal_loop n b hn r1 pairs1 (by omega) len1 inv1
    refine ⟨out, ?_, olen, oinv⟩
    rw [scenario.compile.stages.uniform_pairs_loop.eq_def]
    simp [lt, hi, hi1, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, hz, hr1]
    exact hout
  · have heq : rank.val = n.val := by omega
    have nlt : ¬ rank < n := by scalar_tac
    refine ⟨pairs, ?_, hlen, fun i hi => ?_⟩
    · rw [scenario.compile.stages.uniform_pairs_loop.eq_def]; simp [nlt]
    · rw [hinv i hi]
      have : i / n.val < n.val := Nat.div_lt_of_lt_mul hi
      rw [heq]; simp [this]
termination_by rank => n.val - rank.val
decreasing_by all_goals (simp_wf; (try simp at r1v); omega)

theorem uniform_pairs_spec (b : U64) (n : Usize) (hn : n.val ≤ 2 ^ 31)
    (hsq : n.val * n.val ≤ Usize.max) :
    ∃ out, scenario.compile.stages.uniform_pairs b n = ok out ∧
      out.val.length = n.val * n.val ∧
      out.val.map (·.val) = (List.range (n.val * n.val)).map fun i =>
        if i / n.val = i % n.val then 0 else b.val := by
  have sq : n.val * n.val ≤ 2 ^ 62 := by have := Nat.mul_le_mul hn hn; simpa using this
  obtain ⟨nn, hnn, nnv⟩ := success (Usize.mul_spec (x := n) (y := n) (by scalar_tac))
  obtain ⟨v, hv, vv, vlen⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU64 b nn rfl)
  obtain ⟨out, hout, olen, oinv⟩ := diagonal_loop n b hn 0#usize v (by simp)
    (by simp [alloc.vec.Vec.length] at vlen; rw [vlen, nnv])
    (by intro i hi; simp [vv, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, nnv, hi])
  refine ⟨out, by simp [scenario.compile.stages.uniform_pairs, hnn, hv, hout], olen, ?_⟩
  apply List.ext_getElem
  · simp [olen]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < n.val * n.val := by simpa [olen] using h1
    have := oinv i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [this]; split <;> simp

/-- **An all-to-all's layout.** A uniform one carries `⌊S/n⌋` per ordered pair off the
diagonal; a seeded one the matrix the boundary returns, or the seeded refusal. -/
theorem of_uniform {T0 : Type} (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (semantic : Key) (S : U64) (hS : semantic.traffic.termination = .Bytes S)
    (ha : semantic.algorithm = .AllToAll) (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (hn0 : 0 < semantic.flow_count.val) (hch : channelsOf semantic = [])
    (hsq : semantic.flow_count.val * semantic.flow_count.val ≤ Usize.max)
    (hseed : scenario.compile.CollectiveKey.seeded semantic = ok none) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok layout) ∧
      Agrees layout (specOf semantic S.val (uniformPairs S.val semantic.flow_count.val)) ∧
      layout.pair_bytes.val.map (·.val) = uniformPairs S.val semantic.flow_count.val ∧
      layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val := by
  obtain ⟨m, hm, fit⟩ := fits_usize semantic hn
  have fit' : ¬ m.val < semantic.flow_count.val := by scalar_tac
  have hU : semantic.flow_count.val ≤ Usize.max := by scalar_tac
  have hS' := total_bytes_eq semantic S hS
  have ncast : (UScalar.cast .Usize semantic.flow_count).val = semantic.flow_count.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; cases System.Platform.numBits_eq <;> simp [*] <;> omega
  obtain ⟨q, hq, qv⟩ := UScalar.div_spec S (y := semantic.flow_count) (by omega)
  obtain ⟨out, hout, olen, ov⟩ := uniform_pairs_spec q (UScalar.cast .Usize semantic.flow_count)
    (by rw [ncast]; exact hn) (by rw [ncast]; exact hsq)
  rw [ncast, qv] at ov
  rw [ncast] at olen
  refine ⟨{ scenario.compile.stages.CollectiveLayout.IDENTITY with pair_bytes := out }, ?_,
    identity_agrees _ _ _ hch _ identity_rings identity_positions, ?_, ?_⟩
  · simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift, hseed, hq, hout]
  · simp only; rw [ov]; rfl
  · simpa [alloc.vec.Vec.length] using olen

theorem of_seeded {T0 : Type} (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (semantic : Key) (S : U64) (pairs : List Nat) (hS : semantic.traffic.termination = .Bytes S)
    (ha : semantic.algorithm = .AllToAll) (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (hch : channelsOf semantic = []) (sd : days_executor.seeded_matrix.SeededAllToAll)
    (hseed : scenario.compile.CollectiveKey.seeded semantic = ok (some sd))
    (o : Option (alloc.vec.Vec U64))
    (hmat : MatricesInst.bytes matrices sd semantic.flow_count = ok o) :
    (o = none → scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Err .Seeded)) ∧
    ∀ v, o = some v → ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst semantic
        matrices = ok (.Ok layout) ∧ layout.pair_bytes = v ∧
      Agrees layout (specOf semantic S.val pairs) := by
  obtain ⟨m, hm, fit⟩ := fits_usize semantic hn
  have fit' : ¬ m.val < semantic.flow_count.val := by scalar_tac
  have hU : semantic.flow_count.val ≤ Usize.max := by scalar_tac
  have hS' := total_bytes_eq semantic S hS
  refine ⟨fun h => ?_, fun v h => ⟨{ scenario.compile.stages.CollectiveLayout.IDENTITY with
    pair_bytes := v }, ?_, rfl, identity_agrees _ _ _ hch _ identity_rings identity_positions⟩⟩
  · subst h; simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift, hseed, hmat]
  · subst h; simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift, hseed, hmat]

/-- A send/recv has the identity layout. -/
theorem of_send_recv {T0 : Type} (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (semantic : Key) (S : U64) (pairs : List Nat) (hS : semantic.traffic.termination = .Bytes S)
    (ha : semantic.algorithm = .SendRecv) (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (hch : channelsOf semantic = []) :
    scenario.compile.stages.CollectiveLayout.of MatricesInst semantic matrices =
        ok (.Ok scenario.compile.stages.CollectiveLayout.IDENTITY) ∧
      Agrees scenario.compile.stages.CollectiveLayout.IDENTITY (specOf semantic S.val pairs) := by
  obtain ⟨m, hm, fit⟩ := fits_usize semantic hn
  have fit' : ¬ m.val < semantic.flow_count.val := by scalar_tac
  have hU : semantic.flow_count.val ≤ Usize.max := by scalar_tac
  have hS' := total_bytes_eq semantic S hS
  exact ⟨by simp [scenario.compile.stages.CollectiveLayout.of, hm, fit', hU, hS', ha, lift],
    identity_agrees _ _ _ hch _ identity_rings identity_positions⟩

end CollectiveProof
