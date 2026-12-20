import Proof.FatTree.Route

/-! The FatTree builder: its refusals in order, the k-ary fat tree's cables in build order, and
the ordinal-major host attachments. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustRail FatTreeSpec

def pairVal (p : U32 × U32) : Nat × Nat := (p.1.val, p.2.val)

theorem usize_ge_u32 : U32.max ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Usize.max, U32.max, Usize.numBits, U32.numBits, h]

theorem uplinks_loop_spec (cables : alloc.vec.Vec (U32 × U32)) (src first width off : U32)
    (ho : off.val ≤ width.val) (hf : first.val + width.val ≤ U32.max)
    (room : cables.length + (width.val - off.val) ≤ U32.max) :
    ∃ v, topos.build.fat_tree.uplinks_loop cables src first width off = ok v ∧
      v.val.map pairVal = cables.val.map pairVal ++
        ((List.range width.val).drop off.val).map (fun o => (src.val, first.val + o)) := by
  rw [topos.build.fat_tree.uplinks_loop.eq_def]
  have umax := usize_ge_u32
  by_cases lt : off.val < width.val
  · have lt' : off < width := by scalar_tac
    obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := first) (y := off) (by scalar_tac))
    obtain ⟨c1, hc1, c1v⟩ := success (alloc.vec.Vec.push_spec cables (src, j) (by
      simp [alloc.vec.Vec.length] at room; scalar_tac))
    obtain ⟨o1, ho1, o1v⟩ := success (U32.add_spec (x := off) (y := 1#u32) (by scalar_tac))
    have e : o1.val = off.val + 1 := by scalar_tac
    obtain ⟨v, hv, vv⟩ := uplinks_loop_spec c1 src first width o1 (by scalar_tac) hf (by
      simp [alloc.vec.Vec.length] at room ⊢; rw [c1v, e]; simp; omega)
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hj, bind_ok, hc1, ho1, hv]
    · rw [vv, c1v, List.map_append, List.append_assoc]
      congr 1
      have dr : (List.range width.val).drop off.val =
          off.val :: (List.range width.val).drop (off.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      rw [e, dr]
      simp [pairVal, jv]
  · have ge : ¬ off < width := by scalar_tac
    refine ⟨cables, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
termination_by width.val - off.val
decreasing_by scalar_tac

/-- The edge switches' uplinks, then the aggregation switches'. -/
def edgeUps (L W : Nat) : List (Nat × Nat) :=
  (List.range L).flatMap fun e => (List.range W).map fun o => (e, L + e / W * W + o)

def aggUps (L W : Nat) : List (Nat × Nat) :=
  (List.range L).flatMap fun a => (List.range W).map fun o => (L + a, 2 * L + a % W * W + o)

theorem blocks_split (L W : Nat) : blocks L W = edgeUps L W ++ aggUps L W := by
  unfold blocks edgeUps aggUps
  rw [show 2 * L = L + L by omega, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr; intro e he
    simp only [List.mem_range] at he
    apply List.map_congr_left; intro o _
    rw [FatTreeProof.first]; simp only [he, ↓reduceIte]
  · apply List.flatMap_congr; intro a _
    have : ¬ L + a < L := by omega
    apply List.map_congr_left; intro o _
    rw [FatTreeProof.first]
    simp only [this, ↓reduceIte, Nat.add_sub_cancel_left, Prod.mk.injEq, true_and]
    omega

theorem dropFlat {α : Type} (n i : Nat) (hi : i < n) (f : Nat → List α) :
    ((List.range n).drop i).flatMap f = f i ++ ((List.range n).drop (i + 1)).flatMap f := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]; simp

theorem edge_loop_spec (L W : U32) (hW : 0 < W.val) (hL : L.val = 2 * W.val * W.val)
    (room : 2 * L.val + W.val * W.val ≤ U32.max) (cab : 2 * L.val * W.val ≤ U32.max)
    (cables : alloc.vec.Vec (U32 × U32)) (e : U32)
    (he : e.val ≤ L.val) (len : cables.val.length = e.val * W.val) :
    ∃ v, topos.build.fat_tree.cables_loop0 L W cables e = ok v ∧
      v.val.map pairVal = cables.val.map pairVal ++
        ((List.range L.val).drop e.val).flatMap
          (fun e => (List.range W.val).map fun o => (e, L.val + e / W.val * W.val + o)) := by
  rw [topos.build.fat_tree.cables_loop0.eq_def]
  have umax := usize_ge_u32
  by_cases lt : e.val < L.val
  · have lt' : e < L := by scalar_tac
    obtain ⟨q, hq, qv⟩ := success (U32.div_spec e (y := W) (by omega))
    have qw : q.val * W.val ≤ e.val := by rw [qv]; exact Nat.div_mul_le_self _ _
    have qw2 : q.val * W.val + W.val ≤ L.val := by
      have := block q.val W.val L.val e.val hW qv lt ⟨2 * W.val, by rw [hL]; ring⟩; omega
    obtain ⟨m, hm, mv⟩ := success (U32.mul_spec (x := q) (y := W) (by scalar_tac))
    obtain ⟨f, hf, fv⟩ := success (U32.add_spec (x := L) (y := m) (by scalar_tac))
    obtain ⟨c1, hc1, c1v⟩ := uplinks_loop_spec cables e f W 0#u32 (by simp) (by scalar_tac) (by
      simp [alloc.vec.Vec.length]; rw [len]
      have : e.val * W.val + W.val ≤ L.val * W.val := by nlinarith
      nlinarith)
    obtain ⟨e1, he1, e1v⟩ := success (U32.add_spec (x := e) (y := 1#u32) (by scalar_tac))
    have e1v' : e1.val = e.val + 1 := by scalar_tac
    have len1 : c1.val.length = e1.val * W.val := by
      have := congrArg List.length c1v
      simp at this
      rw [this, len, e1v']; ring
    obtain ⟨v, hv, vv⟩ := edge_loop_spec L W hW hL room cab c1 e1 (by omega) len1
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hq, bind_ok, hm, hf, topos.build.fat_tree.uplinks, hc1, he1, hv]
    · rw [vv, c1v, dropFlat _ _ lt, e1v', List.append_assoc]
      congr 2
      simp [fv, mv, qv]
  · have ge : ¬ e < L := by scalar_tac
    refine ⟨cables, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
termination_by L.val - e.val
decreasing_by scalar_tac

theorem agg_loop_spec (L W : U32) (hW : 0 < W.val) (hL : L.val = 2 * W.val * W.val)
    (room : 2 * L.val + W.val * W.val ≤ U32.max) (cab : 2 * L.val * W.val ≤ U32.max)
    (cables : alloc.vec.Vec (U32 × U32)) (a : U32)
    (ha : a.val ≤ L.val) (len : cables.val.length = L.val * W.val + a.val * W.val) :
    ∃ v, topos.build.fat_tree.cables_loop1 L W cables a = ok v ∧
      v.val.map pairVal = cables.val.map pairVal ++
        ((List.range L.val).drop a.val).flatMap
          (fun a => (List.range W.val).map fun o => (L.val + a, 2 * L.val + a % W.val * W.val + o)) := by
  rw [topos.build.fat_tree.cables_loop1.eq_def]
  have umax := usize_ge_u32
  have e2 : (2#u32).val = 2 := by decide
  by_cases lt : a.val < L.val
  · have lt' : a < L := by scalar_tac
    obtain ⟨d, hd, dv⟩ := success (U32.mul_spec (x := 2#u32) (y := L) (by rw [e2]; omega))
    rw [e2] at dv
    obtain ⟨r, hr, rv⟩ := success (U32.rem_spec a (y := W) (by omega))
    have rl : r.val < W.val := by rw [rv]; exact Nat.mod_lt _ hW
    have rw2 : r.val * W.val + W.val ≤ W.val * W.val := by nlinarith
    obtain ⟨m, hm, mv⟩ := success (U32.mul_spec (x := r) (y := W) (by nlinarith))
    obtain ⟨row, hrow, rowv⟩ := success (U32.add_spec (x := d) (y := m) (by rw [dv, mv]; omega))
    obtain ⟨s, hs, sv⟩ := success (U32.add_spec (x := L) (y := a) (by omega))
    obtain ⟨c1, hc1, c1v⟩ := uplinks_loop_spec cables s row W 0#u32 (by simp) (by
      rw [rowv, dv, mv]; omega) (by
        simp [alloc.vec.Vec.length]; rw [len]
        have : a.val * W.val + W.val ≤ L.val * W.val := by nlinarith
        nlinarith)
    obtain ⟨a1, ha1, a1v⟩ := success (U32.add_spec (x := a) (y := 1#u32) (by scalar_tac))
    have a1v' : a1.val = a.val + 1 := by scalar_tac
    have len1 : c1.val.length = L.val * W.val + a1.val * W.val := by
      have := congrArg List.length c1v
      simp at this
      rw [this, len, a1v']; ring
    obtain ⟨v, hv, vv⟩ := agg_loop_spec L W hW hL room cab c1 a1 (by omega) len1
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hd, bind_ok, hr, hm, hrow, hs, topos.build.fat_tree.uplinks,
        hc1, ha1, hv]
    · rw [vv, c1v, dropFlat _ _ lt, a1v', List.append_assoc]
      congr 2
      simp [sv, rowv, dv, mv, rv]
  · have ge : ¬ a < L := by scalar_tac
    refine ⟨cables, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
termination_by L.val - a.val
decreasing_by scalar_tac

/-- The builder's cable list is the tree's, in build order. -/
theorem cables_refines (L W : U32) (count : Usize) (hW : 0 < W.val)
    (hL : L.val = 2 * W.val * W.val) (room : 2 * L.val + W.val * W.val ≤ U32.max)
    (cab : 2 * L.val * W.val ≤ U32.max) :
    ∃ v, topos.build.fat_tree.cables L W count = ok v ∧
      v.val.map pairVal = blocks L.val W.val := by
  obtain ⟨c0, h0, v0⟩ := edge_loop_spec L W hW hL room cab
    (alloc.vec.Vec.with_capacity (U32 × U32) count) 0#u32 (by simp)
    (by simp [alloc.vec.Vec.with_capacity])
  have len0 : c0.val.length = L.val * W.val + (0#u32).val * W.val := by
    have := congrArg List.length v0
    simp [alloc.vec.Vec.with_capacity, List.length_flatMap] at this ⊢
    rw [this]
  obtain ⟨c1, h1, v1⟩ := agg_loop_spec L W hW hL room cab c0 0#u32 (by simp) len0
  refine ⟨c1, ?_, ?_⟩
  · simp only [topos.build.fat_tree.cables, h0, bind_ok, h1]
  · rw [v1, v0, blocks_split]
    simp [alloc.vec.Vec.with_capacity, edgeUps, aggUps]

def hostVal (a : topos.build.HostAttachment) : Nat × Nat := (a.host_id.val, a.switch_id.val)

theorem rack_loop_spec (hosts : alloc.vec.Vec topos.build.HostAttachment) (base E sw : Usize)
    (hs : sw.val ≤ E.val) (room : base.val + E.val ≤ Usize.max)
    (len : hosts.length + (E.val - sw.val) ≤ Usize.max) :
    ∃ v, topos.build.fat_tree.rack_loop hosts base E sw = ok v ∧
      v.val.map hostVal = hosts.val.map hostVal ++
        ((List.range E.val).drop sw.val).map (fun e => (base.val + e, e)) := by
  rw [topos.build.fat_tree.rack_loop.eq_def]
  by_cases lt : sw.val < E.val
  · have lt' : sw < E := by scalar_tac
    obtain ⟨h, hh, hv⟩ := success (Usize.add_spec (x := base) (y := sw) (by scalar_tac))
    obtain ⟨c1, hc1, c1v⟩ := success (alloc.vec.Vec.push_spec hosts
      ({ host_id := h, switch_id := sw } : topos.build.HostAttachment) (by
        simp [alloc.vec.Vec.length] at len; scalar_tac))
    obtain ⟨s1, hs1, s1v⟩ := success (Usize.add_spec (x := sw) (y := 1#usize) (by scalar_tac))
    have e : s1.val = sw.val + 1 := by scalar_tac
    obtain ⟨v, hv', vv⟩ := rack_loop_spec c1 base E s1 (by omega) room (by
      simp [alloc.vec.Vec.length] at len ⊢; rw [c1v, e]; simp; omega)
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hh, bind_ok, hc1, hs1, hv']
    · rw [vv, c1v, List.map_append, List.append_assoc]
      congr 1
      have dr : (List.range E.val).drop sw.val = sw.val :: (List.range E.val).drop (sw.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      rw [e, dr]
      simp [hostVal, hv]
  · have ge : ¬ sw < E := by scalar_tac
    refine ⟨hosts, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
termination_by E.val - sw.val
decreasing_by scalar_tac

theorem attachments_loop_spec (hosts : alloc.vec.Vec topos.build.HostAttachment) (E H o : Usize)
    (ho : o.val ≤ H.val) (room : E.val * H.val ≤ Usize.max)
    (len : hosts.length + (H.val - o.val) * E.val ≤ Usize.max) :
    ∃ v, topos.build.fat_tree.attachments_loop hosts E H o = ok v ∧
      v.val.map hostVal = hosts.val.map hostVal ++
        ((List.range H.val).drop o.val).flatMap
          (fun o => (List.range E.val).map fun e => (o * E.val + e, e)) := by
  rw [topos.build.fat_tree.attachments_loop.eq_def]
  by_cases lt : o.val < H.val
  · have lt' : o < H := by scalar_tac
    have ob : o.val * E.val + E.val ≤ E.val * H.val := by nlinarith
    obtain ⟨b, hb, bv⟩ := success (Usize.mul_spec (x := o) (y := E) (by nlinarith))
    obtain ⟨c1, hc1, c1v⟩ := rack_loop_spec hosts b E 0#usize (by simp) (by rw [bv]; omega) (by
      simp [alloc.vec.Vec.length] at len ⊢
      have : (H.val - o.val) * E.val = E.val + (H.val - (o.val + 1)) * E.val := by
        rw [show H.val - o.val = (H.val - (o.val + 1)) + 1 by omega]; ring
      omega)
    obtain ⟨o1, ho1, o1v⟩ := success (Usize.add_spec (x := o) (y := 1#usize) (by scalar_tac))
    have e : o1.val = o.val + 1 := by scalar_tac
    obtain ⟨v, hv, vv⟩ := attachments_loop_spec c1 E H o1 (by omega) room (by
      have := congrArg List.length c1v
      simp [alloc.vec.Vec.length] at this len ⊢
      rw [this, e]
      have : (H.val - o.val) * E.val = E.val + (H.val - (o.val + 1)) * E.val := by
        rw [show H.val - o.val = (H.val - (o.val + 1)) + 1 by omega]; ring
      omega)
    refine ⟨v, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hb, bind_ok, topos.build.fat_tree.rack, hc1, ho1, hv]
    · rw [vv, c1v, dropFlat _ _ lt, e, List.append_assoc]
      congr 2
      simp [bv]
  · have ge : ¬ o < H := by scalar_tac
    refine ⟨hosts, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
termination_by H.val - o.val
decreasing_by scalar_tac

/-- The host list: `H` hosts on each of `E` switches, ordinal-major, after `hosts`. -/
theorem attachments_refines (hosts : alloc.vec.Vec topos.build.HostAttachment) (E H : Usize)
    (room : hosts.length + E.val * H.val ≤ Usize.max) :
    ∃ v, topos.build.fat_tree.attachments hosts E H = ok v ∧
      v.val.map hostVal = hosts.val.map hostVal ++
        (List.range H.val).flatMap (fun o => (List.range E.val).map fun e => (o * E.val + e, e)) := by
  obtain ⟨v, hv, vv⟩ := attachments_loop_spec hosts E H 0#usize (by simp) (by
    simp [alloc.vec.Vec.length] at room; omega) (by
    simp [alloc.vec.Vec.length] at room ⊢; rw [Nat.mul_comm]; omega)
  exact ⟨v, hv, by simpa using vv⟩

def refusalOf : topos.build.fat_tree.Refusal → FatTreeSpec.Refusal
  | .Wide => .wide
  | .Odd => .odd
  | .Zero => .zero
  | .Hosts => .hosts
  | .Layer => .layer
  | .Switches => .switches
  | .Cables => .cables

theorem u32max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

/-- The builder's admission: the specification's first refusal, or the tree's edge-switch, core
and cable counts. -/
theorem admission_refines (k h : Usize) :
    ∃ r, topos.build.fat_tree.admission k h = ok r ∧
      match r with
      | .Err e => Config.accept ⟨k.val, some h.val⟩ = .error (refusalOf e)
      | .Ok (L, C, N) => Config.accept ⟨k.val, some h.val⟩ =
          .ok (⟨k.val⟩, Tree.hosts ⟨k.val⟩ h.val) ∧ L.val = (⟨k.val⟩ : Tree).leaves ∧
          C.val = (⟨k.val⟩ : Tree).cores ∧ N.val = (⟨k.val⟩ : Tree).cables.length := by
  have umax := usize_ge_u32
  have mx : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    simp [core.num.U32.MAX]
    rcases System.Platform.numBits_eq with p | p <;> simp [p, U32.rMax, U32.numBits]
  have e2 : (2#u32).val = 2 := by decide
  have e4 : (4#u32).val = 4 := by decide
  unfold topos.build.fat_tree.admission
  simp only [lift, bind_ok]
  by_cases wide : k.val > 4294967295
  · have : k > UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
    refine ⟨.Err .Wide, by simp only [this, ↓reduceIte], ?_⟩
    have kl : ¬ k.val < 4294967296 := by omega
    simp [Config.accept, Config.checks, word32, refusalOf, kl]
  have nw : ¬ k > UScalar.cast .Usize core.num.U32.MAX := by scalar_tac
  simp only [nw, ↓reduceIte]
  have kl : k.val < 4294967296 := by omega
  have kv : (UScalar.cast .U32 k).val = k.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; simp [U32.numBits]; omega
  generalize hk1 : UScalar.cast .U32 k = k1 at kv ⊢
  by_cases odd : k.val % 2 = 0
  swap
  · refine ⟨.Err .Odd, ?_, ?_⟩
    · simp [core.num.U32.is_multiple_of, UScalar.is_multiple_of, kv, e2, odd]
    · simp [Config.accept, Config.checks, word32, refusalOf, odd, kl]
  have m2 : core.num.U32.is_multiple_of k1 2#u32 = ok true := by
    simp [core.num.U32.is_multiple_of, UScalar.is_multiple_of, kv, e2, odd]
  simp only [m2, bind_ok, ↓reduceIte]
  by_cases zero : k.val = 0
  · have : k1 = 0#u32 := by apply UScalar.eq_equiv _ _ |>.mpr; rw [kv, zero]; rfl
    refine ⟨.Err .Zero, by simp only [this, ↓reduceIte], ?_⟩
    simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, kl]
  have nz : ¬ k1 = 0#u32 := fun h => zero (by rw [← kv, h]; rfl)
  simp only [nz, ↓reduceIte]
  by_cases h0 : h.val = 0
  · have : h = 0#usize := by apply UScalar.eq_equiv _ _ |>.mpr; rw [h0]; rfl
    refine ⟨.Err .Hosts, by simp only [this, ↓reduceIte], ?_⟩
    simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, h0, kl]
  have hn0 : ¬ h = 0#usize := fun e => h0 (by rw [e]; rfl)
  simp only [hn0, ↓reduceIte]
  obtain ⟨q, hq, qv⟩ := success (U32.div_spec k1 (y := 2#u32) (by decide))
  rw [kv, e2] at qv
  have qc : (UScalar.cast .Usize q).val = k.val / 2 := by
    rw [UScalar.cast_val_eq, qv, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with p | p <;> simp [p] <;> omega
  simp only [hq, bind_ok]
  by_cases big : h.val > k.val / 2
  · have : h > UScalar.cast .Usize q := by scalar_tac
    refine ⟨.Err .Hosts, by simp only [this, ↓reduceIte], ?_⟩
    have hb : ¬ h.val ≤ k.val / 2 := by omega
    simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, h0, kl, hb]
  have hb : h.val ≤ k.val / 2 := by omega
  have h1 : 1 ≤ h.val := by omega
  have nb : ¬ h > UScalar.cast .Usize q := by scalar_tac
  simp only [nb, ↓reduceIte]
  have hm := U32.checked_mul_bv_spec k1 k1
  cases hsq : U32.checked_mul k1 k1 with
  | none =>
    simp only [hsq, u32max] at hm
    rw [kv] at hm
    refine ⟨.Err .Layer, rfl, ?_⟩
    have lay : ¬ k.val * k.val < 4294967296 := by omega
    simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, kl, hb, h1, lay]
  | some sq =>
    simp only [hsq, u32max] at hm
    obtain ⟨hb1, sqv, _⟩ := hm
    rw [kv] at sqv hb1
    have lay : k.val * k.val < 4294967296 := by omega
    obtain ⟨c, hc, cv⟩ := success (U32.div_spec sq (y := 4#u32) (by decide))
    rw [sqv, e4] at cv
    simp only [hc, bind_ok]
    have ha := U32.checked_add_bv_spec sq c
    cases hadd : U32.checked_add sq c with
    | none =>
      simp only [hadd, u32max] at ha
      rw [sqv, cv] at ha
      refine ⟨.Err .Switches, by simp [core.option.Option.is_none], ?_⟩
      have sw : ¬ k.val * k.val + k.val * k.val / 4 < 4294967296 := by omega
      simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, kl, hb, h1, lay, sw]
    | some _ =>
      simp only [hadd, u32max] at ha
      rw [sqv, cv] at ha
      simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨L, hL, Lv⟩ := success (U32.div_spec sq (y := 2#u32) (by decide))
      rw [sqv, e2] at Lv
      simp only [hL, bind_ok]
      have hc2 := U32.checked_mul_bv_spec L k1
      cases hcab : U32.checked_mul L k1 with
      | none =>
        simp only [hcab, u32max] at hc2
        rw [Lv, kv] at hc2
        refine ⟨.Err .Cables, rfl, ?_⟩
        have sw : k.val * k.val + k.val * k.val / 4 < 4294967296 := by omega
        have cb : ¬ k.val * k.val / 2 * k.val < 4294967296 := by omega
        simp [Config.accept, Config.checks, word32, refusalOf, odd, zero, kl, hb, h1, lay, sw, cb]
      | some N =>
        simp only [hcab, u32max] at hc2
        obtain ⟨cab, Nv, _⟩ := hc2
        rw [Lv, kv] at Nv cab
        refine ⟨.Ok (L, c, N), rfl, ?_⟩
        obtain ⟨m, km⟩ : ∃ m, k.val = 2 * m := ⟨k.val / 2, by omega⟩
        have k2 : 2 ≤ k.val := by omega
        obtain ⟨_, _, hl, _, clen⟩ := sizes ⟨k.val⟩ k2 odd
        have wm : (⟨k.val⟩ : Tree).width = m := by simp [Tree.width, km]
        rw [wm] at hl
        have sq2 : k.val * k.val / 2 = 2 * (m * m) := by rw [km]; ring_nf; omega
        have sq4 : k.val * k.val / 4 = m * m := by rw [km]; ring_nf; omega
        have sw' : k.val * k.val + k.val * k.val / 4 < 4294967296 := by
          have := ha.1; omega
        have cb : k.val * k.val / 2 * k.val < 4294967296 := by omega
        have hc : (⟨k.val⟩ : Tree).leaves * h.val < 4294967296 - 1 := by
          rw [hl]
          have : h.val ≤ m := by omega
          have : 2 * (m * m) * h.val ≤ 2 * (m * m) * m := Nat.mul_le_mul_left _ this
          rw [sq2, km] at cb
          nlinarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hc' : (⟨k.val⟩ : Tree).leaves * h.val < 4294967295 := hc
          simp [Config.accept, Config.checks, word32, odd, zero, kl, hb, h1, lay, sw', cb, hc']
        · rw [Lv, hl, sq2]
        · rw [cv, sq4]; simp [Tree.cores, wm]
        · rw [Nv, clen, hl, sq2]

/-- The tree's own cable list, on its own switches, is the k-ary fat tree. -/
theorem cables_qualify (t : Tree) (k2 : 2 ≤ t.k) (ke : t.k % 2 = 0) : t.Is t.nodes t.cables := by
  obtain ⟨_, wp, _, _, _⟩ := sizes t k2 ke
  refine ⟨k2, ke, rfl, ?_⟩
  have : t.cables.map undirected = t.cables := by
    conv_rhs => rw [← List.map_id t.cables]
    apply List.map_congr_left
    intro c hc
    rw [cables_eq t wp] at hc
    exact undirected_of_lt c (blocks_lt _ _ c hc)
  rw [this]

/-- The FatTree builder end to end: an admitted configuration builds exactly the tree's cables
in build order, which the classifier accepts, and its ordinal-major host list. -/
theorem build_refines (k h : Usize) (L C N : U32)
    (ha : topos.build.fat_tree.admission k h = ok (.Ok (L, C, N))) (count : Usize)
    (width : U32) (hw : width.val = k.val / 2) :
    ∃ v, topos.build.fat_tree.cables L width count = ok v ∧
      v.val.map pairVal = (⟨k.val⟩ : Tree).cables ∧
      (⟨k.val⟩ : Tree).Is (⟨k.val⟩ : Tree).nodes (v.val.map pairVal) := by
  obtain ⟨r, hr, rv⟩ := admission_refines k h
  have e : r = .Ok (L, C, N) := by have := hr.symm.trans ha; simpa using this
  subst e
  obtain ⟨acc, Lv, Cv, Nv⟩ := rv
  simp only [Config.accept] at acc
  split at acc
  · cases acc
  · rename_i none
    have all : ∀ c ∈ Config.checks ⟨k.val, some h.val⟩, c.1 = true := by
      intro c hc
      have := List.find?_eq_none.mp none c hc
      simpa using this
    simp only [Config.checks, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
      decide_eq_true_eq, Option.getD_some, forall_eq, List.not_mem_nil, or_false] at all
    obtain ⟨kl, ke, kz, _, lay, sw, cb, _⟩ := all
    let t : Tree := ⟨k.val⟩
    have k2 : 2 ≤ t.k := by change 2 ≤ k.val; omega
    obtain ⟨kw, wp, hl, nodes, _⟩ := sizes t k2 ke
    have wv : width.val = t.width := by rw [hw]; rfl
    have Lv' : L.val = 2 * width.val * width.val := by rw [Lv, hl, wv]; ring
    have km : k.val = 2 * width.val := by rw [hw]; omega
    have kk : k.val * k.val = 4 * (width.val * width.val) := by rw [km]; ring
    have kk4 : k.val * k.val / 4 = width.val * width.val := by rw [kk]; omega
    have kk2 : k.val * k.val / 2 = 2 * (width.val * width.val) := by rw [kk]; omega
    simp only [word32] at sw cb
    have L2 : L.val = 2 * (width.val * width.val) := by rw [Lv']; ring
    have room : 2 * L.val + width.val * width.val ≤ U32.max := by
      rw [L2, u32max]; rw [kk] at sw
      generalize width.val * width.val = X at sw ⊢
      omega
    have cab : 2 * L.val * width.val ≤ U32.max := by
      rw [L2, u32max]; rw [kk2, km] at cb
      have : 2 * (2 * (width.val * width.val)) * width.val =
          2 * (width.val * width.val) * (2 * width.val) := by ring
      rw [this]; omega
    obtain ⟨v, hv, vv⟩ := cables_refines L width count (by rw [wv]; exact wp) Lv' room cab
    have eq : v.val.map pairVal = t.cables := by rw [vv, cables_eq t wp, Lv, wv]
    exact ⟨v, hv, eq, by rw [eq]; exact cables_qualify t k2 ke⟩

end FatTreeProof
