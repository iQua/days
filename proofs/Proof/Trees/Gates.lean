import Proof.Trees.Position

/-! Resolve a sender's wait list. At a gate, append the exact child keys after the
entry keys, checking the byte sum at each insertion. A relay needs only one delivery. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (treePosition)

variable {p : Profile} {stamp : Stamp} {E T : Type}
  {ops : scenario.compile.stages.Entries T E} {entries : T} {overflow : E}

def stageKey (stamp : Stamp) (p : Profile) (e : Edge) : SKey :=
  let pos := treePosition p e
  .Collective stamp.collective stamp.duplicate_ordinal
    (.Message { phase := phaseOf pos.phase, channel := u32 pos.channel, rank := u32 pos.rank, step := u32 pos.step })

theorem stageKey_spec (hn : stamp.group_size.val = p.ranks) (k r t : U32) (e : Edge)
    (hv : p.Valid) (he : e ∈ edges p) (hk : k.val = e.channel)
    (hr : r.val = e.source p) (ht : t.val = e.target p) :
    scenario.compile.trees.key stamp k r t e.down = ok (stageKey stamp p e) := by
  obtain ⟨⟨ph, ch, src, step⟩, hx, hph, hch, hsrc, hstep⟩ :=
    position_spec stamp.group_size k r t e hv he hn hk hr ht
  simp only at hph hch hsrc hstep
  simp [scenario.compile.trees.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, hx, stageKey, hph, ← hch, ← hsrc, ← hstep, u32_of_val]

def checked (n : Nat) : Option Nat := if n < 2^64 then some n else none

def Joined (over : E) (own initial : PKeys) (ids : List SKey) (bytes : Option Nat)
    (res : core.result.Result Waits E) : Prop :=
  match bytes with
  | none => res = .Err over
  | some n => ∃ (ins : PKeys) (b : U64), res = .Ok (own, ins, b) ∧ keysOf ins = ids ∧
      b.val = n ∧ (ids = [] → ins = initial)

/-- All entry failures propagate unchanged. Internal messages retain their collective
and duplicate ordinal, even when the declaration is unnamed. -/
def WaitsFor (stamp : Stamp) (p : Profile) (ent : Nat → core.result.Result Waits E)
    (over : E) (e : Edge) (res : core.result.Result Waits E) : Prop :=
  match if e.entry p then ent (e.source p) else .Ok (.None, .None, 0#u64) with
  | .Err err => res = .Err err
  | .Ok (own, incoming, bytes) =>
    Joined over own incoming (keysOf incoming ++ (e.waits p).map (stageKey stamp p))
      (e.join p bytes.val) res

structure EntriesOk (ops : scenario.compile.stages.Entries T E) (entries : T)
    (p : Profile) (ent : Nat → core.result.Result Waits E) (overflow : E) : Prop where
  entry : ∀ r : U32, r.val < p.ranks → ops.entry entries r = ok (ent r.val)
  error : ops.overflow entries = ok overflow
  room : ∀ r, r < p.ranks → ∀ w, ent r = .Ok w → (keysOf w.2.1).length + 3 < Usize.max

private theorem read_slot (a : Std.Array U32 3#usize) (i : Usize) (hi : i.val < 3)
    (x : Nat) (xs : List Nat) (h : (a.val.map (·.val)).drop i.val = x :: xs) :
    ∃ n, Array.index_usize a i = ok n ∧ n.val = x := by
  obtain ⟨n, hn, nv⟩ := success (Array.index_usize_spec a i (by simp; omega))
  have := congrArg (fun v : List Nat => v[0]?) h
  simp [List.getElem?_drop, List.getElem?_map] at this
  obtain ⟨y, hy, hv⟩ := this
  rw [List.getElem?_eq_getElem (show i.val < a.val.length by simp; omega)] at hy
  exact ⟨n, hn, by rw [nv, Option.some.inj hy, hv]⟩

private theorem next_total (b m : U64) :
    match U64.checked_add b m with
    | none => 2^64 ≤ b.val + m.val
    | some z => z.val = b.val + m.val := by
  have h := U64.checked_add_bv_spec b m
  revert h
  cases U64.checked_add b m with
  | none => intro h; simp at h; scalar_tac
  | some z => intro h; exact h.2.1

set_option maxHeartbeats 800000 in
theorem gate_loop_spec (hn : stamp.group_size.val = p.ranks) (hv : p.Valid)
    (hf : p.fits = true) (herr : ops.overflow entries = ok overflow)
    (a : Std.Array U32 3#usize) (k r : U32) (hk : k.val < p.channels) (bytes : U64)
    (own : PKeys) (xs : List Nat) (i : Usize) (ins : PKeys) (total : U64)
    (hxs : ∀ x ∈ xs, x ∈ children p k.val r.val)
    (hlen : i.val + xs.length ≤ 3)
    (hslots : (a.val.map (·.val)).drop i.val =
        xs ++ List.replicate (3 - i.val - xs.length) (2^32 - 1))
    (room : (keysOf ins).length + xs.length < Usize.max) :
    ∃ res, scenario.compile.trees.gate_loop ops entries stamp a k r bytes own ins total i = ok res ∧
      Joined overflow own ins (keysOf ins ++ xs.map (fun x => stageKey stamp p ⟨false, k.val, x⟩))
        (checked (total.val + xs.length * bytes.val)) res := by
  induction xs generalizing i ins total with
  | nil =>
    refine ⟨.Ok (own, ins, total), ?_, ?_⟩
    · rw [scenario.compile.trees.gate_loop.eq_def]
      by_cases hi : i.val < 3
      · simp only [List.length_nil, Nat.sub_zero, List.nil_append,
          show 3 - i.val = (2 - i.val) + 1 by omega, List.replicate_succ] at hslots
        obtain ⟨n, hn', nv⟩ := read_slot a i hi _ _ hslots
        have eq : n = core.num.U32.MAX := UScalar.eq_of_val_eq (nv.trans max32.symm)
        have lt : i < 3#usize := by scalar_tac
        simp [lt, hn', eq]
      · have ge : ¬i < 3#usize := by scalar_tac
        simp [ge]
    · have small : total.val < 2^64 := by scalar_tac
      simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero,
        checked, small, ↓reduceIte, Joined]
      exact ⟨ins, total, rfl, rfl, rfl, fun _ => rfl⟩
  | cons x xs ih =>
    have child := hxs x (by simp)
    obtain ⟨xb, _, xp⟩ := mem_children.mp child
    simp only [List.length_cons] at hlen room hslots
    rw [List.cons_append] at hslots
    obtain ⟨n, hn', nv⟩ := read_slot a i (by omega) _ _ hslots
    have sm := (bounds hf).2.2.2.2.2.2.1
    have ne : n ≠ core.num.U32.MAX := by intro eq; rw [eq, max32] at nv; omega
    have lt : i < 3#usize := by scalar_tac
    have he : (⟨false, k.val, x⟩ : Edge) ∈ edges p :=
      mem_edges.mpr ⟨hk, xb, child_nonroot hv child⟩
    have key := stageKey_spec hn k n r _ hv he rfl nv xp.symm
    obtain ⟨ins', hp, pv⟩ := keys_push_spec ins (stageKey stamp p ⟨false, k.val, x⟩) (by omega)
    rw [scenario.compile.trees.gate_loop.eq_def]
    have sum := next_total total bytes
    cases hc : U64.checked_add total bytes with
    | none =>
      rw [hc] at sum
      have big : ¬total.val + (x :: xs).length * bytes.val < 2^64 := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      refine ⟨.Err overflow, ?_, by simp only [checked, big, ↓reduceIte, Joined]⟩
      simp only [lt, ↓reduceIte, hn', bne_iff_ne, ite_eq_left ne, bind_ok, key, hp, lift, herr]
    | some z =>
      rw [hc] at sum
      change z.val = total.val + bytes.val at sum
      obtain ⟨j, hj, jv⟩ := success (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at jv
      have rest : (a.val.map (·.val)).drop j.val =
          xs ++ List.replicate (3 - j.val - xs.length) (2^32-1) := by
        rw [jv, ← List.drop_drop, hslots, show 3-(i.val+1)-xs.length =
          3-i.val-(xs.length+1) by omega]
        simp
      obtain ⟨res, hr, hw⟩ := ih j ins' z (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        (by omega) rest (by rw [pv, List.length_append]; simp; omega)
      refine ⟨res, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hn', bne_iff_ne, ite_eq_left ne, bind_ok, key, hp, lift, hj, hr]
      · rw [pv, sum, List.append_assoc, List.singleton_append] at hw
        rw [List.map_cons, List.length_cons, Nat.succ_mul, show total.val +
          (xs.length * bytes.val + bytes.val) = total.val + bytes.val + xs.length * bytes.val by omega]
        unfold Joined at hw ⊢
        split at hw <;> simp_all only [List.append_eq_nil_iff, List.cons_ne_nil, and_false,
          false_implies, and_true]

theorem branch_err {α : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

variable {ent : Nat → core.result.Result Waits E}

theorem gate_spec (hn : stamp.group_size.val = p.ranks) (hv : p.Valid)
    (hf : p.fits = true) (hE : EntriesOk ops entries p ent overflow)
    (e : Edge) (he : e ∈ edges p) (hg : e.entry p = true) (b : Branch)
    (hb : Packed b p e.channel (e.source p)) (k r : U32) (hk : k.val = e.channel)
    (hr : r.val = e.source p) (bytes : U64) (hs : bytes.val = (e.stripe p).2) :
    ∃ res, scenario.compile.trees.gate ops entries stamp b.children k r bytes = ok res ∧
      WaitsFor stamp p ent overflow e res := by
  have hkv : k.val < p.channels := by rw [hk]; exact (mem_edges.mp he).1
  have hrv : r.val < p.ranks := by rw [hr]; exact (endpoints hv he).1
  have heq := hE.entry r hrv
  rw [hr] at heq
  cases hw : ent (e.source p) with
  | Err err =>
    exact ⟨.Err err, by simp [scenario.compile.trees.gate, heq, hw,
      core.result.Result.Insts.CoreOpsTry.branch, branch_err], by simp [WaitsFor, hg, hw]⟩
  | Ok w =>
    obtain ⟨own, ins, total⟩ := w
    have hlen := children_length_le hv k.val r.val
    obtain ⟨res, hres, hj⟩ := gate_loop_spec hn hv hf hE.error b.children k r hkv bytes own
      (children p k.val r.val) 0#usize ins total (fun _ h => h)
      (by simpa using hlen) (by simp [hk, hr, hb.2])
      (by have := hE.room _ (endpoints hv he).1 _ hw; simp only at this; omega)
    refine ⟨res, ?_, ?_⟩
    · simp [scenario.compile.trees.gate, heq, hw, core.result.Result.Insts.CoreOpsTry.branch, hres]
    · rw [hk, hr, hs] at hj
      simpa [WaitsFor, hg, hw, Edge.join, Edge.waits, checked, List.map_map, Function.comp_def] using hj

theorem waits_spec (hn : stamp.group_size.val = p.ranks) (hv : p.Valid)
    (hf : p.fits = true) (hE : EntriesOk ops entries p ent overflow)
    (e : Edge) (he : e ∈ edges p) (b : Branch) (hb : Packed b p e.channel (e.source p))
    (k r : U32) (hk : k.val = e.channel) (hr : r.val = e.source p)
    (bytes : U64) (hs : bytes.val = (e.stripe p).2) :
    ∃ res, scenario.compile.trees.waits ops entries stamp b (k, r, e.down) bytes = ok res ∧
      WaitsFor stamp p ent overflow e res := by
  have root_iff : b.parent = r ↔ e.source p = root p e.channel := by
    rw [UScalar.eq_equiv, hb.1, hr, parent_eq_self hv]
  by_cases hg : e.entry p = true
  · obtain ⟨res, hres, hj⟩ := gate_spec hn hv hf hE e he hg b hb k r hk hr bytes hs
    refine ⟨res, ?_, hj⟩
    cases hd : e.down with
    | false => simp [scenario.compile.trees.waits, hres]
    | true =>
      have eq := root_iff.mpr (by simpa [Edge.entry, hd] using hg)
      simp [scenario.compile.trees.waits, eq, hres]
  · have cond : e.down = true ∧ e.source p ≠ root p e.channel := by
      simpa [Edge.entry] using hg
    let msg : Edge := ⟨true, e.channel, e.source p⟩
    have hm : msg ∈ edges p := mem_edges.mpr ⟨(mem_edges.mp he).1, (endpoints hv he).1, cond.2⟩
    have key := stageKey_spec hn k b.parent r msg hv hm hk hb.1 hr
    have ne := mt root_iff.mp cond.2
    refine ⟨.Ok (.None, .One (stageKey stamp p msg), bytes), ?_, ?_⟩
    · rw [cond.1]
      have hne : b.parent.val ≠ r.val := fun eq => ne (UScalar.eq_of_val_eq eq)
      change scenario.compile.trees.key stamp k b.parent r true = _ at key
      simp [scenario.compile.trees.waits, hne, key]
    · have small : (e.stripe p).2 < 2^64 := by rw [← hs]; scalar_tac
      simp only [WaitsFor, hg, Bool.false_eq_true, ↓reduceIte, Edge.join, Edge.waits, List.length_cons,
        List.length_nil, Nat.one_mul, Nat.zero_add, small, Joined]
      exact ⟨.One (stageKey stamp p msg), bytes, rfl, rfl, hs, by simp [keysOf]⟩

end TreeProof
