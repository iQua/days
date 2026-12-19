import Proof.Rail.Route
import Proof.Rail.Valid

/-! One SimAI message: its port ordinal, its two switch paths and their links. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

/-- A table of per-pair message counts: reads return the last value written, zero by default.
This is the ordinal boundary (a `BTreeMap` in the shipped compiler). -/
structure Table {O : Type} (OI : scenario.compile.routes.Ordinals O) (read : O → U64 → U64 → U64) :
    Prop where
  get : ∀ o s t, OI.get o s t = ok (read o s t)
  put : ∀ o s t v, ∃ o', OI.put o s t v = ok o' ∧
    ∀ a b, read o' a b = if a = s ∧ b = t then v else read o a b

/-- The table holds the specification's counts modulo `2^64`. -/
def Holds {O : Type} (read : O → U64 → U64 → U64) (o : O) (T : Counts) : Prop :=
  ∀ a b : U64, (read o a b).val = T (a.val, b.val) % 2 ^ 64

/-- The U32 switch reader returns the switch index. -/
theorem reads_u32 : Reads U32.Insts.DaysScenarioCompileRoutesSwitch
    (fun x => core.convert.num.FromU64U32.from x) := fun _ => rfl

/-- Ports depend on the count modulo `2^16`, which divides `2^64`. -/
theorem sport_mod (k : Nat) : sport (k % 2 ^ 64) = sport k := by
  simp only [sport]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64), ← Nat.add_mod]

/-- The forward and feedback links a message emits, as dense identities of physical links. -/
def Emits {I : Type} (id : scenario.ids.LinkKey → I) (v : alloc.vec.Vec I × alloc.vec.Vec I)
    (r : List (Node × Node) × List (Node × Node)) : Prop :=
  ∃ ka kb : List scenario.ids.LinkKey, v.1.val = ka.map id ∧ ka.map keyVal = r.1 ∧
    v.2.val = kb.map id ∧ kb.map keyVal = r.2

private theorem cast_u32 (x : U64) (h : x.val < word) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt h

/-- The switches of a path that crosses PSW `x`, or stays on ASW `a`. -/
def viaPsw (asws a b : Nat) : Option U32 → List Nat
  | none => [a]
  | some x => [a, asws + x.val, b]

private theorem room (x : Slice U32) (hx : x.length ≤ 3) : x.length < Usize.max := by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The links of a route through ASW `a`, or through `a`, PSW `x` and ASW `b`. -/
theorem psw_route_refines {L I : Type} (LI : scenario.compile.routes.Links L I)
    {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (links : L)
    (id : scenario.ids.LinkKey → I) (dom : Node × Node → Prop) (hl : Lookup LI links id dom)
    (source target : U64) (a b : U32) (o : Option U32) (ho : ∀ x, o = some x → x.val < f.psws)
    (hdom : ∀ l ∈ RailSpec.links source.val target.val (viaPsw f.asws a.val b.val o), dom l) :
    ∃ v, scenario.compile.routes.psw_route LI p links source target a o b = ok v ∧
      ∃ keys : List scenario.ids.LinkKey, v.val = keys.map id ∧
        keys.map keyVal = RailSpec.links source.val target.val (viaPsw f.asws a.val b.val o) := by
  cases o with
  | none =>
    let sl := Array.to_slice (Array.make 1#usize [a])
    have sv : sl.val = [a] := by simp [sl, Array.val_to_slice]
    have sw : sl.val.map (fun x => (core.convert.num.FromU64U32.from x).val) =
        viaPsw f.asws a.val b.val none := by
      simp [sv, viaPsw, core.convert.num.FromU64U32.from_val_eq]
    obtain ⟨v, hv, keys, vv, kv⟩ := image_route_refines LI U32.Insts.DaysScenarioCompileRoutesSwitch
      links id dom hl _ reads_u32 source target sl (by simp [Slice.length, sv])
      (room sl (by simp [Slice.length, sv])) (by rw [sw]; exact hdom)
    refine ⟨v, ?_, keys, vv, ?_⟩
    · simp only [scenario.compile.routes.psw_route, lift, bind_ok]
      exact hv
    · rw [kv, sv]
      simp [viaPsw, core.convert.num.FromU64U32.from_val_eq]
  | some x =>
    obtain ⟨i, hi, iv⟩ := psw_index_refines h x (ho x rfl)
    let sl := Array.to_slice (Array.make 3#usize [a, i, b])
    have sv : sl.val = [a, i, b] := by simp [sl, Array.val_to_slice]
    have sw : sl.val.map (fun x => (core.convert.num.FromU64U32.from x).val) =
        viaPsw f.asws a.val b.val (some x) := by
      simp [sv, viaPsw, core.convert.num.FromU64U32.from_val_eq, iv]
    obtain ⟨v, hv, keys, vv, kv⟩ := image_route_refines LI U32.Insts.DaysScenarioCompileRoutesSwitch
      links id dom hl _ reads_u32 source target sl (by simp [Slice.length, sv])
      (room sl (by simp [Slice.length, sv])) (by rw [sw]; exact hdom)
    refine ⟨v, ?_, keys, vv, ?_⟩
    · simp only [scenario.compile.routes.psw_route, lift, bind_ok, hi]
      exact hv
    · rw [kv, sv]
      simp [viaPsw, core.convert.num.FromU64U32.from_val_eq, iv]

private theorem path_eq (f : Fabric) (hp : 0 < f.psws) (a b : Nat) (o : Option U32)
    (words : List Nat) (seed : Nat)
    (ho : o.map (·.val) = if a = b then none else
      some (f.psws - 1 - ecmpHash words seed % f.psws))
    (hseed : seed = f.simaiId a) :
    viaPsw f.asws a b o = if a = b then [a] else [a, f.pick a words, b] := by
  by_cases e : a = b
  · simp only [e, ↓reduceIte] at ho ⊢
    cases o with
    | none => rfl
    | some x => simp at ho
  · simp only [e, ↓reduceIte] at ho ⊢
    cases o with
    | none => simp at ho
    | some x =>
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [viaPsw, pick_eq f hp, ← hseed, ho]

/-- One routed message from GPU `src` to GPU `dst`: it takes the pair's next port, the data
path its source ASW hashes and the feedback path the target ASW hashes, both as links. A
non-GPU endpoint is refused before any port is taken. -/
theorem message_refines {O L I : Type} (OI : scenario.compile.routes.Ordinals O)
    (LI : scenario.compile.routes.Links L I) {p : topos.rail.RailProfile} {f : Fabric}
    (h : Admitted p f) (read : O → U64 → U64 → U64) (ht : Table OI read) (o : O) (T : Counts)
    (hT : Holds read o T) (links : L) (id : scenario.ids.LinkKey → I)
    (hl : Lookup LI links id (Wired f)) (src dst : U64) :
    if src.val < f.gpus ∧ dst.val < f.gpus then
      ∃ v o', scenario.compile.routes.simai_message OI LI p o links src dst = ok (.Ok v, o') ∧
        Holds read o' (T.bump (src.val, dst.val)) ∧
        Emits id v (RailSpec.links src.val dst.val (f.dataPath src.val dst.val (T (src.val, dst.val))),
          RailSpec.links dst.val src.val (f.feedbackPath src.val dst.val (T (src.val, dst.val))))
    else scenario.compile.routes.simai_message OI LI p o links src dst = ok (.Err .Endpoint, o) := by
  have gv : (UScalar.cast .U64 p.gpus).val = f.gpus := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, h.gpus]
    have := h.nodes; rw [word_eq] at this; omega
  have gw : f.gpus < word := by have := h.nodes; omega
  split
  · rename_i inside
    obtain ⟨hs, hd⟩ := inside
    have ns : ¬ src ≥ UScalar.cast .U64 p.gpus := by
      intro c; have := (UScalar.le_equiv _ _).mp c; omega
    have nd : ¬ dst ≥ UScalar.cast .U64 p.gpus := by
      intro c; have := (UScalar.le_equiv _ _).mp c; omega
    let ordinal := read o src dst
    obtain ⟨o', hput, ho'⟩ := ht.put o src dst (core.num.U64.wrapping_add ordinal 1#u64)
    obtain ⟨sp, hsp, spv⟩ := sport_refines ordinal
    have spv' : sp.val = sport (T (src.val, dst.val)) := by rw [spv, hT, sport_mod]
    let gpu := UScalar.cast .U32 src
    let peer := UScalar.cast .U32 dst
    have gpuv : gpu.val = src.val := cast_u32 src (by omega)
    have peerv : peer.val = dst.val := cast_u32 dst (by omega)
    obtain ⟨a, ha, av, alt⟩ := asw_of_refines h gpu (by omega)
    obtain ⟨b, hb, bv, blt⟩ := asw_of_refines h peer (by omega)
    obtain ⟨od, hod, odv⟩ := data_psw_refines h gpu peer (by omega) (by omega) sp
    obtain ⟨ob, hob, obv⟩ := feedback_psw_refines h gpu peer (by omega) (by omega) sp
    have pp := h.psws_pos
    have bound : ∀ (ox : Option U32) (n : Nat), ox.map (·.val) =
        (if f.aswOf gpu.val = f.aswOf peer.val then none else some (f.psws - 1 - n)) →
        ∀ x, ox = some x → x.val < f.psws := by
      intro ox n e x hx
      rw [hx] at e
      split at e
      · simp at e
      · simp only [Option.map_some, Option.some.injEq] at e; omega
    have av' : a.val = f.aswOf src.val := by rw [av, gpuv]
    have bv' : b.val = f.aswOf dst.val := by rw [bv, peerv]
    have odv' := odv
    have obv' := obv
    simp only [gpuv, peerv] at odv' obv'
    have dp : viaPsw f.asws a.val b.val od =
        f.dataPath src.val dst.val (T (src.val, dst.val)) := by
      rw [Fabric.dataPath, av', bv', path_eq f pp _ _ od
        [nodeIp src.val, nodeIp dst.val, sport (T (src.val, dst.val)) ||| (dport <<< 16)]
        (f.simaiId (f.aswOf src.val)) (by rw [odv', dataIndex, spv']) rfl]
    have fp : viaPsw f.asws b.val a.val ob =
        f.feedbackPath src.val dst.val (T (src.val, dst.val)) := by
      rw [Fabric.feedbackPath, av', bv']
      have hyp : ob.map (·.val) = if f.aswOf dst.val = f.aswOf src.val then none else
          some (f.psws - 1 - ecmpHash
            [nodeIp dst.val, nodeIp src.val, dport ||| (sport (T (src.val, dst.val)) <<< 16)]
            (f.simaiId (f.aswOf dst.val)) % f.psws) := by
        rw [obv']
        by_cases e : f.aswOf src.val = f.aswOf dst.val
        · simp only [e, ↓reduceIte]
        · have e' : ¬ f.aswOf dst.val = f.aswOf src.val := fun c => e c.symm
          simp only [e, e', ↓reduceIte]
          rw [feedbackIndex, spv']
      rw [path_eq f pp _ _ ob _ _ hyp rfl]
      by_cases e : f.aswOf src.val = f.aswOf dst.val
      · simp only [e, ↓reduceIte]
      · have e' : ¬ f.aswOf dst.val = f.aswOf src.val := fun c => e c.symm
        simp only [e, e', ↓reduceIte]
    obtain ⟨v, hv, ka, vv, kav⟩ := psw_route_refines LI h links id (Wired f) hl src dst a b od
      (bound od _ odv) (fun l hl => by
        rw [dp] at hl
        exact data_valid f h.per_pos h.nics_pos pp _ _ _ hs hd l hl)
    obtain ⟨v1, hv1, kb, v1v, kbv⟩ := psw_route_refines LI h links id (Wired f) hl dst src b a ob
      (bound ob _ obv) (fun l hl => by
        rw [fp] at hl
        exact feedback_valid f h.per_pos h.nics_pos pp _ _ _ hs hd l hl)
    refine ⟨(v, v1), o', ?_, ?_, ka, kb, vv, ?_, v1v, ?_⟩
    · dsimp only [ordinal] at hput hsp
      dsimp only [gpu, peer] at ha hb hod hob
      simp only [scenario.compile.routes.simai_message, lift, bind_ok, ns, nd, ↓reduceIte,
        ht.get, hput, hsp, ha, hb, hod, hob, hv, hv1]
    · intro x y
      rw [ho' x y]
      simp only [Counts.bump]
      by_cases e : x = src ∧ y = dst
      · obtain ⟨ex, ey⟩ := e
        subst ex ey
        simp only [and_self, ↓reduceIte]
        rw [core.num.U64.wrapping_add_val_eq, hT]
        simp [UScalar.size_def]
      · have ne : ¬ (x.val, y.val) = (src.val, dst.val) := by
          intro c
          simp only [Prod.mk.injEq] at c
          exact e ⟨UScalar.eq_of_val_eq c.1, UScalar.eq_of_val_eq c.2⟩
        simp only [e, ne, ↓reduceIte]
        exact hT x y
    · rw [kav, dp]
    · rw [kbv, fp]
  · rename_i outside
    have : ¬ (src.val < f.gpus) ∨ ¬ (dst.val < f.gpus) := by tauto
    rcases this with c | c
    · have ge : src ≥ UScalar.cast .U64 p.gpus := (UScalar.le_equiv _ _).mpr (by omega)
      simp only [scenario.compile.routes.simai_message, lift, bind_ok, ge, ↓reduceIte]
    · by_cases cs : src ≥ UScalar.cast .U64 p.gpus
      · simp only [scenario.compile.routes.simai_message, lift, bind_ok, cs, ↓reduceIte]
      · have ge : dst ≥ UScalar.cast .U64 p.gpus := (UScalar.le_equiv _ _).mpr (by
          have := (UScalar.le_equiv _ _).not.mp cs; omega)
        simp only [scenario.compile.routes.simai_message, lift, bind_ok, cs, ge, ↓reduceIte]

end RailProof
