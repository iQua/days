import Proof.Nvlink.Delay
import Proof.Nvlink.Prefix

/-! The first pass of NVLink lowering: each all-to-all rank's same-server sends (port model) or
each host's outgoing and incoming same-server all-to-all bytes (load model), with the first load
sum that leaves `u128`. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

abbrev RMsg := scenario.compile.notify.Message

/-- A shipped message as the specification reads it. -/
def toSpec (m : RMsg) : Message :=
  ⟨m.source.val, m.target.val, m.all_to_all, m.collective.val, m.rank.val, m.bytes.val, m.mtu.val⟩

/-- The flows as the specification reads them. -/
def specOf (ms : List (Option RMsg)) : List (Option Message) := ms.map (Option.map toSpec)

def refusalOf : scenario.compile.notify.Refusal → Refusal
  | .Outgoing i => .outgoing i.val
  | .Incoming i => .incoming i.val
  | .Delay i => .delay i.val

/-- The flow boundary: in every state `good` the flows read `n` messages `ms`, and marking flow
`i` as a notify of `d` changes only its mark (the shipped slice sets its stage's
`notify_delay_ns`). -/
structure Reads {F : Type} (MI : scenario.compile.notify.Messages F) (good : F → Prop)
    (n : Usize) (ms : List (Option RMsg)) (mark : F → Nat → Option Nat) : Prop where
  len : ms.length = n.val
  count : ∀ f, good f → MI.count f = ok n
  message : ∀ f, good f → ∀ i : Usize, i.val < n.val → MI.message f i = ok ms[i.val]!
  notify : ∀ f, good f → ∀ (i : Usize) (d : U64), i.val < n.val → ∃ f', MI.notify f i d = ok f' ∧
    good f' ∧ mark f' = Function.update (mark f) i.val (some d.val)

/-- A table boundary: reads return the last value written (a `BTreeMap` in the compiler). -/
structure Tbl {T K V : Type} [DecidableEq K] (TI : scenario.compile.notify.Table T K V)
    (read : T → K → Option V) : Prop where
  get : ∀ t k, TI.get t k = ok (read t k)
  put : ∀ t k v, ∃ t', TI.put t k v = ok t' ∧ read t' = Function.update (read t) k (some v)

/-- A count as a table entry: absent while zero. -/
def nz (k : Nat) : Option Nat := if k = 0 then none else some k

/-- The rank counts after the flows `pre`. -/
def PortInv {P : Type} (R : Rail) (readP : P → U64 × U32 → Option U64) (peers : P)
    (pre : List (Option Message)) : Prop :=
  ∀ c r, vals (readP peers (c, r)) = nz (R.peers pre c.val r.val)

/-- A missing entry reads as zero. -/
def val0 {ty : UScalarTy} (o : Option (UScalar ty)) : Nat := (o.map (·.val)).getD 0

@[simp] theorem val0_some {ty : UScalarTy} (x : UScalar ty) : val0 (some x) = x.val := rfl

theorem unwrap_zero128 (o : Option U128) : (core.option.Option.unwrap_or o 0#u128).val = val0 o := by
  cases o <;> rfl

theorem unwrap_zero64 (o : Option U64) : (core.option.Option.unwrap_or o 0#u64).val = val0 o := by
  cases o <;> rfl

/-- The load sums after the flows `pre`. -/
def LoadInv {L : Type} (R : Rail) (readL : L → U64 × U64 → Option U128)
    (loads : scenario.compile.notify.Loads L) (pre : List (Option Message)) : Prop :=
  ∀ c h, val0 (readL loads.outgoing (c, h)) = R.outgoing pre c.val h.val ∧
    val0 (readL loads.incoming (c, h)) = R.incoming pre c.val h.val

theorem carried_toSpec (R : Rail) (m : RMsg) :
    R.carried (some (toSpec m)) =
      if R.together m.source.val m.target.val then some (toSpec m) else none := by
  simp only [Rail.carried, Option.filter, toSpec]
  split <;> simp [*]

private theorem key_eq {a b : U64} {x y : U64} (h : (a, b) = (x, y)) : a = x ∧ b = y := by
  cases h; exact ⟨rfl, rfl⟩

theorem val_inj64 {a b : U64} : a.val = b.val ↔ a = b :=
  ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩

theorem val_inj32 {a b : U32} : a.val = b.val ↔ a = b :=
  ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩

/-- One message's loads: its sender's outgoing sum, then its receiver's incoming sum, each
refused beyond `u128`. -/
theorem add_load_refines {L : Type}
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL) (R : Rail)
    (loads : scenario.compile.notify.Loads L)
    (pre : List (Option Message)) (inv : LoadInv R readL loads pre) (index : Usize) (m : RMsg)
    (hc : R.together m.source.val m.target.val = true) (ha : m.all_to_all = true) :
    let post := pre ++ [some (toSpec m)]
    if wide ≤ R.outgoing post m.collective.val m.source.val then
      ∃ l', scenario.compile.notify.add_load TL loads index m = ok (.Err (.Outgoing index), l')
    else if wide ≤ R.incoming post m.collective.val m.target.val then
      ∃ l', scenario.compile.notify.add_load TL loads index m = ok (.Err (.Incoming index), l')
    else
      ∃ l', scenario.compile.notify.add_load TL loads index m = ok (.Ok (), l') ∧
        LoadInv R readL l' post := by
  intro post
  have ne : m.source ≠ m.target := by
    intro e; simp [Rail.together, e] at hc
  have car : R.carried (some (toSpec m)) = some (toSpec m) := by
    rw [carried_toSpec]; simp [hc]
  have out_post : ∀ c h, R.outgoing post c h = R.outgoing pre c h +
      (if m.collective.val = c ∧ m.source.val = h then m.bytes.val else 0) := by
    intro c h
    rw [outgoing_snoc, car]
    simp [toSpec, ha]
  have in_post : ∀ c h, R.incoming post c h = R.incoming pre c h +
      (if m.collective.val = c ∧ m.target.val = h then m.bytes.val else 0) := by
    intro c h
    rw [incoming_snoc, car]
    simp [toSpec, ha]
  have bv := core.convert.num.FromU128U64.from_val_eq m.bytes
  obtain ⟨so, -⟩ := inv m.collective m.source
  obtain ⟨-, ti⟩ := inv m.collective m.target
  have op := out_post m.collective.val m.source.val
  simp only [and_self, ↓reduceIte] at op
  have ip := in_post m.collective.val m.target.val
  simp only [and_self, ↓reduceIte] at ip
  unfold scenario.compile.notify.add_load
  simp only [lift, bind_ok, htl.get]
  have spec1 := U128.checked_add_bv_spec
    (core.option.Option.unwrap_or (readL loads.outgoing (m.collective, m.source)) 0#u128)
    (core.convert.num.FromU128U64.from m.bytes)
  rw [unwrap_zero128] at spec1
  split at spec1 <;> rename_i r1 h1 <;> simp only [h1]
  · obtain ⟨le1, v1, -⟩ := spec1
    have nb : ¬ wide ≤ R.outgoing post m.collective.val m.source.val := by
      rw [op, ← so, ← bv]; simp [wide, u128_max] at le1 ⊢; omega
    simp only [nb, ↓reduceIte]
    obtain ⟨t1, ht1, rt1⟩ := htl.put loads.outgoing (m.collective, m.source) r1
    simp only [ht1, bind_ok]
    have spec2 := U128.checked_add_bv_spec
      (core.option.Option.unwrap_or (readL loads.incoming (m.collective, m.target)) 0#u128)
      (core.convert.num.FromU128U64.from m.bytes)
    rw [unwrap_zero128] at spec2
    split at spec2 <;> rename_i r2 h2 <;> simp only [h2]
    · obtain ⟨le2, v2, -⟩ := spec2
      have nb2 : ¬ wide ≤ R.incoming post m.collective.val m.target.val := by
        rw [ip, ← ti, ← bv]; simp [wide, u128_max] at le2 ⊢; omega
      simp only [nb2, ↓reduceIte]
      obtain ⟨t2, ht2, rt2⟩ := htl.put loads.incoming (m.collective, m.target) r2
      refine ⟨⟨t1, t2⟩, by simp [ht2], ?_⟩
      intro c h
      obtain ⟨a, b⟩ := inv c h
      rw [out_post, in_post]
      simp only [rt1, rt2]
      constructor
      · by_cases ks : (c, h) = (m.collective, m.source)
        · obtain ⟨rfl, rfl⟩ := key_eq ks
          simp [v1, bv, so]
        · rw [Function.update_of_ne ks, a]
          have k1 : ¬ (m.collective.val = c.val ∧ m.source.val = h.val) := by
            rintro ⟨e1, e2⟩
            exact ks (by rw [val_inj64.mp e1.symm, val_inj64.mp e2.symm])
          simp [k1]
      · by_cases kt : (c, h) = (m.collective, m.target)
        · obtain ⟨rfl, rfl⟩ := key_eq kt
          simp [v2, bv, ti]
        · rw [Function.update_of_ne kt, b]
          have k2 : ¬ (m.collective.val = c.val ∧ m.target.val = h.val) := by
            rintro ⟨e1, e2⟩
            exact kt (by rw [val_inj64.mp e1.symm, val_inj64.mp e2.symm])
          simp [k2]
    · have big : wide ≤ R.incoming post m.collective.val m.target.val := by
        rw [ip, ← ti, ← bv]; simp [wide, u128_max] at spec2 ⊢; omega
      simp only [big, ↓reduceIte]
      exact ⟨_, rfl⟩
  · have big : wide ≤ R.outgoing post m.collective.val m.source.val := by
      rw [op, ← so, ← bv]; simp [wide, u128_max] at spec1 ⊢; omega
    simp only [big, ↓reduceIte]
    exact ⟨loads, rfl⟩

/-! ## The first pass over the flows -/

/-- The specification's overflow check at flow `j` (the body of `Rail.overflow`). -/
def ovf (R : Rail) (fs : List (Option Message)) (j : Nat) : Option Refusal :=
  match R.carried fs[j]! with
  | some m =>
    if R.load && m.allToAll then
      if wide ≤ R.outgoing (fs.take (j + 1)) m.collective m.source then some (.outgoing j)
      else if wide ≤ R.incoming (fs.take (j + 1)) m.collective m.target then some (.incoming j)
      else none
    else none
  | none => none

theorem overflow_eq (R : Rail) (fs : List (Option Message)) :
    R.overflow fs = (List.range' 0 fs.length).findSome? (ovf R fs) := by
  rw [Rail.overflow, List.range_eq_range']; rfl

theorem specOf_length (ms : List (Option RMsg)) : (specOf ms).length = ms.length := by
  simp [specOf]

theorem specOf_get (ms : List (Option RMsg)) (i : Nat) (hi : i < ms.length) :
    (specOf ms)[i]! = ms[i]!.map toSpec := by
  rw [getElem!_pos (specOf ms) i (by rw [specOf_length]; exact hi), getElem!_pos ms i hi]
  simp [specOf]

theorem peers_le (R : Rail) (fs : List (Option Message)) (c r : Nat) :
    R.peers fs c r ≤ fs.length := by
  simp only [Rail.peers, Rail.messages]
  exact Nat.le_trans (List.countP_le_length) (List.length_filterMap_le _ _)

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

private theorem residual (e : scenario.compile.notify.Refusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame scenario.compile.notify.Refusal) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-- The first pass from flow `i`: on the first load sum that leaves `u128` it stops with the
specification's refusal; otherwise it ends with the specification's counts (port model) or
sums (load model) over every flow. -/
theorem aggregate_loop_refines {F P L : Type} (MI : scenario.compile.notify.Messages F)
    (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (p : topos.rail.RailProfile) (hp : Positive p) (load : Bool) (hload : load = (railOf p).load)
    (good : F → Prop) (n : Usize) (ms : List (Option RMsg)) (mark : F → Nat → Option Nat)
    (hv : Reads MI good n ms mark) (flows : F) (hg : good flows)
    (readP : P → U64 × U32 → Option U64) (htp : Tbl TP readP)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL)
    (i : Usize) (hi : i.val ≤ n.val) (peers : P) (loads : scenario.compile.notify.Loads L)
    (hP : load = false → PortInv (railOf p) readP peers ((specOf ms).take i.val))
    (hL : load = true → LoadInv (railOf p) readL loads ((specOf ms).take i.val)) :
    match (List.range' i.val (n.val - i.val)).findSome? (ovf (railOf p) (specOf ms)) with
    | some e => ∃ r p' l', scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers
        loads n i = ok (.Err r, p', l') ∧ refusalOf r = e
    | none => ∃ p' l', scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers
        loads n i = ok (.Ok (), p', l') ∧
        (load = false → PortInv (railOf p) readP p' (specOf ms)) ∧
        (load = true → LoadInv (railOf p) readL l' (specOf ms)) := by
  have len : (specOf ms).length = n.val := by rw [specOf_length, hv.len]
  by_cases lt : i.val < n.val
  · have lt' : i < n := by scalar_tac
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := n.hBounds; scalar_tac))
    simp at i1v
    have dec : n.val - i1.val < n.val - i.val := by omega
    have rng : List.range' i.val (n.val - i.val) = i.val :: List.range' i1.val (n.val - i1.val) := by
      rw [show n.val - i.val = (n.val - i1.val) + 1 by omega, List.range'_succ, i1v]
    have tk := take_succ_eq (specOf ms) i.val (by rw [len]; exact lt)
    rw [← i1v] at tk
    have msg := hv.message flows hg i lt
    have get := specOf_get ms i.val (by rw [hv.len]; exact lt)
    rw [rng]
    -- The flows that add nothing: the invariants carry over to `i + 1`.
    have skip : ∀ (hz : (railOf p).carried (specOf ms)[i.val]! = none ∨
        ∃ m, (railOf p).carried (specOf ms)[i.val]! = some m ∧ m.allToAll = false),
        ovf (railOf p) (specOf ms) i.val = none ∧
        (load = false → PortInv (railOf p) readP peers ((specOf ms).take i1.val)) ∧
        (load = true → LoadInv (railOf p) readL loads ((specOf ms).take i1.val)) := by
      intro hz
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · unfold ovf
        rcases hz with hz | ⟨m, hz, ha⟩
        · rw [hz]
        · rw [hz]; simp [ha]
      · intro c r
        rw [tk, peers_snoc, hP h]
        rcases hz with hz | ⟨m, hz, ha⟩
        · rw [hz]; simp
        · rw [hz]; simp [ha]
      · intro c h'
        obtain ⟨a, b⟩ := hL h c h'
        rw [tk, outgoing_snoc, incoming_snoc, ← a, ← b]
        rcases hz with hz | ⟨m, hz, ha⟩
        · rw [hz]; simp
        · rw [hz]; simp [ha]
    have next := fun (p' : P) (l' : scenario.compile.notify.Loads L) hP' hL' =>
      aggregate_loop_refines MI TP TL p hp load hload good n ms mark hv flows hg readP htp readL htl
        i1 (by omega) p' l' hP' hL'
    have unfold_at := scenario.compile.notify.aggregate_loop.eq_def MI TP TL ⟨p⟩ load flows
    cases hm : ms[i.val]! with
    | none =>
      rw [hm] at get
      obtain ⟨o, hP', hL'⟩ := skip (.inl (by simp [get, Rail.carried]))
      rw [List.findSome?_cons_of_isNone (by simp [o])]
      have st : ∀ pp ll, scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows pp ll n i =
          scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows pp ll n i1 := by
        intro pp ll; rw [unfold_at]; simp [lt', msg, hm, hi1]
      rw [st]
      exact next peers loads hP' hL'
    | some m =>
      rw [hm] at get
      have together := same_server_refines p hp m.source m.target
      simp only [Option.map_some] at get
      have car : (railOf p).carried (specOf ms)[i.val]! =
          if (railOf p).together m.source.val m.target.val then some (toSpec m) else none := by
        rw [get]; exact carried_toSpec _ m
      by_cases ha : m.all_to_all = true
      · by_cases hc : (railOf p).together m.source.val m.target.val = true
        · simp only [hc, ↓reduceIte] at car
          by_cases hl : load = true
          · have inv := hL hl
            have al := add_load_refines TL readL htl (railOf p) loads _ inv i m hc ha
            have tk' : (specOf ms).take i.val ++ [some (toSpec m)] = (specOf ms).take i1.val := by
              rw [tk, get]
            dsimp only at al
            rw [tk'] at al
            have hrl : (railOf p).load = true := hload ▸ hl
            have ov : ovf (railOf p) (specOf ms) i.val =
                if wide ≤ (railOf p).outgoing ((specOf ms).take i1.val) m.collective.val m.source.val
                then some (.outgoing i.val)
                else if wide ≤ (railOf p).incoming ((specOf ms).take i1.val) m.collective.val
                  m.target.val then some (.incoming i.val) else none := by
              unfold ovf
              rw [car]
              simp [hrl, toSpec, ha, i1v]
            split at al
            · obtain ⟨l', hl'⟩ := al
              rename_i big
              rw [List.findSome?_cons_of_isSome (by simp [ov, big]), ov]
              simp only [big, ↓reduceIte]
              refine ⟨.Outgoing i, peers, l', ?_, rfl⟩
              rw [unfold_at]
              simp [lt', msg, hm, ha, together, hc, hl, hl', branch_err, residual]
            · split at al
              · obtain ⟨l', hl'⟩ := al
                rename_i small big
                rw [List.findSome?_cons_of_isSome (by simp [ov, small, big]), ov]
                simp only [small, big, ↓reduceIte]
                refine ⟨.Incoming i, peers, l', ?_, rfl⟩
                rw [unfold_at]
                simp [lt', msg, hm, ha, together, hc, hl, hl', branch_err, residual]
              · obtain ⟨l', hl', inv'⟩ := al
                rename_i small small2
                rw [List.findSome?_cons_of_isNone (by simp [ov, small, small2])]
                have st : scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
                    n i = scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers l'
                    n i1 := by
                  rw [unfold_at]
                  simp [lt', msg, hm, ha, together, hc, hl, hl', branch_ok, hi1]
                rw [st]
                exact next peers l' (fun h => absurd (hl ▸ h) (by simp)) (fun _ => inv')
          · -- Port model: one more send of this rank.
            have hpf : load = false := by simpa using hl
            have hrl : (railOf p).load = false := hload ▸ hpf
            have ov : ovf (railOf p) (specOf ms) i.val = none := by
              unfold ovf; rw [car]; simp [hrl]
            rw [List.findSome?_cons_of_isNone (by simp [ov])]
            have inv := hP hpf
            have cnt := inv m.collective m.rank
            have le := peers_le (railOf p) ((specOf ms).take i.val) m.collective.val m.rank.val
            simp only [List.length_take, len] at le
            have sv : (core.option.Option.unwrap_or (readP peers (m.collective, m.rank)) 0#u64).val =
                (railOf p).peers ((specOf ms).take i.val) m.collective.val m.rank.val := by
              rw [unwrap_zero64]
              cases e : readP peers (m.collective, m.rank) with
              | none => rw [e] at cnt; simp [nz] at cnt; simp [val0, cnt]
              | some x => rw [e] at cnt; simp [nz] at cnt; simp [cnt.2]
            obtain ⟨s1, hs1, s1v⟩ := success (U64.add_spec
              (x := core.option.Option.unwrap_or (readP peers (m.collective, m.rank)) 0#u64)
              (y := 1#u64) (by
                have h2 := usize_le_u64 n
                have h3 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
                rw [h3, show (1#u64).val = 1 from rfl, sv]
                omega))
            obtain ⟨p1, hp1, rp1⟩ := htp.put peers (m.collective, m.rank) s1
            have inv' : PortInv (railOf p) readP p1 ((specOf ms).take i1.val) := by
              intro c r
              rw [tk, peers_snoc, rp1, car]
              by_cases k : (c, r) = (m.collective, m.rank)
              · obtain ⟨rfl, rfl⟩ : c = m.collective ∧ r = m.rank := by cases k; exact ⟨rfl, rfl⟩
                simp [nz, s1v, sv, toSpec, ha]
              · rw [Function.update_of_ne k, inv c r]
                have k' : ¬ (m.collective.val = c.val ∧ m.rank.val = r.val) := by
                  rintro ⟨e1, e2⟩
                  exact k (by rw [val_inj64.mp e1.symm, val_inj32.mp e2.symm])
                simp [toSpec, ha, k']
            have st : scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
                n i = scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows p1 loads
                n i1 := by
              rw [unfold_at]
              simp [lt', msg, hm, ha, together, hc, hpf, htp.get, lift, hs1, hp1, hi1]
            rw [st]
            exact next p1 loads (fun _ => inv') (fun h => absurd h (by simp [hpf]))
        · -- Not on one server: NVLink does not carry it.
          have hz : (railOf p).carried (specOf ms)[i.val]! = none := by
            rw [car]; simp [hc]
          obtain ⟨o, hP', hL'⟩ := skip (.inl hz)
          rw [List.findSome?_cons_of_isNone (by simp [o])]
          have st : scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
              n i = scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
              n i1 := by
            rw [unfold_at]
            have hc' : (railOf p).together m.source.val m.target.val = false := by simpa using hc
            simp [lt', msg, hm, ha, together, hc', hi1]
          rw [st]
          exact next peers loads hP' hL'
      · -- Not an all-to-all: it adds no count and no load.
        have hz : (railOf p).carried (specOf ms)[i.val]! = none ∨
            ∃ m, (railOf p).carried (specOf ms)[i.val]! = some m ∧ m.allToAll = false := by
          rw [car]
          split
          · exact .inr ⟨_, rfl, by simpa [toSpec] using ha⟩
          · exact .inl rfl
        obtain ⟨o, hP', hL'⟩ := skip hz
        rw [List.findSome?_cons_of_isNone (by simp [o])]
        have ha' : m.all_to_all = false := by simpa using ha
        have st : scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
            n i = scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ load flows peers loads
            n i1 := by
          rw [unfold_at]
          simp [lt', msg, hm, ha', hi1]
        rw [st]
        exact next peers loads hP' hL'
  · have ge : ¬ i < n := by scalar_tac
    have eq : i.val = n.val := by omega
    have tk : (specOf ms).take i.val = specOf ms := by rw [eq, ← len, List.take_length]
    rw [eq, Nat.sub_self, List.range'_zero, List.findSome?_nil]
    refine ⟨peers, loads, ?_, fun h => tk ▸ hP h, fun h => tk ▸ hL h⟩
    rw [scenario.compile.notify.aggregate_loop.eq_def]
    simp only [ge, ↓reduceIte]
termination_by n.val - i.val
decreasing_by all_goals exact dec

end NvlinkProof
