import Proof.Nvlink.Aggregate

/-! The second pass of NVLink lowering: every same-server message's delay and its pair's lane,
in flow order, with the first message that has no delay. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

/-- The tables after the first pass, for the model in use. -/
def Full {P L : Type} (R : Rail) (load : Bool) (readP : P → U64 × U32 → Option U64) (peers : P)
    (readL : L → U64 × U64 → Option U128) (loads : scenario.compile.notify.Loads L)
    (fs : List (Option Message)) : Prop :=
  (load = false → PortInv R readP peers fs) ∧ (load = true → LoadInv R readL loads fs)

/-- One message's delay, from the counts or the loads of the whole workload. -/
theorem delay_of_refines {P L : Type} (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (p : topos.rail.RailProfile) (hp : Positive p) (load : Bool) (hload : load = (railOf p).load)
    (readP : P → U64 × U32 → Option U64) (htp : Tbl TP readP)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL) (peers : P)
    (loads : scenario.compile.notify.Loads L) (fs : List (Option Message))
    (full : Full (railOf p) load readP peers readL loads fs) (i : Nat) (hi : i < fs.length)
    (m : RMsg) (hm : (railOf p).carried fs[i]! = some (toSpec m)) :
    ∃ o, scenario.compile.notify.delay_of TP TL ⟨p⟩ load peers loads m = ok o ∧
      vals o = (railOf p).delayOf fs (toSpec m) := by
  unfold scenario.compile.notify.delay_of
  by_cases ha : m.all_to_all = true
  · by_cases hl : load = true
    · have hrl : (railOf p).load = true := hload ▸ hl
      obtain ⟨a, -⟩ := full.2 hl m.collective m.source
      obtain ⟨-, b⟩ := full.2 hl m.collective m.target
      obtain ⟨o, ho, ov⟩ := load_delay_refines p hp m.bytes
        (core.option.Option.unwrap_or (readL loads.outgoing (m.collective, m.source)) 0#u128)
        (core.option.Option.unwrap_or (readL loads.incoming (m.collective, m.target)) 0#u128)
        m.mtu
      refine ⟨o, by simp [ha, hl, htl.get, lift, ho], ?_⟩
      rw [ov, unwrap_zero128, unwrap_zero128, a, b]
      simp [Rail.delayOf, toSpec, ha, hrl]
    · have hpf : load = false := by simpa using hl
      have hrl : (railOf p).load = false := hload ▸ hpf
      have cnt := full.1 hpf m.collective m.rank
      have pos := peers_pos (railOf p) fs i hi (toSpec m) hm (by simpa [toSpec] using ha)
      simp only [toSpec] at pos
      obtain ⟨x, hx, xv⟩ : ∃ x, readP peers (m.collective, m.rank) = some x ∧
          x.val = (railOf p).peers fs m.collective.val m.rank.val := by
        cases e : readP peers (m.collective, m.rank) with
        | none => rw [e] at cnt; simp [nz] at cnt; omega
        | some x => rw [e] at cnt; simp [nz] at cnt; exact ⟨x, rfl, cnt.2⟩
      obtain ⟨o, ho, ov⟩ := message_delay_refines p hp m.bytes x m.mtu
      refine ⟨o, by simp [ha, hpf, htp.get, lift, hx, ho], ?_⟩
      rw [ov, xv]
      simp [Rail.delayOf, toSpec, ha, hrl]
  · have ha' : m.all_to_all = false := by simpa using ha
    obtain ⟨o, ho, ov⟩ := message_delay_refines p hp m.bytes 1#u64 m.mtu
    exact ⟨o, by simp [ha', ho], by rw [ov]; simp [Rail.delayOf, toSpec, ha']⟩

/-- Flow `j`'s delay, `none` if NVLink does not carry it (or if it has none). -/
def dAt (R : Rail) (fs : List (Option Message)) (j : Nat) : Option Nat :=
  match R.carried fs[j]! with
  | none => none
  | some m => R.delayOf fs m

/-- The body of `Rail.plan`'s map over the flows. -/
def stepAt (R : Rail) (fs : List (Option Message)) : Option Message × Nat → Except Refusal (Option Nat)
  | (f, i) =>
    match R.carried f with
    | none => .ok none
    | some m => match R.delayOf fs m with
      | some d => .ok (some d)
      | none => .error (.delay i)

/-- Every flow's delay. -/
def delays (R : Rail) (fs : List (Option Message)) : List (Option Nat) :=
  (List.range fs.length).map (dAt R fs)

theorem delays_length (R : Rail) (fs : List (Option Message)) : (delays R fs).length = fs.length := by
  simp [delays]

theorem delays_take_succ (R : Rail) (fs : List (Option Message)) (i : Nat) (hi : i < fs.length) :
    (delays R fs).take (i + 1) = (delays R fs).take i ++ [dAt R fs i] := by
  rw [List.take_add_one]
  simp [delays, List.getElem?_range hi]

/-- A serialization of at least one byte takes at least one nanosecond. -/
theorem serialize_pos (R : Rail) (hr : 0 < R.rate) (bytes : Nat) (hb : 0 < bytes) :
    0 < R.serialize bytes := by
  simp only [Rail.serialize, ceilDiv]
  apply Nat.div_pos _ hr
  have : 1 ≤ scale * bytes := Nat.one_le_iff_ne_zero.mpr (by simp [scale]; omega)
  omega

/-- A delay with port work and a packet takes at least 2 ns: each lane is at least 1 ns. -/
theorem delay_ge_two (R : Rail) (hr : 0 < R.rate) (work packet : Nat) (hw : 0 < work)
    (hp : 0 < packet) : 2 ≤ R.delay work packet := by
  have := serialize_pos R hr work hw
  have := serialize_pos R hr packet hp
  simp only [Rail.delay]
  omega

theorem fits_ge {x d : Nat} (hx : 2 ≤ x) (h : fits x = some d) : 2 ≤ d := by
  simp only [fits] at h
  split at h <;> simp at h
  omega

theorem portDelay_ge (R : Rail) (hr : 0 < R.rate) {b k mtu d : Nat}
    (h : R.portDelay b k mtu = some d) : 2 ≤ d := by
  simp only [Rail.portDelay] at h
  split at h
  · simp at h
  · rename_i hz
    exact fits_ge (delay_ge_two R hr _ _ (Nat.mul_pos (by omega) (by omega)) (by omega)) h

theorem loadDelay_ge (R : Rail) (hr : 0 < R.rate) {b row col mtu d : Nat}
    (h : R.loadDelay b row col mtu = some d) : 2 ≤ d := by
  simp only [Rail.loadDelay] at h
  split at h
  · simp at h
  · exact fits_ge (delay_ge_two R hr _ _ (by omega) (by omega)) h

/-- Every NVLink delay is at least 2 ns. -/
theorem delayOf_ge (R : Rail) (hr : 0 < R.rate) (fs : List (Option Message)) (m : Message)
    (d : Nat) (h : R.delayOf fs m = some d) : 2 ≤ d := by
  simp only [Rail.delayOf] at h
  split at h
  · split at h
    · exact loadDelay_ge R hr h
    · exact portDelay_ge R hr h
  · exact portDelay_ge R hr h

theorem except_ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    ((Except.ok x : Except ε α) >>= f) = f x := rfl

theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl

theorem drop_zipIdx (fs : List (Option Message)) (i : Nat) (hi : i < fs.length) :
    (fs.drop i).zipIdx i = (fs[i]!, i) :: (fs.drop (i + 1)).zipIdx (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, getElem!_pos fs i hi]
  rfl

theorem lanes_le (R : Rail) (fs : List (Option Message)) (i : Nat) :
    ((fs.take i).length = ((delays R fs).take i).length) := by
  simp [delays_length]

/-- The second pass from flow `i`: each same-server message's delay and lane, or the first
message without a delay. -/
theorem lower_loop_refines {F P L N : Type} (MI : scenario.compile.notify.Messages F)
    (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (TN : scenario.compile.notify.Table N (U64 × U64) U64)
    (p : topos.rail.RailProfile) (hp : Positive p) (load : Bool) (hload : load = (railOf p).load)
    (good : F → Prop) (n : Usize) (ms : List (Option RMsg)) (mark : F → Nat → Option Nat)
    (hv : Reads MI good n ms mark)
    (readP : P → U64 × U32 → Option U64) (htp : Tbl TP readP)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL)
    (readN : N → U64 × U64 → Option U64) (htn : Tbl TN readN)
    (peers : P) (loads : scenario.compile.notify.Loads L)
    (full : Full (railOf p) load readP peers readL loads (specOf ms))
    (i : Usize) (hi : i.val ≤ n.val) (flows : F) (hg : good flows)
    (hmark : ∀ j, i.val ≤ j → mark flows j = none) (lanes : N)
    (hlanes : ∀ s t, vals (readN lanes (s, t)) =
      lane ((specOf ms).take i.val) ((delays (railOf p) (specOf ms)).take i.val) (s.val, t.val)) :
    match (((specOf ms).drop i.val).zipIdx i.val).mapM (stepAt (railOf p) (specOf ms)) with
    | .error e => ∃ r f' l', scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load flows peers
        loads lanes n i = ok (.Err r, f', l') ∧ refusalOf r = e
    | .ok _ => ∃ f' l', scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load flows peers
        loads lanes n i = ok (.Ok (), f', l') ∧ good f' ∧
        (∀ j, mark f' j = if j < i.val then mark flows j else dAt (railOf p) (specOf ms) j) ∧
        ∀ s t, vals (readN l' (s, t)) =
          lane (specOf ms) (delays (railOf p) (specOf ms)) (s.val, t.val) := by
  have len : (specOf ms).length = n.val := by rw [specOf_length, hv.len]
  have hr := hp.rate
  have unfold_at := scenario.compile.notify.lower_loop.eq_def MI TP TL TN ⟨p⟩ load
  by_cases lt : i.val < n.val
  · have lt' : i < n := by scalar_tac
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := n.hBounds; scalar_tac))
    simp at i1v
    have dec : n.val - i1.val < n.val - i.val := by omega
    have tk := take_succ_eq (specOf ms) i.val (by rw [len]; exact lt)
    have dk := delays_take_succ (railOf p) (specOf ms) i.val (by rw [len]; exact lt)
    rw [← i1v] at tk dk
    have msg := hv.message flows hg i lt
    have get := specOf_get ms i.val (by rw [hv.len]; exact lt)
    rw [drop_zipIdx (specOf ms) i.val (by rw [len]; exact lt), List.mapM_cons, ← i1v]
    have next := fun (f' : F) (hg' : good f') (hm' : ∀ j, i1.val ≤ j → mark f' j = none)
        (l' : N) hl' =>
      lower_loop_refines MI TP TL TN p hp load hload good n ms mark hv readP htp readL htl readN
        htn peers loads full i1 (by omega) f' hg' hm' l' hl'
    -- A flow NVLink does not carry: no delay, no mark, no lane.
    have skip : (railOf p).carried (specOf ms)[i.val]! = none → (∀ s t, vals (readN lanes (s, t)) =
        lane ((specOf ms).take i1.val) ((delays (railOf p) (specOf ms)).take i1.val)
          (s.val, t.val)) ∧ dAt (railOf p) (specOf ms) i.val = none ∧
        stepAt (railOf p) (specOf ms) ((specOf ms)[i.val]!, i.val) = .ok none := by
      intro hz
      have dz : dAt (railOf p) (specOf ms) i.val = none := by unfold dAt; rw [hz]
      refine ⟨fun s t => ?_, dz, by simp only [stepAt]; rw [hz]⟩
      rw [tk, dk, lane_snoc _ _ (lanes_le _ _ _), hlanes, dz]
      cases (specOf ms)[i.val]! <;> rfl
    have finish : ∀ (x : Option Nat) (f' : F) (l' : N), good f' →
        (∀ j, i1.val ≤ j → mark f' j = none) →
        (∀ j, j < i1.val → mark f' j = if j < i.val then mark flows j else
          dAt (railOf p) (specOf ms) j) →
        (∀ s t, vals (readN l' (s, t)) = lane ((specOf ms).take i1.val)
          ((delays (railOf p) (specOf ms)).take i1.val) (s.val, t.val)) →
        scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load flows peers loads lanes n i =
          scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load f' peers loads l' n i1 →
        match ((((specOf ms).drop i1.val).zipIdx i1.val).mapM (stepAt (railOf p) (specOf ms)) >>=
            fun bs => pure (x :: bs)) with
        | .error e => ∃ r f'' l'', scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load flows
            peers loads lanes n i = ok (.Err r, f'', l'') ∧ refusalOf r = e
        | .ok _ => ∃ f'' l'', scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ load flows peers
            loads lanes n i = ok (.Ok (), f'', l'') ∧ good f'' ∧
            (∀ j, mark f'' j = if j < i.val then mark flows j else dAt (railOf p) (specOf ms) j) ∧
            ∀ s t, vals (readN l'' (s, t)) =
              lane (specOf ms) (delays (railOf p) (specOf ms)) (s.val, t.val) := by
      intro x f' l' hg' hm' hb hl' st
      have ih := next f' hg' hm' l' hl'
      rw [st]
      cases hres : (((specOf ms).drop i1.val).zipIdx i1.val).mapM (stepAt (railOf p) (specOf ms)) with
      | error e =>
        rw [hres] at ih
        exact ih
      | ok ds =>
        rw [hres] at ih
        obtain ⟨f'', l'', run, g'', marks, lanes''⟩ := ih
        refine ⟨f'', l'', run, g'', fun j => ?_, lanes''⟩
        rw [marks j]
        by_cases j1 : j < i1.val
        · simp only [j1, ↓reduceIte]; exact hb j j1
        · have : ¬ j < i.val := by omega
          simp only [j1, this, ↓reduceIte]
    cases hm : ms[i.val]! with
    | none =>
      rw [hm] at get
      obtain ⟨hl', dz, st⟩ := skip (by simp [get, Rail.carried])
      rw [st, except_ok_bind]
      apply finish none flows lanes hg (fun j hj => hmark j (by omega)) _ hl'
      · rw [unfold_at]; simp [lt', msg, hm, hi1]
      · intro j hj
        by_cases jl : j < i.val
        · rw [if_pos jl]
        · rw [if_neg jl, hmark j (by omega)]
          have : j = i.val := by omega
          rw [this, dz]
    | some m =>
      rw [hm] at get
      simp only [Option.map_some] at get
      have together := same_server_refines p hp m.source m.target
      have car : (railOf p).carried (specOf ms)[i.val]! =
          if (railOf p).together m.source.val m.target.val then some (toSpec m) else none := by
        rw [get]; exact carried_toSpec _ m
      by_cases hc : (railOf p).together m.source.val m.target.val = true
      · simp only [hc, ↓reduceIte] at car
        obtain ⟨o, ho, ov⟩ := delay_of_refines TP TL p hp load hload readP htp readL htl peers loads
          (specOf ms) full i.val (by rw [len]; exact lt) m car
        have dv : dAt (railOf p) (specOf ms) i.val = (railOf p).delayOf (specOf ms) (toSpec m) := by
          unfold dAt; rw [car]
        cases o with
        | none =>
          have none' : (railOf p).delayOf (specOf ms) (toSpec m) = none := by simpa using ov.symm
          have st : stepAt (railOf p) (specOf ms) ((specOf ms)[i.val]!, i.val) =
              .error (.delay i.val) := by simp only [stepAt]; rw [car]; simp [none']
          rw [st, except_error_bind]
          refine ⟨.Delay i, flows, lanes, ?_, rfl⟩
          rw [unfold_at]
          simp [lt', msg, hm, together, hc, ho]
        | some d =>
          have some' : (railOf p).delayOf (specOf ms) (toSpec m) = some d.val := by simpa using ov.symm
          have st : stepAt (railOf p) (specOf ms) ((specOf ms)[i.val]!, i.val) =
              .ok (some d.val) := by simp only [stepAt]; rw [car]; simp [some']
          rw [st, except_ok_bind]
          have pos := delayOf_ge (railOf p) hr _ _ _ some'
          obtain ⟨f1, hf1, g1, m1⟩ := hv.notify flows hg i d lt
          obtain ⟨d1, hd1, d1v⟩ := success (U64.sub_spec (x := d) (y := 1#u64) (by simp; omega))
          -- The new lane: the delay minus one, or the smaller with the pair's lane so far.
          let lane1 : U64 := (readN lanes (m.source, m.target)).elim d1
            (fun x => core.cmp.impls.OrdU64.min x d1)
          have lane1v : lane1.val = match NvlinkSpec.lane ((specOf ms).take i.val)
              ((delays (railOf p) (specOf ms)).take i.val) (m.source.val, m.target.val) with
              | none => d.val - 1
              | some l => min l (d.val - 1) := by
            have hl0 := hlanes m.source m.target
            simp only [lane1]
            cases e : readN lanes (m.source, m.target) with
            | none => rw [e] at hl0; rw [← hl0]; simp [d1v]
            | some x => rw [e] at hl0; rw [← hl0]; simp [min_u64, d1v]
          obtain ⟨n1, hn1, rn1⟩ := htn.put lanes (m.source, m.target) lane1
          apply finish (some d.val) f1 n1 g1
          · intro j hj
            rw [m1, Function.update_of_ne (by omega), hmark j (by omega)]
          · intro j hj
            rw [m1]
            by_cases ji : j = i.val
            · subst ji; simp [dv, some']
            · rw [Function.update_of_ne ji]
              have : j < i.val := by omega
              simp only [this, ↓reduceIte]
          · intro s t
            rw [tk, dk, lane_snoc _ _ (lanes_le _ _ _), dv, some', get, rn1]
            by_cases k : (s, t) = (m.source, m.target)
            · obtain ⟨rfl, rfl⟩ : s = m.source ∧ t = m.target := by cases k; exact ⟨rfl, rfl⟩
              simp only [Function.update_self, vals_some, toSpec, ↓reduceIte, lane1v]
              cases NvlinkSpec.lane ((specOf ms).take i.val)
                ((delays (railOf p) (specOf ms)).take i.val) (m.source.val, m.target.val) <;> rfl
            · rw [Function.update_of_ne k, hlanes]
              have k' : ¬ (m.source.val, m.target.val) = (s.val, t.val) := by
                intro e
                obtain ⟨e1, e2⟩ := Prod.mk.inj e
                exact k (by rw [val_inj64.mp e1.symm, val_inj64.mp e2.symm])
              simp [toSpec, k']
          · rw [unfold_at]
            simp only [lt', ↓reduceIte, msg, hm, bind_ok, together, hc, ho, hf1, htn.get]
            split
            · rename_i e
              have : lane1 = d1 := by simp only [lane1, e, Option.elim]
              rw [this] at hn1
              simp [hd1, hn1, hi1]
            · rename_i x e
              have : lane1 = core.cmp.impls.OrdU64.min x d1 := by simp only [lane1, e, Option.elim]
              rw [this] at hn1
              simp [hd1, hn1, hi1]
      · have hz : (railOf p).carried (specOf ms)[i.val]! = none := by rw [car]; simp [hc]
        obtain ⟨hl', dz, st⟩ := skip hz
        rw [st, except_ok_bind]
        have hc' : (railOf p).together m.source.val m.target.val = false := by simpa using hc
        apply finish none flows lanes hg (fun j hj => hmark j (by omega)) _ hl'
        · rw [unfold_at]; simp [lt', msg, hm, together, hc', hi1]
        · intro j hj
          by_cases jl : j < i.val
          · rw [if_pos jl]
          · rw [if_neg jl, hmark j (by omega)]
            have : j = i.val := by omega
            rw [this, dz]
  · have ge : ¬ i < n := by scalar_tac
    have eq : i.val = n.val := by omega
    have hd : (specOf ms).drop i.val = [] := by rw [eq, ← len, List.drop_length]
    rw [hd]
    simp only [List.zipIdx_nil, List.mapM_nil]
    refine ⟨flows, lanes, by rw [unfold_at]; simp [ge], hg, fun j => ?_, fun s t => ?_⟩
    · by_cases jl : j < i.val
      · simp only [jl, ↓reduceIte]
      · simp only [jl, ↓reduceIte]
        rw [hmark j (by omega)]
        have : ¬ j < (specOf ms).length := by omega
        unfold dAt
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    · rw [hlanes, eq, ← len, List.take_length, ← delays_length (railOf p), List.take_length]
termination_by n.val - i.val
decreasing_by all_goals exact dec

end NvlinkProof
