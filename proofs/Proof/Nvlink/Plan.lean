import Proof.Nvlink.Lower

/-! NVLink lowering of a whole workload: on the rail fabric, every same-server collective message
gets the specification's delay and every ordered host pair its lane, or the workload is refused
with the specification's first refusal. Off the rail fabric nothing changes. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

private theorem residual (e : scenario.compile.notify.Refusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame scenario.compile.notify.Refusal) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A successful map of the specification's step yields every flow's delay from `i` on. -/
theorem steps_ok (R : Rail) (fs : List (Option Message)) (i : Nat) (ds : List (Option Nat))
    (h : ((fs.drop i).zipIdx i).mapM (stepAt R fs) = .ok ds) :
    ds = (List.range' i (fs.length - i)).map (dAt R fs) := by
  induction ds generalizing i with
  | nil =>
    by_cases hi : i < fs.length
    · rw [drop_zipIdx fs i hi, List.mapM_cons] at h
      cases e : stepAt R fs (fs[i]!, i) with
      | error x => rw [e] at h; cases h
      | ok y =>
        rw [e, except_ok_bind] at h
        cases e2 : ((fs.drop (i + 1)).zipIdx (i + 1)).mapM (stepAt R fs) with
        | error x => rw [e2] at h; cases h
        | ok zs => rw [e2] at h; cases h
    · rw [show fs.length - i = 0 by omega]; rfl
  | cons d ds ih =>
    by_cases hi : i < fs.length
    · rw [drop_zipIdx fs i hi, List.mapM_cons] at h
      cases e : stepAt R fs (fs[i]!, i) with
      | error x => rw [e] at h; cases h
      | ok y =>
        rw [e, except_ok_bind] at h
        cases e2 : ((fs.drop (i + 1)).zipIdx (i + 1)).mapM (stepAt R fs) with
        | error x => rw [e2] at h; cases h
        | ok zs =>
          rw [e2] at h
          have hh : (y :: zs) = d :: ds := by cases h; rfl
          obtain ⟨rfl, rfl⟩ := List.cons.inj hh
          rw [ih (i + 1) e2, show fs.length - i = (fs.length - (i + 1)) + 1 by omega,
            List.range'_succ, List.map_cons]
          congr 1
          simp only [stepAt, dAt] at e ⊢
          split at e
          · cases e; rfl
          · split at e
            · rename_i hd; cases e; rw [hd]
            · cases e
    · have : fs.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at h
      cases h

theorem delays_getD (R : Rail) (fs : List (Option Message)) (j : Nat) :
    (delays R fs).getD j none = dAt R fs j := by
  by_cases hj : j < fs.length
  · simp [delays, List.getD_eq_getElem?_getD, List.getElem?_range hj]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [delays_length]; omega)]
    unfold dAt
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem plan_eq (R : Rail) (fs : List (Option Message)) :
    R.plan fs = match (List.range' 0 fs.length).findSome? (ovf R fs) with
      | some e => .error e
      | none => ((fs.drop 0).zipIdx 0).mapM (stepAt R fs) := by
  rw [Rail.plan, overflow_eq]; rfl

/-- On the rail fabric, with empty tables and no notify yet: the specification's delays for
every flow and lanes for every pair, or its first refusal. -/
theorem plan_rail {F P L N : Type} (MI : scenario.compile.notify.Messages F)
    (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (TN : scenario.compile.notify.Table N (U64 × U64) U64)
    (p : topos.rail.RailProfile) (hp : Positive p)
    (good : F → Prop) (n : Usize) (ms : List (Option RMsg)) (mark : F → Nat → Option Nat)
    (hv : Reads MI good n ms mark) (flows : F) (hg : good flows) (hm0 : ∀ j, mark flows j = none)
    (readP : P → U64 × U32 → Option U64) (htp : Tbl TP readP) (peers : P)
    (hp0 : ∀ k, readP peers k = none)
    (readL : L → U64 × U64 → Option U128) (htl : Tbl TL readL)
    (loads : scenario.compile.notify.Loads L)
    (hl0 : ∀ k, readL loads.outgoing k = none ∧ readL loads.incoming k = none)
    (readN : N → U64 × U64 → Option U64) (htn : Tbl TN readN) (lanes : N)
    (hn0 : ∀ k, readN lanes k = none) :
    match (railOf p).plan (specOf ms) with
    | .error e => ∃ r f' p' l' n', scenario.compile.notify.plan MI TP TL TN (.Rail p) flows peers
        loads lanes = ok (.Err r, f', p', l', n') ∧ refusalOf r = e
    | .ok ds => ∃ f' p' l' n', scenario.compile.notify.plan MI TP TL TN (.Rail p) flows peers
        loads lanes = ok (.Ok (), f', p', l', n') ∧ good f' ∧ (∀ j, mark f' j = ds.getD j none) ∧
        ∀ s t, vals (readN n' (s, t)) = lane (specOf ms) ds (s.val, t.val) := by
  have len : (specOf ms).length = n.val := by rw [specOf_length, hv.len]
  have agg := aggregate_loop_refines MI TP TL p hp (railOf p).load rfl good n ms mark hv flows hg
    readP htp readL htl 0#usize (by simp) peers loads
    (fun _ c r => by simp [hp0, nz, Rail.peers, Rail.messages])
    (fun _ c h => by simp [(hl0 _).1, (hl0 _).2, val0, Rail.outgoing, Rail.incoming, Rail.messages])
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at agg
  have red : ∀ (r : core.result.Result Unit scenario.compile.notify.Refusal) p' l',
      scenario.compile.notify.aggregate_loop MI TP TL ⟨p⟩ (railOf p).load flows peers loads n
        0#usize = ok (r, p', l') →
      scenario.compile.notify.plan MI TP TL TN (.Rail p) flows peers loads lanes =
        (match r with
        | .Err e => ok (.Err e, flows, p', l', lanes)
        | .Ok () => (do
          let (r1, f1, n1) ← scenario.compile.notify.lower MI TP TL TN ⟨p⟩ (railOf p).load flows
            p' l' lanes
          ok (r1, f1, p', l', n1))) := by
    intro r p' l' h
    simp only [scenario.compile.notify.plan, topos.rail.ServerLocality.new, bind_ok]
    cases hmd : p.nvlink_delay_model <;>
    · have hl : (railOf p).load = (p.nvlink_delay_model matches .Load) := rfl
      simp only [hmd] at hl
      rw [hl] at h
      simp only [bind_ok, scenario.compile.notify.aggregate, hv.count flows hg, h]
      cases r with
      | Err e => simp [branch_err, residual]
      | Ok u => simp [branch_ok, hl]
  rw [plan_eq, len]
  cases hov : (List.range' 0 n.val).findSome? (ovf (railOf p) (specOf ms)) with
  | some e =>
    rw [hov] at agg
    obtain ⟨r, p', l', h, hr⟩ := agg
    exact ⟨r, flows, p', l', lanes, by rw [red _ _ _ h], hr⟩
  | none =>
    rw [hov] at agg
    obtain ⟨p', l', h, fP, fL⟩ := agg
    have low := lower_loop_refines MI TP TL TN p hp (railOf p).load rfl good n ms mark hv readP
      htp readL htl readN htn p' l' ⟨fP, fL⟩ 0#usize (by simp) flows hg (fun j _ => hm0 j) lanes
      (fun s t => by simp [hn0, lane])
    simp only [show (0#usize : Usize).val = 0 from rfl] at low
    have hl : ∀ x, scenario.compile.notify.lower MI TP TL TN ⟨p⟩ (railOf p).load flows p' l' lanes =
        x → scenario.compile.notify.lower_loop MI TP TL TN ⟨p⟩ (railOf p).load flows p' l' lanes n
          0#usize = x := by
      intro x hx; rw [← hx]; simp [scenario.compile.notify.lower, hv.count flows hg]
    cases hres : (((specOf ms).drop 0).zipIdx 0).mapM (stepAt (railOf p) (specOf ms)) with
    | error e =>
      rw [hres] at low
      obtain ⟨r, f', l'', run, hr⟩ := low
      refine ⟨r, f', p', l', l'', ?_, hr⟩
      rw [red _ _ _ h]
      simp [scenario.compile.notify.lower, hv.count flows hg, run]
    | ok ds =>
      rw [hres] at low
      obtain ⟨f', l'', run, g', marks, lanes'⟩ := low
      have hds : ds = delays (railOf p) (specOf ms) := by
        rw [steps_ok _ _ 0 ds hres, delays, List.range_eq_range']; simp
      refine ⟨f', p', l', l'', ?_, g', fun j => ?_, fun s t => ?_⟩
      · rw [red _ _ _ h]
        simp [scenario.compile.notify.lower, hv.count flows hg, run]
      · rw [marks j, hds, delays_getD]; simp
      · rw [lanes' s t, hds]

/-- Off the rail fabric NVLink lowering changes nothing. -/
theorem plan_not_rail {F P L N : Type} (MI : scenario.compile.notify.Messages F)
    (TP : scenario.compile.notify.Table P (U64 × U32) U64)
    (TL : scenario.compile.notify.Table L (U64 × U64) U128)
    (TN : scenario.compile.notify.Table N (U64 × U64) U64)
    (profile : topos.build.TopologyProfile) (hp : ∀ p, profile ≠ .Rail p) (flows : F) (peers : P)
    (loads : scenario.compile.notify.Loads L) (lanes : N) :
    scenario.compile.notify.plan MI TP TL TN profile flows peers loads lanes =
      ok (.Ok (), flows, peers, loads, lanes) := by
  cases profile with
  | Rail p => exact absurd rfl (hp p)
  | _ => rfl

/-- One flow's candidate for its pair's lane. -/
def laneEntry (pair : Nat × Nat) (x : Option Message × Option Nat) : Option Nat :=
  match x with
  | (some m, some d) => if (m.source, m.target) = pair then some (d - 1) else none
  | _ => none

theorem lane_eq (fs : List (Option Message)) (ds : List (Option Nat)) (pair : Nat × Nat) :
    lane fs ds pair = ((fs.zip ds).filterMap (laneEntry pair)).min? := by
  simp only [lane]
  congr 2
  funext x
  rcases x with ⟨_ | m, _ | d⟩ <;> rfl

/-- Every message NVLink carries has a lane on its pair, below its delay: the notify's lead is
at least one nanosecond, and its timer (`timer_refines`) applies. -/
theorem lane_below (fs : List (Option Message)) (ds : List (Option Nat)) (j : Nat)
    (hj : j < fs.length) (hl : fs.length = ds.length) (m : Message) (d : Nat)
    (hm : fs[j]! = some m) (hd : ds[j]! = some d) (pos : 0 < d) :
    ∃ l, lane fs ds (m.source, m.target) = some l ∧ l < d := by
  have mem : d - 1 ∈ (fs.zip ds).filterMap (laneEntry (m.source, m.target)) := by
    rw [List.mem_filterMap]
    refine ⟨(fs[j]!, ds[j]!), ?_, by simp [hm, hd, laneEntry]⟩
    rw [getElem!_pos fs j hj, getElem!_pos ds j (hl ▸ hj)]
    exact List.mem_iff_getElem.mpr ⟨j, by simp [hj, hl ▸ hj], by simp⟩
  rw [lane_eq]
  cases e : ((fs.zip ds).filterMap (laneEntry (m.source, m.target))).min? with
  | none => rw [List.min?_eq_none_iff] at e; rw [e] at mem; simp at mem
  | some l =>
    refine ⟨l, rfl, ?_⟩
    have := (List.min?_eq_some_iff' .. |>.mp e).2 _ mem
    omega

end NvlinkProof
