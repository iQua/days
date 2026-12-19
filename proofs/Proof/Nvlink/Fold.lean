import Proof.Nvlink.Delay

/-! The sender's timer of a stage notify, and the fold of each single-server ring into one delay
per rank. -/

namespace NvlinkProof

open Aeneas Aeneas.Std Result Protocols RustRail NvlinkSpec

/-! ## The notify timer -/

def startOf : scenario.compile.notify.Start → Start
  | .Blocked => .blocked
  | .Stopped t => .stopped t.val
  | .Scheduled t => .scheduled t.val

/-- For a lane below the delay (every lane `plan` sets is), the shipped lead is the
specification's and its start is the specification's, refused when the timer leaves `u64`. -/
theorem timer_refines (delay lane offset : U64) (root : Bool) (stop : U64)
    (hl : lane.val < delay.val) :
    ∃ o, scenario.compile.notify.timer delay lane offset root stop = ok o ∧
      o.map (fun x => startOf x.2) = NvlinkSpec.timer delay.val lane.val offset.val root stop.val ∧
      ∀ x, o = some x → x.1.val = lead delay.val lane.val ∧ 0 < x.1.val := by
  obtain ⟨l, hl', lv⟩ := success (U64.sub_spec (x := delay) (y := lane) (by omega))
  have lv1 : l.val = delay.val - lane.val := lv.1
  unfold scenario.compile.notify.timer
  simp only [hl', bind_ok, lift]
  have spec := U64.checked_add_bv_spec offset l
  split at spec <;> rename_i r h <;> simp only [h]
  · obtain ⟨le, v, -⟩ := spec
    have fit : offset.val + (delay.val - lane.val) < word := by
      have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      simp only [word]; rw [this, lv1] at le; omega
    cases root with
    | false =>
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [NvlinkSpec.timer, lead, Nat.not_le.mpr fit, startOf]
      · intro x hx; cases hx; simp [lead, lv1]; omega
    | true =>
      by_cases st : r > stop
      · refine ⟨some (l, .Stopped r), by simp [st], ?_, ?_⟩
        · have : stop.val < offset.val + (delay.val - lane.val) := by
            have : stop.val < r.val := st
            rw [v, lv1] at this; exact this
          simp [NvlinkSpec.timer, Nat.not_le.mpr fit, this, startOf, v, lv1, lead]
        · intro x hx; cases hx; simp [lead, lv1]; omega
      · refine ⟨some (l, .Scheduled r), by simp [st], ?_, ?_⟩
        · have : ¬ stop.val < offset.val + (delay.val - lane.val) := by
            have : ¬ stop.val < r.val := st
            rw [v, lv1] at this; exact this
          simp [NvlinkSpec.timer, Nat.not_le.mpr fit, this, startOf, v, lv1, lead]
        · intro x hx; cases hx; simp [lead, lv1]; omega
  · refine ⟨none, rfl, ?_, by simp⟩
    have big : word ≤ offset.val + lead delay.val lane.val := by
      have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      simp only [lead, word]; rw [this, lv1] at spec; omega
    simp [NvlinkSpec.timer, big]

/-! ## Single-server rings -/

/-- A shipped ring view as the specification reads it. -/
def ringOf (g : scenario.compile.notify.Ring) : NvlinkSpec.Ring :=
  ⟨g.ring, g.all_reduce, g.hosts.val.map (·.val), g.channels.val, g.bytes.val, g.mtu.val,
    g.offset.val, g.gated⟩

def foldRefusalOf : scenario.compile.notify.FoldRefusal → FoldRefusal
  | .Delay i c m => .delay i.val c.val m.val
  | .Completion i => .completion i.val

/-- One ring's result as the specification reads it. -/
def foldOf : core.result.Result (Option U64) scenario.compile.notify.FoldRefusal →
    Except FoldRefusal (Option Nat)
  | .Ok o => .ok (vals o)
  | .Err e => .error (foldRefusalOf e)

theorem together_loop_refines (p : topos.rail.RailProfile) (hp : Positive p) (hosts : Slice U64)
    (first : U64) (r : Usize) (hr : r.val ≤ hosts.length) :
    scenario.compile.notify.together_loop ⟨p⟩ hosts first r =
      ok ((hosts.val.drop r.val).all fun h => (railOf p).together first.val h.val) := by
  rw [scenario.compile.notify.together_loop.eq_def]
  by_cases lt : r.val < hosts.length
  · have lt' : r < Slice.len hosts := by
      show r.val < (Slice.len hosts).val; rw [Slice.len_val]; exact lt
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec hosts r lt)
    obtain ⟨r1, hr1, r1v⟩ := success (Usize.add_spec (x := r) (y := 1#usize) (by
      have := Slice.length_ineq hosts; scalar_tac))
    simp at r1v
    have dec : hosts.length - r1.val < hosts.length - r.val := by omega
    have drop : hosts.val.drop r.val = x :: hosts.val.drop r1.val := by
      rw [xv, r1v]; exact List.drop_eq_getElem_cons lt
    simp only [lt', ↓reduceIte, hx, bind_ok, same_server_refines p hp, drop, List.all_cons]
    cases (railOf p).together first.val x.val with
    | false => simp
    | true =>
      simp only [↓reduceIte, hr1, bind_ok, Bool.true_and]
      exact together_loop_refines p hp hosts first r1 (by omega)
  · have ge : ¬ r < Slice.len hosts := by
      show ¬ r.val < (Slice.len hosts).val; rw [Slice.len_val]; exact lt
    have : hosts.val.drop r.val = [] := List.drop_eq_nil_of_le (by simp [Slice.length] at lt; omega)
    simp [ge, this]
termination_by hosts.length - r.val
decreasing_by exact dec

theorem single_server_refines (p : topos.rail.RailProfile) (hp : Positive p)
    (g : scenario.compile.notify.Ring) :
    scenario.compile.notify.single_server ⟨p⟩ g = ok ((railOf p).singleServer (ringOf g)) := by
  unfold scenario.compile.notify.single_server
  simp only [Rail.singleServer, ringOf, List.length_map]
  cases g.ring with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    by_cases two : 1 < g.hosts.length
    · have gt : Slice.len g.hosts > 1#usize := by
        show 1 < (Slice.len g.hosts).val; rw [Slice.len_val]; exact two
      obtain ⟨a, l, e⟩ : ∃ a l, g.hosts.val = a :: l := by
        cases h : g.hosts.val with
        | nil => simp [Slice.length, h] at two
        | cons a l => exact ⟨a, l, rfl⟩
      have h0 : (0#usize : Usize).val < g.hosts.length := by
        rw [show (0#usize : Usize).val = 0 from rfl]; omega
      obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec g.hosts 0#usize h0)
      have xa : x = a := by rw [xv]; simp [e]
      simp only [gt, ↓reduceIte, scenario.compile.notify.together, hx, bind_ok]
      rw [together_loop_refines p hp g.hosts x 1#usize (by
        rw [show (1#usize : Usize).val = 1 from rfl]; omega)]
      have hl : 0 < l.length := by
        have := two; simp only [Slice.length, e, List.length_cons] at this; omega
      simp [e, xa, hl, List.all_map, Function.comp_def]
    · have ng : ¬ Slice.len g.hosts > 1#usize := by
        show ¬ 1 < (Slice.len g.hosts).val; rw [Slice.len_val]; exact two
      simp [ng, two]

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  have := usize_le_u64 x
  exact Nat.mod_eq_of_lt (by omega)

/-- `steps` copies of one message's port delay, refused beyond `u64`. -/
theorem collective_delay_refines (p : topos.rail.RailProfile) (hp : Positive p)
    (steps msg c mtu : U64) :
    ∃ o, topos.rail.ServerLocality.single_server_collective_delay_ns ⟨p⟩ steps msg c mtu = ok o ∧
      vals o = match (railOf p).portDelay msg.val c.val mtu.val with
        | none => none
        | some d => if word ≤ steps.val * d then none else some (steps.val * d) := by
  obtain ⟨o, ho, ov⟩ := message_delay_refines p hp msg c mtu
  unfold topos.rail.ServerLocality.single_server_collective_delay_ns
  simp only [ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, by simp at ov; rw [← ov]; rfl⟩
  | some d =>
    simp at ov
    rw [← ov]
    have spec := U64.checked_mul_bv_spec steps d
    have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    split at spec <;> rename_i r h
    · obtain ⟨le, v, -⟩ := spec
      refine ⟨some r, by simp [h], ?_⟩
      have : ¬ word ≤ steps.val * d.val := by simp only [word]; rw [mx] at le; omega
      simp [this, v]
    · refine ⟨none, by simp [h], ?_⟩
      have : word ≤ steps.val * d.val := by simp only [word]; rw [mx] at spec; omega
      simp [this]

/-- One collective: kept unless it is a single-server ring, else the specification's folded
delay or refusal. The premise holds for every slice: its `u64` hosts occupy at most `isize::MAX`
bytes. -/
theorem fold_one_refines (p : topos.rail.RailProfile) (hp : Positive p) (index : Usize)
    (g : scenario.compile.notify.Ring) (hlen : g.hosts.length < 2 ^ 63) :
    ∃ r, scenario.compile.notify.fold_one ⟨p⟩ index g = ok r ∧
      foldOf r = (railOf p).foldOne index.val (ringOf g) := by
  unfold scenario.compile.notify.fold_one
  rw [single_server_refines p hp g]
  simp only [bind_ok, Rail.foldOne]
  by_cases ss : (railOf p).singleServer (ringOf g) = true
  · simp only [ss, ↓reduceIte, Bool.not_true]
    have two : 1 < g.hosts.length := by
      simp only [Rail.singleServer, ringOf, List.length_map, Bool.and_eq_true,
        decide_eq_true_eq] at ss
      exact ss.1.2
    have hlen' : g.hosts.val.length < 2 ^ 63 := hlen
    have two' : 1 < g.hosts.val.length := two
    have nv : (UScalar.cast .U64 (Slice.len g.hosts)).val = g.hosts.length := by
      rw [cast_u64, Slice.len_val]
    set n := UScalar.cast .U64 (Slice.len g.hosts) with hn
    have cv : ∃ c, scenario.compile.notify.ring_channels g.channels n = ok c ∧
        c.val = if g.channels.val = 0 then g.hosts.length else g.channels.val := by
      unfold scenario.compile.notify.ring_channels
      by_cases z : g.channels = 0#usize
      · refine ⟨n, by simp [z], ?_⟩
        have : g.channels.val = 0 := by rw [z]; rfl
        simp [this, nv]
      · refine ⟨UScalar.cast .U64 g.channels, by simp [z], ?_⟩
        have : g.channels.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
        simp [this, cast_u64]
    obtain ⟨c, hc, cval⟩ := cv
    have sv : ∃ st, scenario.compile.notify.ring_steps g.all_reduce n = ok st ∧
        st.val = if g.all_reduce then 2 * (g.hosts.length - 1) else g.hosts.length - 1 := by
      unfold scenario.compile.notify.ring_steps
      obtain ⟨m1, hm1, m1v⟩ := success (U64.sub_spec (x := n) (y := 1#u64) (by simp; omega))
      cases g.all_reduce with
      | false => exact ⟨m1, by simp [hm1], by simp [m1v, nv]⟩
      | true =>
        obtain ⟨st, hst, stv⟩ := success (U64.mul_spec (x := 2#u64) (y := m1) (by
          have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
          rw [this, m1v.1, nv]; simp; omega))
        exact ⟨st, by simp [hm1, hst], by simp [stv, m1v, nv]⟩
    obtain ⟨st, hst, stval⟩ := sv
    obtain ⟨q, hq, qv⟩ := UScalar.div_spec g.bytes (y := n) (by rw [nv]; omega)
    have cpos : c.val ≠ 0 := by rw [cval]; split <;> omega
    obtain ⟨msg, hmsg, msgv⟩ := UScalar.div_spec q (y := c) cpos
    obtain ⟨o, ho, ov⟩ := collective_delay_refines p hp st msg c g.mtu
    simp only [lift, hc, hst, hq, hmsg, ho, bind_ok]
    have specc : (if g.channels.val = 0 then g.hosts.length else g.channels.val) = c.val := cval.symm
    have specm : g.bytes.val / g.hosts.length / c.val = msg.val := by rw [msgv, qv, nv]
    simp only [ringOf, List.length_map, specc, specm]
    have specs : (if g.all_reduce then 2 * (g.hosts.length - 1) else g.hosts.length - 1) =
        st.val := stval.symm
    simp only [specs]
    cases e : (railOf p).portDelay msg.val c.val g.mtu.val with
    | none =>
      rw [e] at ov
      cases o with
      | none => exact ⟨.Err (.Delay index c msg), rfl, by simp [foldOf, foldRefusalOf]⟩
      | some x => simp at ov
    | some d =>
      rw [e] at ov
      by_cases big : word ≤ st.val * d
      · simp only [big, ↓reduceIte] at ov
        cases o with
        | none => exact ⟨.Err (.Delay index c msg), rfl, by simp [foldOf, foldRefusalOf, big]⟩
        | some x => simp at ov
      · simp only [big, ↓reduceIte] at ov
        cases o with
        | none => simp at ov
        | some x =>
          simp at ov
          cases hg : g.gated with
          | true => exact ⟨.Ok (some x), by simp [hg], by simp [foldOf, big, ov]⟩
          | false =>
            have spec := U64.checked_add_bv_spec g.offset x
            have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
            split at spec <;> rename_i r h
            · obtain ⟨le, v, -⟩ := spec
              have fit : ¬ word ≤ g.offset.val + st.val * d := by
                simp only [word]; rw [mx, ov] at le; omega
              exact ⟨.Ok (some r), by simp [hg, h], by simp [foldOf, big, fit, v, ov]⟩
            · have over : word ≤ g.offset.val + st.val * d := by
                simp only [word]; rw [mx, ov] at spec; omega
              exact ⟨.Err (.Completion index), by simp [hg, h],
                by simp [foldOf, foldRefusalOf, big, over]⟩
  · have ss' : (railOf p).singleServer (ringOf g) = false := by simpa using ss
    exact ⟨.Ok none, by simp [ss'], by simp [ss', foldOf]⟩

/-- The collectives as the fold reads them: `n` ring views `gs`. Every view's hosts are a slice
of `u64`, so fewer than `2^63` of them. -/
structure RingReads {R : Type} (RI : scenario.compile.notify.Rings R) (rings : R) (n : Usize)
    (gs : List scenario.compile.notify.Ring) : Prop where
  len : gs.length = n.val
  count : RI.count rings = ok n
  ring : ∀ (i : Usize) (h : i.val < n.val), RI.ring rings i = ok (gs[i.val]'(len ▸ h))
  small : ∀ g ∈ gs, g.hosts.length < 2 ^ 63

private theorem fbranch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

private theorem fbranch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

private theorem fresidual (e : scenario.compile.notify.FoldRefusal) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec (Option U64)) (core.convert.FromSame scenario.compile.notify.FoldRefusal)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def foldStep (R : Rail) (x : NvlinkSpec.Ring × Nat) : Except FoldRefusal (Option Nat) :=
  R.foldOne x.2 x.1

theorem fold_eq (R : Rail) (gs : List NvlinkSpec.Ring) :
    R.fold gs = ((gs.drop 0).zipIdx 0).mapM (foldStep R) := rfl

private theorem except_ok_bind' {ε α β : Type} (x : α) (f : α → Except ε β) :
    ((Except.ok x : Except ε α) >>= f) = f x := rfl

theorem fold_loop_refines {R : Type} (RI : scenario.compile.notify.Rings R)
    (p : topos.rail.RailProfile) (hp : Positive p) (rings : R) (n : Usize)
    (gs : List scenario.compile.notify.Ring) (hv : RingReads RI rings n gs)
    (i : Usize) (hi : i.val ≤ n.val) (v : alloc.vec.Vec (Option U64)) (hvl : v.val.length = i.val) :
    match (((gs.map ringOf).drop i.val).zipIdx i.val).mapM (foldStep (railOf p)) with
    | .error e => ∃ e', scenario.compile.notify.fold_loop RI ⟨p⟩ rings n v i = ok (.Err e') ∧
        foldRefusalOf e' = e
    | .ok ds => ∃ v', scenario.compile.notify.fold_loop RI ⟨p⟩ rings n v i = ok (.Ok v') ∧
        v'.val.map vals = v.val.map vals ++ ds := by
  rw [scenario.compile.notify.fold_loop.eq_def]
  by_cases lt : i.val < n.val
  · have lt' : i < n := by scalar_tac
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := n.hBounds; scalar_tac))
    simp at i1v
    have dec : n.val - i1.val < n.val - i.val := by omega
    have glt : i.val < gs.length := hv.len ▸ lt
    have mlt : i.val < (gs.map ringOf).length := by simpa using glt
    rw [List.drop_eq_getElem_cons mlt, List.zipIdx_cons, List.mapM_cons]
    have get : (gs.map ringOf)[i.val] = ringOf gs[i.val] := by simp
    rw [get]
    obtain ⟨r, hr, rv⟩ := fold_one_refines p hp i gs[i.val] (hv.small _ (List.getElem_mem glt))
    have hring := hv.ring i lt
    simp only [lt', ↓reduceIte, hring, hr, bind_ok]
    have st : foldStep (railOf p) (ringOf gs[i.val], i.val) = foldOf r := by
      rw [foldStep, rv]
    rw [st]
    cases r with
    | Err e =>
      simp only [foldOf]
      refine ⟨e, ?_, rfl⟩
      simp [fbranch_err, fresidual]
    | Ok o =>
      simp only [foldOf, except_ok_bind']
      obtain ⟨v1, hv1, v1v⟩ := success (alloc.vec.Vec.push_spec v o (by
        rw [hvl]; have := n.hBounds; scalar_tac))
      have ih := fold_loop_refines RI p hp rings n gs hv i1 (by omega) v1 (by simp [v1v, hvl, i1v])
      rw [← i1v]
      simp only [fbranch_ok, bind_ok, hv1, hi1]
      cases hres : (((gs.map ringOf).drop i1.val).zipIdx i1.val).mapM (foldStep (railOf p)) with
      | error e => rw [hres] at ih; exact ih
      | ok ds =>
        rw [hres] at ih
        obtain ⟨v', run, vv⟩ := ih
        refine ⟨v', run, ?_⟩
        rw [vv, v1v]; simp
  · have ge : ¬ i < n := by scalar_tac
    have eq : i.val = n.val := by omega
    have : (gs.map ringOf).drop i.val = [] := List.drop_eq_nil_of_le (by simp [hv.len]; omega)
    rw [this]
    refine ⟨v, by simp [ge], by simp⟩
termination_by n.val - i.val
decreasing_by exact dec

/-- The whole fold: each collective's folded delay or `none`, or the first refusal. -/
theorem fold_refines {R : Type} (RI : scenario.compile.notify.Rings R)
    (p : topos.rail.RailProfile) (hp : Positive p) (rings : R) (n : Usize)
    (gs : List scenario.compile.notify.Ring) (hv : RingReads RI rings n gs) :
    match (railOf p).fold (gs.map ringOf) with
    | .error e => ∃ e', scenario.compile.notify.fold RI ⟨p⟩ rings = ok (.Err e') ∧
        foldRefusalOf e' = e
    | .ok ds => ∃ v', scenario.compile.notify.fold RI ⟨p⟩ rings = ok (.Ok v') ∧
        v'.val.map vals = ds := by
  have loop := fold_loop_refines RI p hp rings n gs hv 0#usize (by simp)
    (alloc.vec.Vec.with_capacity (Option U64) n) (by simp [alloc.vec.Vec.with_capacity])
  simp only [show (0#usize : Usize).val = 0 from rfl] at loop
  rw [fold_eq]
  have red : scenario.compile.notify.fold RI ⟨p⟩ rings = scenario.compile.notify.fold_loop RI ⟨p⟩
      rings n (alloc.vec.Vec.with_capacity (Option U64) n) 0#usize := by
    simp [scenario.compile.notify.fold, hv.count]
  rw [red]
  split at loop
  · exact loop
  · obtain ⟨v', run, vv⟩ := loop
    refine ⟨v', run, ?_⟩
    rw [vv]; simp [alloc.vec.Vec.with_capacity]

end NvlinkProof
