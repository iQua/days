import Proof.Tcp.Receive
import Proof.Tcp.Ledger

/-! Validation's TCP checks (`executor/src/validate/tcp.rs`) accept exactly the specification's
domains: a receiver in canonical form within the flow (`TcpStream.ReceiverAdmitted`), a
normalized segment ledger that tiles the sent and unacknowledged bytes
(`TcpStream.QueueAdmitted`), and the finite-run trigger, timer and attempt bounds when they fit
64 bits. -/

namespace TcpProof.Admit

open Aeneas Aeneas.Std Result RustTime TcpStream Merge TcpProof.Ledger

/-! ### Finite-run bounds -/

theorem add_opt (x y : U64) :
    (U64.checked_add x y).map UScalar.val =
      if x.val + y.val ≤ word then some (x.val + y.val) else none := by
  have h := U64.checked_add_bv_spec x y
  have w : word = U64.max := by simp [word, U64.max_eq]
  cases hc : U64.checked_add x y with
  | none => rw [hc] at h; simp only at h; simp [w]; omega
  | some z => rw [hc] at h; obtain ⟨le, v, -⟩ := h; simp [w, le, v]

theorem mul_opt (x y : U64) :
    (U64.checked_mul x y).map UScalar.val =
      if x.val * y.val ≤ word then some (x.val * y.val) else none := by
  have h := U64.checked_mul_bv_spec x y
  have w : word = U64.max := by simp [word, U64.max_eq]
  cases hc : U64.checked_mul x y with
  | none => rw [hc] at h; simp only at h; simp [w]; omega
  | some z => rw [hc] at h; obtain ⟨le, v, -⟩ := h; simp [w, le, v]

/-- The trigger bound is `TcpStream.triggers`, refused when it exceeds 64 bits. The earliest
pending instant is at most the stop time (the flow index takes it among events within the
stop). -/
theorem trigger_bound_spec (stop extra : U64) (first : Option U64)
    (within : ∀ f ∈ first, f.val ≤ stop.val) :
    ∃ r, validate.tcp.trigger_bound stop first extra = ok r ∧
      r.map UScalar.val =
        let t := triggers stop.val (first.map UScalar.val) extra.val
        if t ≤ word then some t else none := by
  unfold validate.tcp.trigger_bound
  cases first with
  | none => exact ⟨some 0#u64, rfl, by simp [triggers]⟩
  | some f =>
    have fs := within f rfl
    obtain ⟨d, sub, dv⟩ := Protocols.success (U64.sub_spec (x := stop) (y := f) fs)
    simp only [sub, bind_ok, lift]
    have one := add_opt d 1#u64
    have v1 : (1#u64).val = 1 := rfl
    by_cases c : d.val + 1 ≤ word
    · rw [v1, if_pos c] at one
      cases h1 : U64.checked_add d 1#u64 with
      | none => rw [h1] at one; cases one
      | some i =>
        rw [h1] at one
        simp only [Option.map_some, Option.some.injEq] at one
        simp only [h1, core.option.Option.and_then,
          validate.tcp.trigger_bound.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
        refine ⟨_, rfl, ?_⟩
        rw [add_opt, one, dv.1]
        simp only [triggers, Option.map_some]
        split_ifs with h <;> simp [h]
    · rw [v1, if_neg c] at one
      cases h1 : U64.checked_add d 1#u64 with
      | some i => rw [h1] at one; cases one
      | none =>
        refine ⟨none, by simp [h1, core.option.Option.and_then], ?_⟩
        rw [Option.map_none, if_neg (by simp only [triggers, Option.map_some]; omega)]

/-- A finished or stopped sender. -/
def done : image.GeneratorStatus → Bool
  | .Finished | .Stopped => true
  | _ => false

/-- A sender whose next emission is a scheduled send. -/
def scheduled : image.GeneratorStatus → Bool
  | .Scheduled => true
  | _ => false

/-- The timer-installation bound is `TcpStream.installBound` over the trigger bound. -/
theorem install_bound_spec (status : image.GeneratorStatus) (dep stop una total : U64)
    (trig : Option U64) :
    validate.tcp.install_bound status dep stop una total trig =
      ok (if installs (done status) (scheduled status && decide (stop.val < dep.val)) una.val
            total.val
          then trig else some 0#u64) := by
  unfold validate.tcp.install_bound installs
  cases status <;>
    simp only [done, scheduled, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq,
      bind_ok, ↓reduceIte, ge_iff_le, gt_iff_lt, UScalar.le_equiv, UScalar.lt_equiv,
      Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and, Bool.and_true,
      Bool.false_eq_true] <;>
    by_cases a : total.val ≤ una.val <;> by_cases b : stop.val < dep.val <;>
    simp_all [image.GeneratorStatus.read_discriminant] <;> split_ifs <;> first | rfl | omega

/-- The attempt bound is `TcpStream.attemptBound` over the trigger bound, refused when it
exceeds 64 bits. -/
theorem attempt_bound_spec (remaining : U64) (trig : Option U64) :
    ∃ r, validate.tcp.attempt_bound remaining trig = ok r ∧
      r.map UScalar.val = trig.bind fun t =>
        if attemptBound remaining.val t.val ≤ word then some (attemptBound remaining.val t.val)
        else none := by
  unfold validate.tcp.attempt_bound
  cases trig with
  | none => exact ⟨none, by simp [core.option.Option.and_then], rfl⟩
  | some t =>
    simp only [core.option.Option.and_then,
      validate.tcp.attempt_bound.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
      validate.tcp.attempt_bound.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
      bind_ok]
    have m := mul_opt t 2#u64
    have v2 : (2#u64).val = 2 := rfl
    rw [v2] at m
    by_cases c : t.val * 2 ≤ word
    · rw [if_pos c] at m
      cases hm : U64.checked_mul t 2#u64 with
      | none => rw [hm] at m; cases m
      | some x =>
        rw [hm] at m
        simp only [Option.map_some, Option.some.injEq] at m
        simp only [hm, validate.tcp.attempt_bound.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
        refine ⟨_, rfl, ?_⟩
        rw [add_opt, m]
        simp only [Option.bind_some, attemptBound, show t.val * 2 = 2 * t.val by ring]
        split_ifs with h <;> simp [h]
    · rw [if_neg c] at m
      cases hm : U64.checked_mul t 2#u64 with
      | some x => rw [hm] at m; cases m
      | none =>
        refine ⟨none, by simp [hm], ?_⟩
        rw [Option.map_none, Option.bind_some, if_neg (by unfold attemptBound; omega)]

/-! ### The receiver's held ranges -/

private theorem drop_cons_s {L : List R} {i : ℕ} (h : i < L.length) :
    L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons h

theorem receive_ranges_loop_spec (ranges : Slice R) (total : U64) :
    ∀ (n : ℕ) (prev : U64) (i : Usize), ranges.val.length - i.val = n →
      i.val ≤ ranges.val.length →
      ∃ r, validate.tcp.receive_ranges_loop ranges total prev i = ok r ∧
        (r = core.result.Result.Ok () ↔
          Canonical prev.val ((ranges.val.drop i.val).map pr) ∧
            ∀ x ∈ (ranges.val.drop i.val).map pr, x.2 ≤ total.val) := by
  intro n
  induction n with
  | zero =>
    intro prev i hn hi
    have hi' : i.val = ranges.val.length := by omega
    rw [validate.tcp.receive_ranges_loop]
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, hi', lt_self_iff_false,
      ↓reduceIte]
    exact ⟨_, rfl, by simp [hi', Canonical]⟩
  | succ n ih =>
    intro prev i hn hi
    have lt : i.val < ranges.val.length := by omega
    rw [validate.tcp.receive_ranges_loop]
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte]
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec ranges i lt)
    simp only [get, bind_ok]
    have dropi : (ranges.val.drop i.val).map pr = pr x :: (ranges.val.drop (i.val + 1)).map pr := by
      rw [drop_cons_s lt, xv]; rfl
    rw [dropi]
    by_cases a : x.start.val ≤ prev.val
    · rw [if_pos (by simpa using a)]
      exact ⟨_, rfl, by simp [Canonical, pr]; omega⟩
    rw [if_neg (by simpa using a)]
    by_cases b : x.end.val ≤ x.start.val
    · rw [if_pos (by simpa using b)]
      exact ⟨_, rfl, by simp [Canonical, pr]; omega⟩
    rw [if_neg (by simpa using b)]
    by_cases c : total.val < x.end.val
    · rw [if_pos (by simpa using c)]
      exact ⟨_, rfl, by simp [Canonical, pr]; omega⟩
    rw [if_neg (by simpa using c)]
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok]
    obtain ⟨r, run, iff⟩ := ih x.end i1 (by omega) (by omega)
    refine ⟨r, run, ?_⟩
    rw [iff, iv']
    simp only [Canonical, pr, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨can, ends⟩; exact ⟨⟨by omega, by omega, can⟩, by omega, ends⟩
    · rintro ⟨⟨-, -, can⟩, -, ends⟩; exact ⟨can, ends⟩

/-- The receive-range check accepts exactly `TcpStream.ReceiverAdmitted`. -/
theorem receive_ranges_spec (frontier total : U64) (ranges : Slice R) :
    ∃ r, validate.tcp.receive_ranges frontier ranges total = ok r ∧
      (r = core.result.Result.Ok () ↔
        ReceiverAdmitted total.val frontier.val (ranges.val.map pr)) := by
  unfold validate.tcp.receive_ranges
  by_cases f : total.val < frontier.val
  · rw [if_pos (by simpa using f)]
    exact ⟨_, rfl, by simp [ReceiverAdmitted]; omega⟩
  rw [if_neg (by simpa using f)]
  obtain ⟨r, run, iff⟩ := receive_ranges_loop_spec ranges total _ frontier 0#usize rfl (by simp)
  refine ⟨r, run, ?_⟩
  rw [iff]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, ReceiverAdmitted]
  constructor
  · rintro ⟨can, ends⟩
    exact ⟨by omega, can, lastEnd_le (by omega) ends⟩
  · rintro ⟨-, can, last⟩
    exact ⟨can, fun x hx => le_trans ((canonical_last can).2 x hx) last⟩

/-! ### The segment ledger covers the sent and unacknowledged bytes -/

/-- The recorded segments the cover check reads: at or after `lo`, below `nxt`. -/
def window (nxt lo : ℕ) (q : List (ℕ × D)) : List (ℕ × D) :=
  q.filter (fun e => decide (lo ≤ e.1) && decide (e.1 < nxt))

/-- Consecutive segments from `a` ending at `b`, with any lengths. -/
def Chain : ℕ → List (ℕ × D) → ℕ → Prop
  | a, [], b => a = b
  | a, (s, d) :: q, b => s = a ∧ Chain (s + size d) q b

theorem chain_ge {a b : ℕ} {W : List (ℕ × D)} (h : Chain a W b) : a ≤ b := by
  induction W generalizing a with
  | nil => simp only [Chain] at h; omega
  | cons e W ih => obtain ⟨s, rest⟩ := h; have := ih rest; omega

theorem chain_tiles {a b : ℕ} {W : List (ℕ × D)} (sorted : W.Pairwise (fun x y => x.1 < y.1))
    (below : ∀ e ∈ W, e.1 < b) : Chain a W b ↔ Tiles size a W b := by
  induction W generalizing a with
  | nil => rfl
  | cons e W ih =>
    rw [List.pairwise_cons] at sorted
    have bw : ∀ x ∈ W, x.1 < b := fun x hx => below x (List.mem_cons_of_mem _ hx)
    simp only [Chain, Tiles]
    constructor
    · rintro ⟨s, rest⟩
      refine ⟨s, ?_, (ih sorted.2 bw).mp rest⟩
      by_contra z
      have z' : size e.2 = 0 := by omega
      rw [z', Nat.add_zero] at rest
      cases W with
      | nil => simp only [Chain] at rest; have := below e (List.mem_cons_self ..); omega
      | cons y W => obtain ⟨ys, -⟩ := rest; have := sorted.1 y (List.mem_cons_self ..); omega
    · rintro ⟨s, -, rest⟩; exact ⟨s, (ih sorted.2 bw).mpr rest⟩

theorem window_none {nxt lo : ℕ} {q : List (ℕ × D)}
    (h : q.find? (fun e => decide (lo ≤ e.1)) = none) : window nxt lo q = [] := by
  rw [List.find?_eq_none] at h
  rw [window, List.filter_eq_nil_iff]; intro e he; have := h e he; simp at this ⊢; omega

theorem window_step {nxt lo s : ℕ} {d : D} {q : List (ℕ × D)}
    (sorted : q.Pairwise (fun x y => x.1 < y.1))
    (h : q.find? (fun e => decide (lo ≤ e.1)) = some (s, d)) :
    window nxt lo q = if s < nxt then (s, d) :: window nxt (s + 1) q else [] := by
  induction q with
  | nil => simp at h
  | cons x q ih =>
    rw [List.pairwise_cons] at sorted
    have later : ∀ y ∈ q, x.1 < y.1 := sorted.1
    by_cases hx : lo ≤ x.1
    · simp only [List.find?_cons, hx, decide_true, Option.some.injEq] at h
      have hs : s = x.1 := by rw [h]
      have hd : d = x.2 := by rw [h]
      subst hs hd
      have same : window nxt lo q = window nxt (x.1 + 1) q := by
        unfold window; apply List.filter_congr; intro y hy; have := later y hy
        simp [show lo ≤ y.1 by omega, show x.1 + 1 ≤ y.1 by omega]
      have skip : (x.1 + 1 ≤ x.1) = False := by simp
      by_cases xn : x.1 < nxt
      · have skipx : window nxt (x.1 + 1) (x :: q) = window nxt (x.1 + 1) q := by simp [window]
        rw [if_pos xn, skipx, ← same]; simp [window, hx, xn]
      · rw [if_neg xn]
        unfold window
        rw [List.filter_eq_nil_iff]; intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [xn]
        · have := later y hy; simp; omega
    · simp only [List.find?_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      have drop : window nxt lo (x :: q) = window nxt lo q := by simp [window, hx]
      rw [drop, ih sorted.2 h]
      split_ifs with sn
      · have : (x.1 + 1 ≤ x.1) = False := by simp
        congr 1
        unfold window
        rw [List.filter_cons]
        have xs : ¬(s + 1 ≤ x.1) := by
          have := List.mem_of_find?_eq_some h
          have := later _ this; simp at hx; omega
        simp [xs]
      · rfl

theorem window_pairwise (nxt lo : ℕ) {q : List (ℕ × D)}
    (sorted : q.Pairwise (fun x y => x.1 < y.1)) :
    (window nxt lo q).Pairwise (fun x y => x.1 < y.1) := List.Pairwise.filter _ sorted

private theorem empty_ok {W : List (ℕ × D)} (hW : W = []) (expected nxt : U64)
    (le : expected.val ≤ nxt.val) :
    (∀ v, (core.result.Result.Ok expected : core.result.Result U64 validate.tcp.LedgerGap) =
        core.result.Result.Ok v → Chain expected.val W v.val ∧ v.val ≤ nxt.val) ∧
      (∀ b, Chain expected.val W b → b ≤ nxt.val →
        ∃ v, (core.result.Result.Ok expected : core.result.Result U64 validate.tcp.LedgerGap) =
          core.result.Result.Ok v ∧ v.val = b) := by
  subst hW
  refine ⟨fun v h => ?_, fun b h _ => ⟨expected, rfl, ?_⟩⟩
  · cases h; exact ⟨rfl, le⟩
  · simp only [Chain] at h; exact h

theorem tile_loop_spec {S : Type} {ops : tcp_ledger.Segments S} {view : S → List (ℕ × D)}
    (c : MapContract ops view) (m : S) (nxt : U64) :
    ∀ (n : ℕ) (lo expected : U64), (window nxt.val lo.val (view m)).length = n →
      expected.val ≤ nxt.val →
      ∃ r, validate.tcp.tile_loop ops lo m expected nxt = ok r ∧
        (∀ v, r = core.result.Result.Ok v →
          Chain expected.val (window nxt.val lo.val (view m)) v.val ∧ v.val ≤ nxt.val) ∧
        (∀ b, Chain expected.val (window nxt.val lo.val (view m)) b → b ≤ nxt.val →
          ∃ v, r = core.result.Result.Ok v ∧ v.val = b) := by
  have sorted := c.sorted m
  intro n
  induction n with
  | zero =>
    intro lo expected hn le
    have empty : window nxt.val lo.val (view m) = [] := List.length_eq_zero_iff.mp hn
    obtain ⟨o, ff, ov⟩ := c.first_from m lo
    rw [validate.tcp.tile_loop]
    simp only [ff, bind_ok]
    cases o with
    | none => exact ⟨_, rfl, empty_ok empty expected nxt le⟩
    | some p =>
      obtain ⟨k, pkt⟩ := p
      simp only [uncurry]
      by_cases kn : nxt.val ≤ k.val
      · rw [if_pos (by simpa using kn)]; exact ⟨_, rfl, empty_ok empty expected nxt le⟩
      · exfalso
        simp only [Option.map_some] at ov
        have := window_step (nxt := nxt.val) sorted ov.symm
        rw [if_pos (by omega), empty] at this; cases this
  | succ n ih =>
    intro lo expected hn le
    obtain ⟨o, ff, ov⟩ := c.first_from m lo
    rw [validate.tcp.tile_loop]
    simp only [ff, bind_ok]
    cases o with
    | none =>
      simp only [Option.map_none] at ov
      exact ⟨_, rfl, empty_ok (window_none ov.symm) expected nxt le⟩
    | some p =>
      obtain ⟨k, pkt⟩ := p
      simp only [uncurry]
      simp only [Option.map_some] at ov
      have step := window_step (nxt := nxt.val) sorted ov.symm
      by_cases kn : nxt.val ≤ k.val
      · rw [if_pos (by simpa using kn)]
        rw [if_neg (by omega)] at step
        exact ⟨_, rfl, empty_ok step expected nxt le⟩
      rw [if_neg (by simpa using kn)]
      rw [if_pos (by omega)] at step
      rw [step]
      by_cases ke : k = expected
      · subst ke
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
        have add := add_opt k pkt.size_bytes
        cases hc : U64.checked_add k pkt.size_bytes with
        | none =>
          simp only [core.option.Option.ok_or, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          refine ⟨_, rfl, ?_, ?_⟩
          · intro v h; cases h
          intro b ch bn
          rw [hc] at add; simp only [Option.map_none] at add
          by_cases w : k.val + pkt.size_bytes.val ≤ word
          · rw [if_pos w] at add; cases add
          exfalso
          obtain ⟨-, rest⟩ := ch
          have h1 := chain_ge rest
          have h2 : nxt.val ≤ word := by have := nxt.hBounds; simp [word] at this ⊢; omega
          unfold size at h1; omega
        | some val =>
          rw [hc] at add; simp only [Option.map_some] at add
          split_ifs at add with w
          · simp only [Option.some.injEq] at add
            simp only [core.option.Option.ok_or, bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch, gt_iff_lt, UScalar.lt_equiv]
            by_cases vn : nxt.val < val.val
            · rw [if_pos vn]
              refine ⟨_, rfl, ?_, ?_⟩
              · intro v h; cases h
              intro b ch bn
              obtain ⟨-, rest⟩ := ch
              have := chain_ge rest; unfold size at this; have := add; omega
            rw [if_neg vn]
            have kn' : k.val < nxt.val := by omega
            obtain ⟨k1, inc, kv⟩ := Protocols.success (U64.add_spec (x := k) (y := 1#u64) (by
              scalar_tac))
            have kv' : k1.val = k.val + 1 := by simpa using kv
            simp only [inc, bind_ok]
            have len : (window nxt.val k1.val (view m)).length = n := by
              rw [step] at hn; simp at hn; rw [kv']; omega
            obtain ⟨r, run, okv, chain⟩ := ih k1 val len (by omega)
            rw [kv'] at okv chain
            refine ⟨r, run, fun v h => ?_, fun b ch bn => ?_⟩
            · obtain ⟨cv, vn⟩ := okv v h
              exact ⟨⟨rfl, by unfold size; rw [← add]; exact cv⟩, vn⟩
            · obtain ⟨-, rest⟩ := ch
              unfold size at rest; rw [← add] at rest
              exact chain b rest bn
      · have ke' : (k != expected) = true := by simpa using ke
        simp only [ke', ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · intro v h; cases h
        intro b ch bn
        exact absurd ch.1 (by intro h; exact ke (UScalar.eq_of_val_eq h))

/-- A flow's ledger view, empty when the flow has none. -/
def viewOf {S : Type} (view : S → List (ℕ × D)) : Option S → List (ℕ × D)
  | none => []
  | some m => view m

/-- The ledger-cover check accepts exactly a ledger whose segments from the cumulative ACK and
below the next sequence tile those bytes. -/
theorem ledger_cover_spec {S : Type} {ops : tcp_ledger.Segments S} {view : S → List (ℕ × D)}
    (c : MapContract ops view) (segs : Option S) (una nxt : U64) (le : una.val ≤ nxt.val) :
    ∃ r, validate.tcp.ledger_cover ops segs una nxt = ok r ∧
      (r = core.result.Result.Ok () ↔
        Tiles size una.val (window nxt.val una.val (viewOf view segs)) nxt.val) := by
  unfold validate.tcp.ledger_cover
  cases segs with
  | none =>
    simp only [viewOf, window, List.filter_nil, Tiles]
    by_cases e : una = nxt
    · subst e
      refine ⟨core.result.Result.Ok (), by simp, by simp⟩
    · have e' : (una != nxt) = true := by simpa using e
      simp only [e', ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      exact fun h => e (UScalar.eq_of_val_eq h)
  | some m =>
    simp only [viewOf, validate.tcp.tile]
    obtain ⟨r, run, okv, chain⟩ := tile_loop_spec c m nxt _ una una rfl le
    simp only [run, bind_ok]
    have sorted := window_pairwise nxt.val una.val (c.sorted m)
    have below : ∀ e ∈ window nxt.val una.val (view m), e.1 < nxt.val :=
      fun e he => by have := (List.mem_filter.mp he).2; simp at this; exact this.2
    rw [← chain_tiles sorted below]
    cases r with
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bne_iff_ne, ne_eq]
      obtain ⟨cv, vn⟩ := okv v rfl
      by_cases e : v = nxt
      · subst e; simp only [not_true_eq_false, ↓reduceIte]
        exact ⟨_, rfl, iff_of_true rfl cv⟩
      · simp only [e, not_false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        simp only [reduceCtorEq, false_iff]
        intro ch
        obtain ⟨w, hw, wv⟩ := chain _ ch (le_refl _)
        cases hw
        exact e (UScalar.eq_of_val_eq wv)
    | Err g =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      intro ch
      obtain ⟨w, hw, -⟩ := chain _ ch (le_refl _)
      cases hw

/-- On a normalized ledger (no segment below the cumulative ACK) the check accepts exactly
`TcpStream.QueueAdmitted`. -/
theorem ledger_cover_admitted {S : Type} {ops : tcp_ledger.Segments S}
    {view : S → List (ℕ × D)} (c : MapContract ops view) (segs : Option S) (una nxt : U64)
    (le : una.val ≤ nxt.val) (normalized : ∀ e ∈ viewOf view segs, una.val ≤ e.1) :
    ∃ r, validate.tcp.ledger_cover ops segs una nxt = ok r ∧
      (r = core.result.Result.Ok () ↔ QueueAdmitted size una.val nxt.val (viewOf view segs)) := by
  obtain ⟨r, run, iff⟩ := ledger_cover_spec c segs una nxt le
  refine ⟨r, run, ?_⟩
  have same : window nxt.val una.val (viewOf view segs) =
      (viewOf view segs).filter (fun e => decide (e.1 < nxt.val)) := by
    unfold window; apply List.filter_congr; intro e he; simp [normalized e he]
  rw [iff, same, QueueAdmitted]
  exact ⟨fun t => ⟨fun p hp => normalized p hp, t⟩, fun ⟨_, t⟩ => t⟩

end TcpProof.Admit
