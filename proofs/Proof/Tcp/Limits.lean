import Proof.Tcp.Admit
import Proof.Tcp.Window

/-! From the index to the actual checked generation and attempt limits.
`None` represents a bound that did not fit in a machine word, including
the inclusive interval of length 2^64. -/

namespace TcpProof.Admit

open Aeneas Aeneas.Std Result RustTime TcpStream TcpHost

set_option maxHeartbeats 800000

def Within (stop : U64) (first : Option U64) : Prop := ∀ t ∈ first, t.val ≤ stop.val

def includeTime (f : Option ℕ) (t stop : ℕ) : Option ℕ :=
  if t ≤ stop then some (min (f.getD t) t) else f

theorem include_instant (f : Option U64) (t stop : U64) (h : Within stop f) :
    ∃ b f', validate.tcp.include_instant f t stop = ok (b, f') ∧ (b ↔ t.val ≤ stop.val) ∧
      f'.map UScalar.val = includeTime (f.map UScalar.val) t.val stop.val ∧ Within stop f' := by
  unfold validate.tcp.include_instant includeTime
  by_cases le : t.val ≤ stop.val
  · have no := not_lt.mpr le
    cases f <;> simp only [gt_iff_lt, UScalar.lt_equiv, no, le, ↓reduceIte, lift, bind_ok] <;>
      refine ⟨_, _, rfl, ?_, ?_, ?_⟩ <;>
      simp [Within, core.cmp.impls.OrdU64.min_val, le, min_le_iff]
  · simp only [gt_iff_lt, UScalar.lt_equiv, not_le.mp le, le, ↓reduceIte]
    exact ⟨_, _, rfl, by simp, rfl, h⟩

theorem extra_triggers (a : validate.PreloadedTcpAcks) (s : image.GeneratorStatus)
    (h : a.serialized.val ≤ a.within_stop_time.val) :
    ∃ n, a.extra_triggers s = ok n ∧
      n.val = extra (scheduled s) a.within_stop_time.val a.serialized.val := by
  obtain ⟨d, sub, dv⟩ := Protocols.success
    (U64.sub_spec (x := a.within_stop_time) (y := a.serialized) h)
  cases s <;> simp only [validate.PreloadedTcpAcks.extra_triggers,
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq,
    image.GeneratorStatus.read_discriminant, bind_ok, scheduled, extra,
    Bool.false_eq_true, ↓reduceIte, sub, Nat.sub_zero] <;>
    first | exact ⟨_, rfl, rfl⟩ | exact ⟨_, rfl, dv.1⟩

def bounded (n : ℕ) : Option ℕ := if n ≤ word then some n else none

def budget (stop : U64) (f : Option U64) (s : image.GeneratorStatus)
    (a : validate.PreloadedTcpAcks) : ℕ :=
  triggers stop.val (f.map UScalar.val) (extra (scheduled s) a.within_stop_time.val a.serialized.val)

theorem lookup_triggers {T : Type}
    (get : core.ops.function.FnOnce T event.FlowId validate.PreloadedTcpAcks)
    (t : T) (stop : U64) (f : Option U64) (g : image.FlowGeneratorState)
    (a : validate.PreloadedTcpAcks) (read : get.call_once t g.flow = ok a)
    (h : Within stop f) (ha : a.serialized.val ≤ a.within_stop_time.val) :
    ∃ n, validate.tcp.triggers get stop f g t = ok n ∧
      n.map UScalar.val = bounded (budget stop f g.next_emission.status a) := by
  obtain ⟨x, sub, val⟩ := extra_triggers a g.next_emission.status ha
  obtain ⟨n, run, spec⟩ := trigger_bound_spec stop x f h
  simp only [validate.tcp.triggers, read, bind_ok, sub, run]
  exact ⟨_, rfl, by rw [val] at spec; exact spec⟩

def installations (s : image.TcpGenerator) (e : image.ScheduledEmission) (stop : U64)
    (n : ℕ) : ℕ :=
  installBound (done e.status) (scheduled e.status && decide (stop.val < e.departure_time_ns.val))
    s.highest_ack.val s.total_bytes.val n

theorem capacity (s : image.TcpGenerator) (e : image.ScheduledEmission) (stop : U64)
    (trig : Option U64) {n : ℕ} (h : trig.map UScalar.val = bounded n) :
    ∃ r, validate.tcp.capacity s e stop trig = ok r ∧
      (r = .Ok () ↔ s.timer_generation.val + installations s e stop n ≤ word) := by
  let enabled := installs (done e.status) (scheduled e.status &&
    decide (stop.val < e.departure_time_ns.val)) s.highest_ack.val s.total_bytes.val
  let num := if enabled then trig else some 0#u64
  have count : num.map UScalar.val = bounded (installations s e stop n) := by
    change (if enabled then trig else some 0#u64).map UScalar.val =
      bounded (if enabled then n else 0)
    split
    · exact h
    · rfl
  unfold validate.tcp.capacity
  rewrite [install_bound_spec]
  generalize hn : (if enabled then trig else some 0#u64) = z
  change (if enabled then trig else some 0#u64).map UScalar.val = _ at count
  rw [hn] at count
  cases z with
  | none =>
    have ov : word < installations s e stop n := by
      unfold bounded at count
      split at count
      · cases count
      · omega
    simp only [bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, rfl, by simp; omega⟩
  | some k =>
    have kv : k.val = installations s e stop n := by
      unfold bounded at count
      split at count
      · exact Option.some.inj count
      · cases count
    simp only [bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift]
    have add := add_opt s.timer_generation k
    rw [kv] at add
    cases total : U64.checked_add s.timer_generation k <;> rw [total] at add <;>
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨_, rfl, ?_⟩ <;> split at add <;> simp_all

theorem remaining (total next mss : U64) (hn : next.val ≤ total.val) (hm : 0 < mss.val) :
    ∃ n, validate.tcp.remaining total next mss = ok n ∧
      n.val = nominal (total.val - next.val) mss.val := by
  obtain ⟨left, sub, lv⟩ := Protocols.success (U64.sub_spec (x := total) (y := next) hn)
  have one : (1#u64).val = 1 := rfl
  simp only [validate.tcp.remaining, sub, bind_ok, ← lv.1]
  split
  · rename_i h
    rw [h, show (0#u64).val = 0 by rfl, Window.nominal_zero hm]
    exact ⟨_, rfl, rfl⟩
  · rename_i h
    have pos : 0 < left.val := by
      have ne : left.val ≠ 0 := fun he => h (UScalar.eq_of_val_eq he)
      omega
    obtain ⟨x, dec, xv⟩ := Protocols.success (U64.sub_spec (x := left) (y := 1#u64) (by omega))
    obtain ⟨y, divide, yv⟩ := Protocols.success (U64.div_spec x (y := mss) (by scalar_tac))
    obtain ⟨n, inc, nv⟩ := Protocols.success (U64.add_spec (x := 1#u64) (y := y) (by
      have small := Nat.div_le_self x.val mss.val
      have cap := left.hBounds
      rw [U64.max_eq]
      simp at cap
      omega))
    simp only [dec, bind_ok, divide, inc, Window.nominal_step hm pos]
    exact ⟨n, rfl, by rw [nv, yv, xv.1, one]⟩

theorem attempts (total next mss : U64) (hn : next.val ≤ total.val) (hm : 0 < mss.val)
    (trig : Option U64) {n : ℕ} (h : trig.map UScalar.val = bounded n) :
    ∃ k r, validate.tcp.remaining total next mss = ok k ∧
      validate.tcp.attempt_bound k trig = ok r ∧
      r.map UScalar.val = bounded (attemptBound (nominal (total.val - next.val) mss.val) n) := by
  obtain ⟨k, run, val⟩ := remaining total next mss hn hm
  obtain ⟨r, bound, out⟩ := attempt_bound_spec k trig
  refine ⟨_, _, run, bound, ?_⟩
  rewrite [out, val]
  unfold bounded at *
  cases trig <;> split at h <;> simp only [Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at h
  · have over : ¬ attemptBound (nominal (total.val - next.val) mss.val) n ≤ word := by
      unfold attemptBound
      omega
    rw [ite_eq_right over]
    rfl
  · simp only [Option.bind_some, h]

/-- Both finite-run decisions are fed the exact same flow-index entry. -/
theorem limits {T : Type} (get : core.ops.function.FnOnce T event.FlowId validate.PreloadedTcpAcks)
    (t : T) (stop : U64) (f : Option U64) (g : image.FlowGeneratorState)
    (a : validate.PreloadedTcpAcks) (read : get.call_once t g.flow = ok a)
    (first : Within stop f) (credit : a.serialized.val ≤ a.within_stop_time.val)
    (s : image.TcpGenerator) (mss : U64)
    (hn : s.next_sequence.val ≤ s.total_bytes.val) (hm : 0 < mss.val) :
    let n := budget stop f g.next_emission.status a
    ∃ trig cap k r, validate.tcp.triggers get stop f g t = ok trig ∧
      validate.tcp.capacity s g.next_emission stop trig = ok cap ∧
      (cap = .Ok () ↔ s.timer_generation.val + installations s g.next_emission stop n ≤ word) ∧
      validate.tcp.remaining s.total_bytes s.next_sequence mss = ok k ∧
      validate.tcp.attempt_bound k trig = ok r ∧
      r.map UScalar.val = bounded (attemptBound
        (nominal (s.total_bytes.val - s.next_sequence.val) mss.val) n) := by
  obtain ⟨trig, run, val⟩ := lookup_triggers get t stop f g a read first credit
  obtain ⟨cap, timer, eq⟩ := capacity s g.next_emission stop trig val
  obtain ⟨k, r, rem, bound, out⟩ := attempts _ _ _ hn hm trig val
  exact ⟨_, _, _, _, run, timer, eq, rem, bound, out⟩

end TcpProof.Admit
