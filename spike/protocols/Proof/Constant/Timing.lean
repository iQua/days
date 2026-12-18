import Proof.Constant.Words

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar

/-- Hand composition of the duration guard at scalar.rs:2166–2168 with
    Aeneas's lazy bool::then and the entire extracted addition callback. -/
def duration (now interval endTime : U64) : Result (Option U64) :=
  core.bool.Bool.then delayFn (decide (interval < core.num.U64.saturating_sub endTime now))
    (now, interval)

theorem duration_refines (now interval endTime : U64) :
    duration now interval endTime =
      ok (if now.val + interval.val < endTime.val then some (word (now.val + interval.val))
          else none) := by
  have sat : (core.num.U64.saturating_sub endTime now).val = endTime.val - now.val := by
    have := U64.le_max endTime
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  have guard : interval.val < endTime.val - now.val ↔ now.val + interval.val < endTime.val :=
    by omega
  simp only [duration, core.bool.Bool.then, decide_eq_true_eq, UScalar.lt_equiv, sat, guard]
  split
  · have fit : now.val + interval.val ≤ U64.max := by
      rw [U64.max_eq]
      have := U64.le_max endTime
      omega
    have hd := delay_refines now interval fit
    change TransitionState.host_packet_arrival.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
      (now, interval) () = _ at hd
    rw [hd, bind_tc_ok]
  · rfl

/-- The outer option detects GeneratorTimeOverflow. A successful inner
    none means termination, where departure_time_ns stays unchanged. -/
def timing (c : ConstantGenerator) (now total : U64) : Result (Option (Option U64)) := do
  match c.termination with
  | .Bytes limit =>
    if total < limit then
      match U64.checked_add now c.interval_ns with
      | none => ok none
      | some t => ok (some (some t))
    else ok (some none)
  | .DurationNs length =>
    match U64.checked_add c.first_departure_ns length with
    | none => ok none
    | some finish =>
      let t ← duration now c.interval_ns finish
      ok (some t)

def more (c : ConstantGenerator) (now total : Nat) : Bool :=
  match c.termination with
  | .Bytes limit => decide (total < limit.val)
  | .DurationNs length =>
    decide (now + c.interval_ns.val < c.first_departure_ns.val + length.val)

def timeFits (c : ConstantGenerator) (now total : Nat) : Bool :=
  match c.termination with
  | .Bytes limit => decide (total < limit.val → now + c.interval_ns.val ≤ U64.max)
  | .DurationNs length => decide (c.first_departure_ns.val + length.val ≤ U64.max)

theorem timing_refines (c : ConstantGenerator) (now total : U64) :
    timing c now total =
      ok (if timeFits c now.val total.val then
        some (if more c now.val total.val then some (word (now.val + c.interval_ns.val)) else none)
        else none) := by
  cases term : c.termination with
  | Bytes limit =>
    by_cases h : total.val < limit.val
    · simp only [timing, term, UScalar.lt_equiv, h, ite_true, added, timeFits, more,
        decide_eq_true_eq, true_implies]
      split_ifs <;> rfl
    · simp [timing, term, UScalar.lt_equiv, h, timeFits, more]
  | DurationNs length =>
    simp only [timing, term, timeFits, more, added, decide_eq_true_eq]
    by_cases h : c.first_departure_ns.val + length.val ≤ U64.max
    · simp only [h, ite_true, duration_refines, word_eq h, bind_ok]
    · simp only [h, ite_false]

theorem next_fits (c : ConstantGenerator) (now total : Nat)
    (valid : timeFits c now total) (live : more c now total) :
    now + c.interval_ns.val ≤ U64.max := by
  cases term : c.termination <;>
    simp only [timeFits, more, term, decide_eq_true_eq] at valid live <;> omega

/-- The two cases of Option::filter written explicitly. The predicate
    itself is the translated closure at scalar.rs:2179. -/
def filtered (stop : U64) (candidate : Option U64) : Result (Option U64) := do
  match candidate with
  | none => ok none
  | some t =>
    let keep ← stopFn.call_once stop t
    ok (if keep then some t else none)

theorem filter_refines (stop : U64) (candidate : Option U64) :
    filtered stop candidate = ok (candidate.filter (fun t => decide (t.val ≤ stop.val))) := by
  cases candidate with
  | none => rfl
  | some t =>
    have hk := stop_refines t stop
    change TransitionState.host_packet_arrival.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once
      stop t = _ at hk
    simp only [filtered, hk, bind_ok, Option.filter]

end ConstantProof
