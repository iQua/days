import Proof.Time.Channel
import LeanGuard.Days.Transport

namespace TimeProof

open Aeneas Aeneas.Std Result DaysExecutor LeanGuard.Days
open private LeanGuard.Days.Transport.feedback from LeanGuard.Days.Transport

abbrev Hop := RustTime.image.LinkDescriptor

def duration (ls : List Hop) (bytes : U64) :=
  (ls.map (fun l => linkDelayNs (link l) bytes.val)).sum

def enabled (ls : List Hop) : Prop := ∀ l ∈ ls, 0 < l.rate_bps.val

/-- A path is a chain of calls to the extracted arrival method. Where
    permitted, waiting is a nonnegative local delay before serialization. -/
inductive Path (wait : Bool) (bytes : U64) : List Hop → U64 → U64 → Prop
  | nil (t : U64) : Path wait bytes [] t t
  | cons {l : Hop} {ls : List Hop} {t start arrival finish : U64}
      (ready : if wait then t.val ≤ start.val else t = start)
      (step : l.arrival_time_ns start bytes = ok (.Ok arrival))
      (next : Path wait bytes ls arrival finish) : Path wait bytes (l :: ls) t finish

private theorem word {n : Nat} (h : n ≤ U64.max) : ∃ t : U64, t.val = n := by
  rw [U64.max_eq] at h
  have lt : n < 2^UScalarTy.U64.numBits := by rw [UScalarTy.U64_numBits_eq]; omega
  exact ⟨UScalar.ofNatCore n lt, UScalar.ofNatCore_val_eq lt⟩

theorem arrival_iff (l : Hop) (t bytes arrival : U64) :
    l.arrival_time_ns t bytes = ok (.Ok arrival) ↔
      0 < l.rate_bps.val ∧ arrival.val = t.val + linkDelayNs (link l) bytes.val := by
  have h := arrival_time_ns_refines l t bytes
  have bound : arrival.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max _
  have le : serializationTimeNs bytes.val (link l).rateBps ≤
      t.val + linkDelayNs (link l) bytes.val := by unfold linkDelayNs; omega
  change _ ↔ 0 < (link l).rateBps ∧ arrival.val = t.val + linkDelayNs (link l) bytes.val
  unfold Refines linkArrivalTimeNs at h
  by_cases hr : (link l).rateBps = 0
  · rw [ite_eq_left hr] at h
    rw [h]
    exact iff_of_false (by simp) (by omega)
  rw [ite_eq_right hr] at h
  by_cases hs : U64.max < serializationTimeNs bytes.val (link l).rateBps
  · rw [ite_eq_left hs] at h
    rw [h]
    exact iff_of_false (by simp) (by omega)
  rw [ite_eq_right hs] at h
  by_cases ht : U64.max < t.val + linkDelayNs (link l) bytes.val
  · rw [ite_eq_left ht] at h
    rw [h]
    exact iff_of_false (by simp) (by omega)
  rw [ite_eq_right ht] at h
  obtain ⟨a, step, val⟩ := h
  rw [step]
  simp only [ok.injEq, core.result.Result.Ok.injEq, UScalar.eq_equiv]
  omega

theorem lower_bound {wait : Bool} {bytes t finish : U64} {ls : List Hop}
    (path : Path wait bytes ls t finish) :
    enabled ls ∧ t.val + duration ls bytes ≤ finish.val ∧
      (wait = false → t.val + duration ls bytes = finish.val) := by
  induction path with
  | nil => simp [enabled, duration]
  | @cons l ls t start a finish ready step next ih =>
    obtain ⟨rate, due⟩ := (arrival_iff ..).mp step
    rw [show duration (l :: ls) bytes =
         linkDelayNs (link l) bytes.val + duration ls bytes by simp [duration]]
    have ⟨hs, bound, exactTime⟩ := ih
    refine ⟨List.forall_mem_cons.mpr ⟨rate, hs⟩, ?_⟩
    cases wait
    · change t = start at ready
      subst start
      have := exactTime rfl
      omega
    · change t.val ≤ start.val at ready
      exact ⟨by omega, by simp⟩

theorem direct_iff (ls : List Hop) (bytes t finish : U64) :
    Path false bytes ls t finish ↔
    enabled ls ∧ t.val + duration ls bytes = finish.val := by
  constructor
  · intro path
    obtain ⟨ok, _, exactTime⟩ := lower_bound path
    exact ⟨ok, exactTime rfl⟩
  · induction ls generalizing t with
    | nil =>
      rintro ⟨_, h⟩
      have eq : t = finish := by rw [UScalar.eq_equiv]; simpa [duration] using h
      exact eq ▸ Path.nil _
    | cons l ls ih =>
      rintro ⟨rates, h⟩
      obtain ⟨rate, rest⟩ := List.forall_mem_cons.mp rates
      rw [show duration (l :: ls) bytes =
        linkDelayNs (link l) bytes.val + duration ls bytes by simp [duration]] at h
      have bound : finish.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max _
      obtain ⟨a, ha⟩ := word (n := t.val + linkDelayNs (link l) bytes.val) (by omega)
      exact .cons (start := t) rfl ((arrival_iff ..).mpr ⟨rate, ha⟩) (ih a ⟨rest, by omega⟩)

theorem path_iff (ls : List Hop) (bytes t finish : U64) :
    Path true bytes ls t finish ↔ enabled ls ∧
      t.val + duration ls bytes ≤ finish.val ∧ (ls = [] → t = finish) := by
  constructor
  · intro path
    obtain ⟨rates, bound, _⟩ := lower_bound path
    exact ⟨rates, bound, by intro h; subst ls; cases path; rfl⟩
  · rintro ⟨rates, bound, nil⟩
    cases ls with
    | nil =>
      rw [nil rfl]
      exact .nil finish
    | cons l ls =>
      have fit : finish.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max _
      obtain ⟨start, hs⟩ := word (n := finish.val - duration (l :: ls) bytes) (by omega)
      have direct := (direct_iff (l :: ls) bytes start finish).mpr ⟨rates, by omega⟩
      have weaken {p : List Hop} {x y : U64} (path : Path false bytes p x y) :
          Path true bytes p x y := by
        induction path with
        | nil => exact .nil _
        | cons ready step _ ih =>
          simp only [Bool.false_eq_true, ite_false] at ready
          exact .cons (by simp [ready]) step ih
      cases direct with
      | @cons _ _ _ s a _ ready step next =>
        change start = s at ready
        subst s
        exact .cons (start := start) (by change t.val ≤ start.val; omega) step (weaken next)

def route (s : Transport.Source) (back : Bool) :=
  if back then s.reverseRoute else s.route

theorem transport_duration (s : Transport.Source) (back : Bool) (bytes : U64)
    (ls : List Hop) (same : route s back = ls.map link) :
    s.delay back bytes.val = duration ls bytes := by
  have fold (links : List Hop) (t : Nat) :
      (links.map link).foldl (fun acc l => acc + linkDelayNs l bytes.val) t =
        t + duration links bytes := by
    induction links generalizing t with
    | nil => simp [duration]
    | cons l rest ih =>
      rw [List.map_cons, List.foldl_cons, ih]
      simp [duration, Nat.add_assoc]
  change (route s back).foldl _ 0 = _
  rw [same, fold, Nat.zero_add]

theorem transport_iff (s : Transport.Source) (back : Bool) (bytes sent arrival : U64)
    (ls : List Hop) (same : route s back = ls.map link) :
    Path true bytes ls sent arrival ↔ enabled ls ∧
      sent.val + s.delay back bytes.val ≤ arrival.val ∧ (ls = [] → sent = arrival) := by
  rw [path_iff, transport_duration s back bytes ls same]

/-- The timing conjunct from Transport.dispatches on a nonempty
    direction of a flow. Arbitrary nonnegative waiting is allowed. -/
theorem endpoint_iff (s : Transport.Source) (p : LeanGuard.Shared.Witness.Packet)
    (bytes sent arrival : U64) (ls : List Hop)
    (same : route s (LeanGuard.Days.Transport.feedback p) = ls.map link)
    (size : p.bytes = bytes.val) (live : enabled ls) (nonempty : ls ≠ []) :
    sent.val + s.delay (LeanGuard.Days.Transport.feedback p) p.bytes ≤ arrival.val ↔
      Path true bytes ls sent arrival := by
  rw [size, transport_iff _ _ _ _ _ _ same]
  simp [live, nonempty]

theorem round_trip_iff (s : Transport.Source) (data ack sent finish : U64)
    (forward reverse : List Hop) (go : s.route = forward.map link)
    (back : s.reverseRoute = reverse.map link) :
    (∃ server, Path false data forward sent server ∧ Path false ack reverse server finish) ↔
      enabled forward ∧ enabled reverse ∧
        sent.val + (s.delay false data.val + s.delay true ack.val) = finish.val := by
  rw [transport_duration s false data forward go, transport_duration s true ack reverse back]
  simp only [direct_iff]
  constructor
  · rintro ⟨a, ⟨rates, toServer⟩, rates', toClient⟩
    exact ⟨rates, rates', by omega⟩
  · rintro ⟨rates, rates', due⟩
    have bound : finish.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max _
    obtain ⟨a, ha⟩ := word (n := sent.val + duration forward data) (by omega)
    exact ⟨a, ⟨rates, ha.symm⟩, rates', by omega⟩

end TimeProof
