import Std

namespace DaysExecutor

/-- Stable LP identifier mirroring `NodeId` in `executor/src/event.rs`. -/
abbrev NodeId := Nat

/-- Stable directed-link identifier mirroring `LinkId` in `executor/src/event.rs`. -/
abbrev LinkId := Nat

/-- Stable event-payload identifier mirroring `PayloadId` in `executor/src/event.rs`. -/
abbrev PayloadId := Nat

/--
Canonical event key in the exact Rust field order, mirroring `EventKey` in
`executor/src/event.rs`.
-/
structure EventKey where
  timeNs : Nat
  phase : Nat
  originNode : Nat
  originSeq : Nat
  deriving DecidableEq, Repr, Ord

/--
Proposition-valued lexicographic non-strict order corresponding to the derived comparator of
`EventKey` in `executor/src/event.rs`.
-/
def EventKey.lexLE (a b : EventKey) : Prop :=
  a.timeNs < b.timeNs ∨
    (a.timeNs = b.timeNs ∧
      (a.phase < b.phase ∨
        (a.phase = b.phase ∧
          (a.originNode < b.originNode ∨
            (a.originNode = b.originNode ∧ a.originSeq ≤ b.originSeq)))))

/-- Relational `≤` for the canonical key, mirroring `EventKey`'s Rust total order. -/
instance eventKeyLE : LE EventKey := ⟨EventKey.lexLE⟩

/-- Decidable canonical non-strict ordering, matching fixed-width Rust key comparison. -/
instance (a b : EventKey) : Decidable (a ≤ b) := by
  change Decidable (EventKey.lexLE a b)
  unfold EventKey.lexLE
  infer_instance

/--
Totality of the canonical key order required to select Rust's least `EventKey`
(`take_min` in `executor/src/fel.rs`).
-/
theorem EventKey.le_total (a b : EventKey) : a ≤ b ∨ b ≤ a := by
  change EventKey.lexLE a b ∨ EventKey.lexLE b a
  unfold EventKey.lexLE
  omega

/--
Reflexivity of the canonical key order used by the least-key queue `ScalarFutureEvents` in
`executor/src/fel.rs`.
-/
theorem EventKey.le_refl (a : EventKey) : a ≤ a := by
  change EventKey.lexLE a a
  unfold EventKey.lexLE
  omega

/--
Transitivity of the canonical key order used by the ordered future-event lists in
`executor/src/fel.rs`.
-/
theorem EventKey.le_trans {a b c : EventKey} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change EventKey.lexLE a b at hab
  change EventKey.lexLE b c at hbc
  change EventKey.lexLE a c
  unfold EventKey.lexLE at hab hbc ⊢
  omega

/--
Antisymmetry of the canonical key order required for unique least-key execution. Rust refuses a
second event with the same key when it pops the first (`pop_heads` in `executor/src/fel.rs`).
-/
theorem EventKey.le_antisymm {a b : EventKey} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases a with
  | mk aT aP aO aS =>
    cases b with
    | mk bT bP bO bS =>
      change
        aT < bT ∨
          (aT = bT ∧
            (aP < bP ∨
              (aP = bP ∧ (aO < bO ∨ (aO = bO ∧ aS ≤ bS))))) at hab
      change
        bT < aT ∨
          (bT = aT ∧
            (bP < aP ∨
              (bP = aP ∧ (bO < aO ∨ (bO = aO ∧ bS ≤ aS))))) at hba
      have hT : aT = bT := by omega
      subst bT
      have hP : aP = bP := by omega
      subst bP
      have hO : aO = bO := by omega
      subst bO
      have hS : aS = bS := by omega
      subst bS
      rfl

/--
Lawful total-order witness for the relation used by the future-event lists of Scalar
(`ScalarFutureEvents` in `executor/src/fel.rs`) and of the safe-horizon rounds (`RoundExecutor`
in `executor/src/safe_horizon.rs`).
-/
instance : Std.IsLinearOrder EventKey where
  le_refl := EventKey.le_refl
  le_trans _ _ _ := EventKey.le_trans
  le_antisymm _ _ := EventKey.le_antisymm
  le_total := EventKey.le_total

/--
Proposition-valued strict lexicographic order corresponding to the derived `Ord` of `EventKey`
in `executor/src/event.rs`.
-/
def EventKey.lexLT (a b : EventKey) : Prop :=
  a.timeNs < b.timeNs ∨
    (a.timeNs = b.timeNs ∧
      (a.phase < b.phase ∨
        (a.phase = b.phase ∧
          (a.originNode < b.originNode ∨
            (a.originNode = b.originNode ∧ a.originSeq < b.originSeq)))))

/-- Relational `<` for the canonical key, mirroring `EventKey`'s Rust total order. -/
instance eventKeyLT : LT EventKey := ⟨EventKey.lexLT⟩

/-- Decidable canonical strict ordering, matching fixed-width Rust key comparison. -/
instance (a b : EventKey) : Decidable (a < b) := by
  change Decidable (EventKey.lexLT a b)
  unfold EventKey.lexLT
  infer_instance

theorem EventKey.lt_implies_le {left right : EventKey} (hlt : left < right) :
    left ≤ right := by
  change EventKey.lexLT left right at hlt
  change EventKey.lexLE left right
  unfold EventKey.lexLT at hlt
  unfold EventKey.lexLE
  omega

/--
Trichotomy of the strict canonical key order used by Rust's future-event lists
(`executor/src/fel.rs`).
-/
theorem EventKey.lt_trichotomy (a b : EventKey) : a < b ∨ a = b ∨ b < a := by
  change EventKey.lexLT a b ∨ a = b ∨ EventKey.lexLT b a
  unfold EventKey.lexLT
  cases a with
  | mk aT aP aO aS =>
    cases b with
    | mk bT bP bO bS =>
      simp only [mk.injEq]
      omega

/--
Irreflexivity of the strict canonical key order used by Rust's future-event lists
(`executor/src/fel.rs`).
-/
theorem EventKey.lt_irrefl (key : EventKey) : ¬ key < key := by
  change ¬ EventKey.lexLT key key
  unfold EventKey.lexLT
  omega

/--
Transitivity of the strict canonical key order used by the future-event list of Scalar
(`drive` in `executor/src/scalar.rs`) and by those of the LPs (`drain_lp_inner` in
`executor/src/safe_horizon.rs`).
-/
theorem EventKey.lt_trans {a b c : EventKey} (hab : a < b) (hbc : b < c) : a < c := by
  change EventKey.lexLT a b at hab
  change EventKey.lexLT b c at hbc
  change EventKey.lexLT a c
  unfold EventKey.lexLT at hab hbc ⊢
  omega

namespace EventKey

/--
The all-zero suffix boundary used for Rust's half-open time horizon
(`OwnerFrontierIndex::pop_before` in `executor/src/safe_horizon.rs`).
-/
def timeBoundary (timeNs : Nat) : EventKey :=
  { timeNs, phase := 0, originNode := 0, originSeq := 0 }

/--
Strict key comparison with `(H, 0, 0, 0)` is exactly Rust's time-only `< H` drain test in
`drain_lp_inner` in `executor/src/safe_horizon.rs`.
-/
theorem lt_timeBoundary_iff (key : EventKey) (timeNs : Nat) :
    key < timeBoundary timeNs ↔ key.timeNs < timeNs := by
  change EventKey.lexLT key (timeBoundary timeNs) ↔ key.timeNs < timeNs
  simp only [EventKey.lexLT, timeBoundary]
  omega

end EventKey

/--
Closed executor event-kind set mirroring `EventKind` in `executor/src/event.rs`.
-/
inductive EventKind where
  | packetArrival
  | txReady
  | txComplete
  | remoteArrival
  | retransmissionTimeout
  | pacingTimer
  deriving DecidableEq, Repr, Ord

/-- Physical FEL placement class mirroring `executor/src/event.rs` (`EventFelClass`). -/
inductive EventFelClass where
  | channel
  | service
  | generator
  | fallbackHeap
  deriving DecidableEq, Repr, Ord

/-- Closed event-kind to FEL-class assignment. -/
def eventFelClass : EventKind → EventFelClass
  | .remoteArrival => .channel
  | .txReady | .txComplete => .service
  | .packetArrival => .generator
  | .retransmissionTimeout | .pacingTimer => .fallbackHeap

/--
Canonical equal-time phase dispatch mirroring `event_phase` in `executor/src/event.rs`.
-/
def eventPhase : EventKind → Nat
  | .packetArrival | .remoteArrival => 0
  | .txComplete | .retransmissionTimeout | .pacingTimer => 1
  | .txReady => 2

@[simp] theorem pacingTimer_phase : eventPhase .pacingTimer = 1 := rfl

@[simp] theorem pacingTimer_fallbackHeap : eventFelClass .pacingTimer = .fallbackHeap := rfl

/--
Rust event header (`Event` in `executor/src/event.rs`) paired with the CE bit of
the transported copy (`RemoteEnvelope` in `executor/src/cpu.rs`). This extra
projection is separate from the Rust key and does not affect queue ordering.
-/
structure Event where
  key : EventKey
  target : NodeId
  kind : EventKind
  payload : PayloadId
  ecnMarked : Bool := false
  deriving DecidableEq, Repr

/--
Inclusive scenario endpoint predicate mirroring the loop condition of `drive` in
`executor/src/scalar.rs`; it is intentionally distinct from a round horizon.
-/
def withinInclusiveStop (stopTimeNs : Nat) (event : Event) : Prop :=
  event.key.timeNs ≤ stopTimeNs

/-- Decidability of the configured inclusive scalar endpoint. -/
instance (stopTimeNs : Nat) (event : Event) :
    Decidable (withinInclusiveStop stopTimeNs event) := by
  unfold withinInclusiveStop
  infer_instance

/--
Exclusive endpoint corresponding to Rust's successful `u128(stop_time_ns) + 1` conversion
(`RoundExecutor::run` in `executor/src/safe_horizon.rs`).
-/
def stopExclusive (stopTimeNs : Nat) : Nat :=
  stopTimeNs + 1

/--
Half-open per-target key-bound predicate mirroring the loop condition of `drain_lp_inner` in
`executor/src/safe_horizon.rs`.
-/
def belowBound (bounds : NodeId → Nat) (event : Event) : Prop :=
  event.key < EventKey.timeBoundary (bounds event.target)

/--
Decidability of Rust's half-open per-LP drain predicate (`drain_lp_inner` in
`executor/src/safe_horizon.rs`).
-/
instance (bounds : NodeId → Nat) (event : Event) :
    Decidable (belowBound bounds event) := by
  unfold belowBound
  infer_instance

/--
The constant time-bound specialization of `belowBound`, matching Rust's global half-open horizon
(`execute_rounds` in `executor/src/safe_horizon.rs`).
-/
theorem belowConstantTimeBound_iff (horizon : Nat) (event : Event) :
    belowBound (fun _ => horizon) event ↔ event.key.timeNs < horizon := by
  unfold belowBound
  exact EventKey.lt_timeBoundary_iff event.key horizon

end DaysExecutor
