import Proof.Pfc.AdmissionWaiting

/-! End-to-end verdict of the ingress check called from image validation. -/

namespace PfcControl.Admission

open Aeneas Aeneas.Std Result RustTime.validate RustTime.validate.pfc
open RustTime.image (PfcIngressState LinkDescriptor)
open RustTime.event (PayloadId)
open LeanGuard.Days.LinkReplay (Monitor)

private theorem priority_iff (m : Monitor) (waiting reachable wire : Nat) :
    validPriority m waiting reachable wire ↔
      m.occupancy = (if m.xoff = 0 then 0 else waiting) ∧
      validPriority m m.occupancy reachable wire := by
  unfold validPriority
  split <;> simp only [decide_eq_true_eq] <;> grind

private theorem accepts_iff (r : Reaction) (i : PfcIngressState) (reachable : Counters)
    (xs : List Frame) :
    accepts r (monitors i) (word reachable) xs ↔
      r.fits ∧ ∀ n : Nat, n < 8 →
        validPriority (monitors i n) (waitingBytes xs n) (word reachable n) r.lineBytes := by
  simp [accepts]

variable {i : PfcIngressState} {xs : List Frame} {a : Counters} {r : Reaction}

private theorem Overflow.reject (full : Overflow i xs) (reachable : Counters) :
    ¬accepts r (monitors i) (word reachable) xs := by
  obtain ⟨p, hp, on, larger⟩ := full
  intro pass
  have eq := ((priority_iff _ _ _ _).mp ((accepts_iff _ _ _ _).mp pass |>.2 p hp)).1
  rw [ite_eq_right on] at eq
  change word i.occupancy_bytes p = _ at eq
  rw [word_at _ _ hp] at eq
  rw [← eq, U64.max_eq] at larger
  exact Nat.not_lt_of_ge (U64.le_max _) larger

private theorem Tally.accepts_iff (counts : Tally i xs a) (fits : r.fits)
    (reachable : Counters) :
    accepts r (monitors i) (word reachable) xs ↔
      i.occupancy_bytes.val = a.val ∧ ∀ n : Nat, n < 8 →
        validPriority (monitors i n) (monitors i n).occupancy (word reachable n) r.lineBytes := by
  rw [Admission.accepts_iff, and_iff_right fits]
  constructor
  · intro pass
    refine ⟨?_, fun n hn => ((priority_iff _ _ _ _).mp (pass n hn)).2⟩
    apply List.ext_getElem (by simp)
    intro p hi ha
    have hp : p < 8 := by simpa using hi
    have eq := ((priority_iff _ _ _ _).mp (pass p hp)).1
    change word i.occupancy_bytes p = _ at eq
    rw [← counts p hp, word_at _ _ hp, word_at _ _ hp] at eq
    exact (UScalar.eq_equiv _ _).mpr eq
  · rintro ⟨same, pass⟩ n hn
    refine (priority_iff _ _ _ _).mpr ⟨?_, pass n hn⟩
    rw [← counts n hn]
    change word i.occupancy_bytes n = word a n
    simp only [word, same]

def reaction (controlled : LinkDescriptor) (delay : U64) : Reaction :=
  ⟨controlled.rate_bps.val, controlled.propagation_ns.val, delay.val⟩

private theorem line_case (controlled : LinkDescriptor) (delay : U64) :
    let run := pfc_line_rate_bytes controlled.rate_bps controlled.propagation_ns delay
    let r := reaction controlled delay
    ((∃ message, run = ok (.Err message)) ∧ ¬r.fits) ∨
      (∃ line, run = ok (.Ok line) ∧ line.val = r.lineBytes ∧ r.fits) := by
  have amount := line_rate_bytes_refines controlled.rate_bps controlled.propagation_ns delay
  dsimp only [reaction, Reaction.fits] at *
  split_ifs at amount
  · refine Or.inl ⟨⟨_, amount⟩, ?_⟩
    intro h
    have := of_decide_eq_true h
    rw [U128.max_eq] at *
    omega
  · refine Or.inl ⟨⟨_, amount⟩, ?_⟩
    intro h
    have := of_decide_eq_true h
    rw [U128.max_eq] at *
    omega
  · obtain ⟨line, run, eq⟩ := amount
    exact Or.inr ⟨line, run, eq, by apply decide_eq_true; rw [U128.max_eq] at *; omega⟩

variable {T : Type} {read : PacketRead T} {ctx : T} {inventory : Inventory}
  {left right : Slice PayloadId}

/-- For every pair of queue slices and resolved inventory the extracted check
returns a Rust result. Success is equivalent to the independent admission rule,
including the checked reaction budget and exact byte sums for all classes. -/
theorem validate_ingress_refines (i : PfcIngressState) (controlled : LinkDescriptor)
    (delay : U64) (reachable : Counters)
    (resolved : ∀ id ∈ left.val ++ right.val, Resolved read ctx inventory id) :
    Verdict (validate_ingress read i controlled delay reachable (left, right) ctx)
      (accepts (reaction controlled delay) (monitors i) (word reachable)
        ((left.val ++ right.val).filterMap (waitingFrame inventory))) := by
  simp only [validate_ingress, uncurry, List.filterMap_append]
  rcases line_case controlled delay with
    ⟨⟨message, run⟩, tooLarge⟩ | ⟨line, run, exactLine, fits⟩
  · simp only [run, bind_ok, verdict_error, accepts_iff]
    exact fun pass => tooLarge pass.1
  simp only [run, bind_ok]
  rw [List.forall_mem_append] at resolved
  have first := count_waiting_refines left resolved.1 (tally_empty i)
  rw [List.nil_append] at first
  rcases first with ⟨bytes, done, counts⟩ | ⟨⟨bytes, failed⟩, full⟩
  · simp only [done, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
    rcases count_waiting_refines right resolved.2 counts with
      ⟨total, complete, all⟩ | ⟨⟨total, failed⟩, full⟩
    · simp only [complete, bind_ok, uncurry,
        compare_counters, decide_eq_true_eq, all.accepts_iff fits reachable]
      by_cases same : i.occupancy_bytes.val = total.val
      · simp only [same, ne_eq, not_true_eq_false, ↓reduceIte, true_and, ← exactLine]
        exact validate_limits_refines _ _ _
      · simp only [ite_eq_left same, verdict_error]
        exact fun pass => same pass.1
    · simp only [failed, bind_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, verdict_error]
      exact full.reject reachable
  · simp only [failed, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, verdict_error]
    exact (full.append _).reject reachable

/-- Feed each successful image check into the switch rule. The exact
64-byte reverse delay fixes the reaction window. For any crossing, the
provisioned monitor can absorb the bounded wire traffic and final frame.
Queue policy and shared queue capacity can still cause a drop. -/
theorem accepted_priority (controlled reverse : LinkDescriptor) (delay : U64)
    (reachable : Counters)
    (time : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (resolved : ∀ id ∈ left.val ++ right.val, Resolved read ctx inventory id)
    (run : validate_ingress read i controlled delay reachable (left, right) ctx = ok (.Ok ()))
    (p : Usize) (bound : p.val < 8) :
    let m := Threshold.monitor i p bound
    let frames := (left.val ++ right.val).filterMap (waitingFrame inventory)
    let r := Reaction.mk controlled.rate_bps.val controlled.propagation_ns.val
      (DaysExecutor.linkDelayNs (TimeProof.link reverse) 64)
    Threshold.Valid m ∧
      validPriority m (waitingBytes frames p.val) (word reachable p.val) r.lineBytes ∧
      ∀ prev first wire last : Nat, prev < m.xoff → m.xoff ≤ prev + first →
        first ≤ m.frame → wire ≤ r.lineBytes → last ≤ m.frame →
        Threshold.overflow { m with occupancy := prev + first + wire, asserted := true } last =
          false := by
  have elapsed := TimeProof.delay_ns_refines reverse 64#u64
  simp only [TimeProof.Refines, time, show (64#u64).val = 64 from rfl] at elapsed
  split_ifs at elapsed <;> simp at elapsed
  have pass := validate_ingress_refines i controlled delay reachable resolved
  rw [run, verdict_success, accepts_iff] at pass
  have valid := pass.2 p.val bound
  rw [monitor_at i p bound, reaction, elapsed] at valid
  refine ⟨?_, valid, ?_⟩
  · unfold Threshold.Valid
    unfold validPriority at valid
    split at valid
    · exact Or.inl (by assumption)
    obtain ⟨_, cap, band, room, _, state⟩ := of_decide_eq_true valid
    exact Or.inr ⟨band, by omega, cap, state⟩
  · intro prev first wire last below cross bounded reactionTime final
    have on : (Threshold.monitor i p bound).xoff ≠ 0 := by omega
    rw [validPriority, ite_eq_right on] at valid
    obtain ⟨_, _, _, room, _, _⟩ := of_decide_eq_true valid
    let m := Threshold.monitor i p bound
    have safe := (reserve_iff _ _ (m.capacity - m.xoff)).mp
      (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact room))
      m.xoff prev first wire last below (by omega) bounded reactionTime final
    unfold m at safe
    have fits : ¬(Threshold.monitor i p bound).capacity < prev + first + wire + last := by omega
    simp only [Threshold.overflow, decide_eq_false fits, Bool.and_false]

end PfcControl.Admission
