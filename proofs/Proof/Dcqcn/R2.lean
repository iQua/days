import Proof.Dcqcn.PacketBounds
import Proof.Pfc.ValidatedTable

/-! Read the forecasts from successful Rust returns. In particular the
bookkeeping check need not have run when a frozen generator requests
its payload reservation. -/

namespace DcqcnProof.RateBounds

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open DcqcnHostSpec
open PfcControl.Validated (bound)

variable {r : RateGenerator} {g : FlowGeneratorState} {k : ℕ} {n stop : U64}

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch

theorem remaining_rate_pacing_ticks (p : Positive r)
    (run : pacing.remaining_rate_pacing_ticks arithmetic g r = ok k) :
    (SourceProof.rspec r).RemainingTicks (SourceProof.sender g r) k := by
  have bytes : g.bytes_emitted.val ≤ r.total_bytes.val := by
    by_contra! h
    have sub : r.total_bytes - g.bytes_emitted = fail .integerOverflow := by
      change UScalar.sub _ _ = _
      simp only [UScalar.sub, h, ite_true]
    simp [pacing.remaining_rate_pacing_ticks, sub] at run
  obtain ⟨_, eq, spec⟩ := remaining p bytes
  rwa [Result.ok.injEq.mp (run.symm.trans eq)]

private theorem bookkeeping
    (run : pacing.rate_packets_within_ticks arithmetic g r false k = ok (.Ok (some n))) :
    ∃ left, source.rate_remaining g r = ok (.Ok left) := by
  simp only [pacing.rate_packets_within_ticks, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨result, check, run⟩ := bound run
  cases result with
  | Ok left => exact ⟨left, check⟩
  | Err _ => simp at run

theorem rate_packets_within_ticks (p : Positive r)
    (run : pacing.rate_packets_within_ticks arithmetic g r false k = ok (.Ok (some n))) :
    Packets (SourceProof.rspec r) (SourceProof.sender g r) k n.val := by
  obtain ⟨_, check⟩ := bookkeeping run
  obtain ⟨m, eq, spec⟩ := within_ticks p check k
  rw [run] at eq
  simp at eq
  rwa [eq]

private theorem active_check
    (run : pacing.executable_rate_pacing_ticks arithmetic g r stop false = ok (.Ok k))
    (active : pending (SourceProof.next g.next_emission) = true)
    (time : g.next_emission.departure_time_ns.val ≤ stop.val) :
    ∃ left, source.rate_remaining g r = ok (.Ok left) := by
  have early : ¬g.next_emission.departure_time_ns > stop := not_lt.mpr time
  rcases (pending_status g).mp active with hs | hs <;>
    simp only [pacing.executable_rate_pacing_ticks, hs, early, bind_ok, Bool.false_eq_true,
      ↓reduceIte] at run <;>
    obtain ⟨result, check, run⟩ := bound run <;>
    cases result <;> first | exact ⟨_, check⟩ | simp at run

/-- No extra premise on packet bookkeeping in the zero-window case. -/
theorem rate_payload_allocations (p : Positive r)
    (run : pacing.rate_payload_allocations arithmetic g r stop false = ok (.Ok (some n))) :
    Allocations (SourceProof.rspec r) (SourceProof.sender g r) (SourceProof.next g.next_emission)
      stop.val n.val := by
  have ex := run
  rw [pacing.rate_payload_allocations] at ex
  obtain ⟨result, ticks, ex⟩ := bound ex
  cases result with
  | Err _ => simp at ex
  | Ok k =>
    by_cases active : pending (SourceProof.next g.next_emission) = true ∧
        g.next_emission.departure_time_ns.val ≤ stop.val
    · obtain ⟨_, check⟩ := active_check ticks active.1 active.2
      obtain ⟨m, eq, spec⟩ := allocations p check stop
      rw [run] at eq
      simp at eq
      rwa [eq]
    have zero : k = 0 := by
      cases hs : g.next_emission.status <;>
        simp [pending, SourceProof.next, SourceProof.status, hs] at active <;>
        simp_all only [pacing.executable_rate_pacing_ticks, gt_iff_lt, UScalar.lt_equiv,
          arithmetic, bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
          core.result.Result.Ok.injEq] <;> exact ticks.symm
    subst k
    simp [arithmetic] at ex
    subst n
    refine ⟨_, (Bounds.generator r g stop p.size p.den p.rate p.interval).1, ?_⟩
    change ¬(pending (SourceProof.next g.next_emission) = true ∧
      (SourceProof.next g.next_emission).time ≤ stop.val) at active
    simp [future, active, SourceSpec.Rate.run]

variable {d : DcqcnGenerator}

theorem maximum_positive (h : Admitted g d stop) (size : 0 < d.rate.packet_size_bytes.val) :
    Positive (maximum d) := by
  refine ⟨size, show 0 < d.rate.rate_denominator.val by rw [h.den]; decide, ?_, h.interval⟩
  have valid := h.config
  simp [LeanGuard.Days.Dcqcn.validConfig, cfg] at valid
  change 0 < d.controller.config.maximum_rate_bps.val
  grind only

/-- The DCQCN arm of executable_generator_packets. The pending guard
is the caller's. The selected rate and both counts are extracted. -/
def attempts (g : FlowGeneratorState) (d : DcqcnGenerator) (stop : U64) :
    Result (core.result.Result (Option U64) source.SourceRefusal) := do
  if pending (SourceProof.next g.next_emission) then
    let r ← pacing.fastest d
    pacing.executable_rate_packets arithmetic g r stop false
  else
    ok (.Ok (some 0#u64))

theorem sends {s : SourceSpec.Rate.Sender}
    (admitted : Admitted g d stop) (size : 0 < d.rate.packet_size_bytes.val)
    (moves : Paced (pace d.rate) d.controller.config.maximum_rate_bps.val
      (SourceProof.sender g d.rate) k s) (ticks : k ≤ window g (maximum d) stop)
    (run : attempts g d stop = ok (.Ok (some n))) :
    s.packets - g.packets_emitted.val ≤ n.val := by
  by_cases active : pending (SourceProof.next g.next_emission) = true
  · have fastest : pacing.fastest d = ok (maximum d) := rfl
    simp only [attempts, active, ↓reduceIte, fastest, bind_ok] at run
    have ex := run
    rw [pacing.executable_rate_packets] at ex
    obtain ⟨result, -, ex⟩ := bound ex
    cases result with
    | Err _ => simp at ex
    | Ok t =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ex
      obtain ⟨_, check⟩ := bookkeeping ex
      obtain ⟨-, m, eq, cap⟩ := forecast admitted (maximum_positive admitted size) check moves ticks
      rw [run] at eq
      simp at eq
      rwa [eq]
  · simp [window, future, active] at ticks
    subst k
    cases moves
    simp [SourceProof.sender]

/-- At the last send that needs a new token, the actual allocation
forecast bounds all tokens issued since the cut. -/
theorem descriptors {s : SourceSpec.Rate.Sender}
    (admitted : Admitted g d stop) (size : 0 < d.rate.packet_size_bytes.val)
    (moves : Paced (pace d.rate) d.controller.config.maximum_rate_bps.val
      (SourceProof.sender g d.rate) k s) (ticks : k < window g (maximum d) stop)
    (left : s.sent < d.rate.total_bytes.val)
    (run : pacing.rate_payload_allocations arithmetic g (maximum d) stop false =
      ok (.Ok (some n))) :
    s.packets - g.packets_emitted.val ≤ n.val := by
  have slots := rate_payload_allocations (maximum_positive admitted size) run
  have rate : SourceProof.rspec (maximum d) =
      (pace d.rate).at d.controller.config.maximum_rate_bps.val := by
    simp [SourceProof.rspec, maximum, pace, Pacing.at, admitted.den]
  rw [rate] at slots
  exact moves.successors admitted.bytes ticks left slots

end DcqcnProof.RateBounds
