import Proof.Pfc.ForecastAssertions
import Proof.Pfc.ForecastMerge

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast

theorem active_iff (m : PfcIngressState) (traffic : List Traffic) (p : Nat) :
    active (enabled m.xoff_threshold_bytes) (flag m.pause_asserted) traffic p ↔
      carried m p ∨ (enabled m.xoff_threshold_bytes p ∧ touches traffic p) := by
  simp [active, carried, touches, and_or_left, bne_iff_ne]

def required (m : PfcIngressState) (traffic : List Traffic) :=
  budget (enabled m.xoff_threshold_bytes) (flag m.pause_asserted) traffic

theorem required_eq (m : PfcIngressState) (traffic : List Traffic) :
    required m traffic =
      2 * charge m.xoff_threshold_bytes traffic + ((List.range 8).filter (carried m)).length := rfl

private def Applied (m : PfcIngressState) (owner : U64) (lane : ControlWork) (frames : U64)
    (ownerOut laneOut : U64) (bits : Flags) (traffic : List Traffic) : Prop :=
  ownerOut.val = owner.val + frames.val + required m traffic ∧
  laneOut.val = lane.frames.val + frames.val + required m traffic ∧
  ∀ p, p < 8 → (flag bits p ↔ flag lane.active p ∨
    active (enabled m.xoff_threshold_bytes) (flag m.pause_asserted) traffic p)

variable {m : PfcIngressState} {owner frames ownerOut laneOut : U64} {lane : ControlWork}
  {bits : Flags}

private theorem applied {a : Flags} {n : U64} {head tail all : List Traffic}
    (paid : n.val = frames.val + 2 * charge m.xoff_threshold_bytes head)
    (marked : Marked m.xoff_threshold_bytes lane.active a head)
    (sum : charge m.xoff_threshold_bytes all = charge m.xoff_threshold_bytes head +
      charge m.xoff_threshold_bytes tail)
    (present : ∀ p, touches all p ↔ touches head p ∨ touches tail p)
    (later : Applied m owner { lane with active := a } n ownerOut laneOut bits tail) :
    Applied m owner lane frames ownerOut laneOut bits all := by
  obtain ⟨first, second, flags⟩ := later
  dsimp only at first second flags
  rw [required_eq] at first second
  refine ⟨by rw [required_eq, sum]; omega, by rw [required_eq, sum]; omega, ?_⟩
  intro p hp
  rw [flags p hp, marked p hp, active_iff, active_iff, present]
  simp only [and_or_left, or_assoc, or_left_comm]

private theorem finished {n : U64}
    (done : assertions m lane.active frames = ok (.Ok (), bits, n))
    (left : add_packet_count owner n = ok (.Ok (), ownerOut))
    (right : add_packet_count lane.frames n = ok (.Ok (), laneOut)) :
    Applied m owner lane frames ownerOut laneOut bits [] := by
  obtain ⟨carriedCount, carriedBits⟩ := assertions_exact done
  have sum : n.val = frames.val + required m [] := by simpa [required_eq] using carriedCount
  refine ⟨by rw [packet_add left, sum, Nat.add_assoc], by rw [packet_add right, sum, Nat.add_assoc], ?_⟩
  intro p hp
  simpa [active_iff] using carriedBits p hp

variable {R F G S : Type} {next : Packets R} {row : Flows F} {group : Groups G R}
  {index : Positions S} {flows : F} {groups : G} {ctx : S} {v : Motion}

private theorem sweep {data replies : Slice Usize}
    (reads : Reads next row group index flows groups ctx v)
    (lane : ControlWork) (frames : U64) (i j : Usize)
    (run : work_loop next row group index j m owner lane flows groups ctx data replies frames i =
      ok (.Ok (), ownerOut, laneOut, bits)) :
    Applied m owner lane frames ownerOut laneOut bits
      (v.traffic m.controlled_link (data.val.drop i.val) (replies.val.drop j.val)) := by
  rw [work_loop] at run
  obtain ⟨entry, pick, run⟩ := bound run
  cases entry with
  | none =>
    obtain ⟨left, right⟩ := exhausted pick
    simp only [left, right, List.drop_length, Motion.traffic, List.flatMap_nil, List.append_nil]
    obtain ⟨⟨status, active, total⟩, finish, run⟩ := bound run
    cases status with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨status, amount⟩, byOwner, run⟩ := bound run
      cases status with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at run
      | Ok _ =>
        simp only [uncurry, bind_ok] at run
        obtain ⟨⟨answer, increase⟩, byLink, run⟩ := bound run
        simp only [uncurry, ok.injEq, Prod.mk.injEq] at run
        rw [run.1, run.2.2.1] at byLink
        rw [run.2.1] at byOwner
        rw [run.2.2.2] at finish
        exact finished finish byOwner byLink
  | some triple =>
    obtain ⟨key, f, r⟩ := triple
    obtain ⟨either, forward, reverse⟩ := selected pick
    obtain ⟨⟨flow, n, k⟩, lookup, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨status, a⟩, call, run⟩ := bound run
    cases status with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok extra =>
      obtain ⟨marked, charged⟩ := contribution_exact reads lookup call
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨status, total⟩, add, run⟩ := bound run
      cases status with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at run
      | Ok _ =>
        have paid := packet_add add
        rw [charged] at paid
        simp only [uncurry, bind_ok] at run
        obtain ⟨left, inc, run⟩ := bound run
        have stepped : advance i f left := by
          unfold advance
          split at inc
          · have sum := UScalar.add_equiv i 1#usize
            simp [inc] at sum
            rw [ite_eq_left (by assumption)]
            exact sum.2.1
          · rw [ite_eq_right (by assumption), ← ok.injEq.mp inc]
        have continued : ∃ right, advance j r right ∧
            work_loop next row group index right m owner { lane with active := a } flows groups ctx
              data replies total left = ok (.Ok (), ownerOut, laneOut, bits) := by
          split at run
          case isTrue yes =>
            obtain ⟨right, increase, run⟩ := bound run
            have sum := UScalar.add_equiv j 1#usize
            simp [increase] at sum
            exact ⟨right, by rw [advance, ite_eq_left yes]; exact sum.2.1, run⟩
          case isFalse no => exact ⟨j, by rw [advance, ite_eq_right no], run⟩
        obtain ⟨right, advanced, later⟩ := continued
        obtain ⟨sum, present⟩ := separated v m.controlled_link m.xoff_threshold_bytes
          forward reverse stepped advanced
        have nextRun := sweep reads { lane with active := a } total left right later
        exact applied paid marked sum present nextRun
termination_by (data.val.length - i.val) + (replies.val.length - j.val)
decreasing_by
  have first := (partition forward stepped).2
  have second := (partition reverse advanced).2
  rcases either with yes | yes <;> simp [yes] at first second <;> omega

/-- The actual PFC forecast from both ordinary route lists. Every
packet and assertion contributes to both sequence reservations. The
same pass computes the active bits used by the sparse order check. -/
theorem work_exact {data replies : Slice Usize} {out : ControlWork}
    (reads : Reads next row group index flows groups ctx v)
    (run : work next row group index m owner lane (data, replies) flows groups ctx =
      ok (.Ok (), ownerOut, out)) :
    let rows := v.traffic m.controlled_link data.val replies.val
    ownerOut.val = owner.val + required m rows ∧
    out.frames.val = lane.frames.val + required m rows ∧
    ∀ p, p < 8 → (flag out.active p ↔ flag lane.active p ∨
      active (enabled m.xoff_threshold_bytes) (flag m.pause_asserted) rows p) := by
  unfold work at run
  obtain ⟨⟨status, amount, count, a⟩, scan, last⟩ := bound run
  simp only [uncurry, ok.injEq, Prod.mk.injEq] at last
  rw [last.1, last.2.1] at scan
  rw [← last.2.2]
  simpa [Applied] using sweep reads lane 0#u64 0#usize 0#usize scan

end PfcControl.Validated.Forecast
