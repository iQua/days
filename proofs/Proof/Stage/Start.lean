import Proof.Stage.OrderSpec
import Proof.Roce.Allocate
import Proof.Words

/-! The status, token and complete ordered output of a single timer opening. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open LeanGuard.Days.Collective

def timer : stage.Timer → StageSpec.Timer
  | .Compute d => .compute d.val
  | .Notify c => .notify c.interval_ns.val c.first_departure_ns.val c.packet_size_bytes.val

def delay : stage.Timer → U64
  | .Compute d => d
  | .Notify c => c.interval_ns

def bytes : stage.Timer → U64
  | .Compute _ => 0#u64
  | .Notify c => c.packet_size_bytes

def tag : stage.Timer → image.PacketKind
  | .Compute _ => .Data
  | .Notify _ => .StageNotify

theorem delay_eq (t : stage.Timer) : (delay t).val = (timer t).waitNs := by cases t <;> rfl
theorem bytes_eq (t : stage.Timer) : (bytes t).val = (timer t).bytes := by cases t <;> rfl

def status : image.GeneratorStatus → Status
  | .Scheduled => .scheduled
  | .Stopped => .stopped
  | .Finished => .finished
  | .Blocked => .blocked

def opening : stage.Opening → StageSpec.Opening
  | .Tcp => .tcp
  | .Roce => .roce
  | .Timer t => .timer (timer t)

def classify (g : image.FlowGeneratorKind) (s : Option image.CollectiveStage) :
    Option StageSpec.Opening :=
  match g with
  | .Tcp _ => some .tcp
  | .Roce _ | .Hpcc _ | .Falcon _ => some .roce
  | .Constant c =>
    match s.map (·.role) with
    | some (image.StageRole.Compute d) => some (.timer (.compute d.duration_ns.val))
    | _ => some (.timer (timer (.Notify c)))
  | _ => none

theorem opening_refines (g : image.FlowGeneratorKind) (s : Option image.CollectiveStage) :
    ∃ x, stage.opening g s = ok x ∧ x.map opening = classify g s := by
  cases g <;> try exact ⟨_, rfl, rfl⟩
  cases s with
  | none => exact ⟨_, rfl, rfl⟩
  | some s =>
    cases h : s.role <;> simp [stage.opening, classify, h, opening, timer]

/-- An exact postcondition including failure side effects and every descriptor
and child field. The request list distinguishes a stopped timer from a live timer
whose payload happens to be zero. -/
def StartRel (t : stage.Timer) (host flow cursor : U64)
    (spec : Except StageSpec.Refusal StageSpec.Start)
    (ret : core.result.Result stage.Start ExecutionError × U64) : Prop :=
  match spec with
  | .error .time => ret = (.Err (.GeneratorTimeOverflow flow), cursor)
  | .error .payload => ret = (.Err (.PayloadSequenceOverflow host), cursor)
  | .ok r => ∃ x, ret.1 = .Ok x ∧ ret.2.val = r.cursor ∧
      status x.next.status = r.status ∧ x.next.departure_time_ns.val = r.deadline ∧
      x.next.payload.val = r.payload ∧
      match x.request with
      | none => r.requests = []
      | some (p, child) =>
        r.requests = [.timer child.target.val child.payload.val child.time_ns.val] ∧
        child.kind = .PacingTimer ∧ child.payload = x.next.payload ∧
        p = ⟨child.payload, flow, bytes t, false, tag t⟩

theorem wordMax : maxU64 = U64.max := by rw [U64.max_eq]; rfl

theorem bounded (x : U64) : x.val ≤ U64.max := by
  rw [U64.max_eq]
  exact U64.le_max x

theorem checked_add (x y : U64) :
    if x.val + y.val ≤ U64.max then
      ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val
    else U64.checked_add x y = none := by
  rw [RoceProof.word_max]
  exact RoceProof.check_add x y

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem start_refines (t : stage.Timer) (host flow now stop width cursor : U64) :
    ∃ ret, t.start host flow now stop width cursor = ok ret ∧
      StartRel t host flow cursor
        (StageSpec.start (timer t) now.val stop.val host.val width.val cursor.val) ret := by
  have add := checked_add now (delay t)
  simp only [StageSpec.start, StageSpec.release, StageSpec.token, wordMax, ← delay_eq]
  unfold stage.Timer.start
  conv =>
    enter [1, ret, 1, 1, 1]
    equals ok (delay t, bytes t, tag t) => cases t <;> rfl
  simp only [bind_ok, lift, Aeneas.Std.uncurry]
  split at add
  · obtain ⟨due, hd, hv⟩ := add
    simp only [hd, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, gt_iff_lt, UScalar.lt_equiv, ← hv]
    by_cases late : stop.val < due.val
    · have bound : cursor.val ≤ U64.max := bounded cursor
      rw [ite_eq_left late]
      simp only [ite_eq_right (Nat.not_le.mpr late)]
      split <;> [omega; skip]
      split <;> [omega; skip]
      exact ⟨_, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [ite_eq_right late, ite_eq_left (Nat.le_of_not_lt late), allocate_payload_id]
      have alloc := EventProof.from_node_sequence_refines host width cursor
      dsimp only at alloc
      rw [ite_eq_right (Nat.not_lt.mpr (bounded due))]
      split at alloc
      · obtain ⟨id, hi, idv⟩ := alloc
        have step := checked_add cursor 1#u64
        rw [show (1#u64).val = 1 by rfl, ite_eq_left (by omega)] at step
        obtain ⟨next, hn, nv⟩ := step
        have room : ¬ (U64.max < cursor.val + 1 ∨
            U64.max < host.val + width.val * cursor.val) := by omega
        simp only [ite_eq_right room, hi, hn, bind_ok]
        exact ⟨_, rfl, _, rfl, nv, rfl, rfl, idv, by simp only [idv], rfl, rfl, rfl⟩
      · have full : U64.max < cursor.val + 1 ∨
            U64.max < host.val + width.val * cursor.val := by omega
        rw [ite_eq_left full]
        simp [alloc, StartRel]
  · have bound : stop.val ≤ U64.max := bounded stop
    simp only [add, ite_eq_right (show ¬ now.val + (delay t).val ≤ stop.val by omega)]
    rw [ite_eq_left (by omega)]
    simp [StartRel]

end StageProof
