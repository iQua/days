import Proof.Sp.WitnessService
import Proof.Sp.Waiting

/-! Two distinct classes share a priority. At 4000 ns the incoming
packet joins behind both classes, the current service completes, and
the unmonitored port starts the oldest waiting packet. -/
namespace SpProof.Witness.Tie

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace LeanGuard.Days.Semantics
open LeanGuard.Days.Sp.Semantics (SchedulerState ensureClassConfig stepSchedule)
open PfcControl PfcControl.Switch PfcControl.SwitchRole
open PfcControl.Switch.Witness (finish empty)
open PfcControl.Reception (OrderedSet)
open Validated.Witness (items enumeration)
open QueueRole.Witness (listOps listLine)

def levels := tiedTable.deref
def backlog := long 12#u64 :: tiedRest
def priorQ := Slice.from (ids tiedQueue) (by change 3 ≤ Usize.max; scalar_tac)
def allQ := Slice.from (ids backlog) (by change 4 ≤ Usize.max; scalar_tac)
def buffer : pfc.egress.Buffer (Slice U64) := ⟨Slice.from [] (by simp), none, 2000#u64⟩

def before (start : Nat) : SchedulerState :=
  { classCount := 2, queue := tiedQueue.map (plainRow levels)
    pending := some (SpSpec.pending (plainRow levels (short 37#u64)) 4000 start)
    priorities := ((∅ : Std.HashMap Nat Nat).insert 0 7).insert 1 7 }

def Recorded : Prop :=
  ∀ start line, ∃ r id next,
    sp_record .Enqueue tieIn.key tieLink.source 0#usize levels (long 24#u64).2 none =
      ok (.Ok (.Sp r)) ∧ sp_scheduler_id r.node r.queue_id = ok id ∧
    LeanGuard.Days.Sp.Semantics.step line
      (setScheduler {} (SpSpec.schedulerId 11 0) (before start)) (observe r id 0 none) =
      .ok (setScheduler (setScheduler {} (SpSpec.schedulerId 11 0) (before start)) id.val next) ∧
    next.queue = backlog.map (plainRow levels) ∧ next.pending = (before start).pending ∧
    next.observed = some 4000

def Arrived : Prop :=
  (∀ Fair : Type, let kind : RustTime.model.SchedulerKind Fair := .StaticPriority tiedTable
                  kind.sp_priorities = ok (some levels) ∧ scheduler_serves_head kind = ok true) ∧
  validate.sp.ordered items levels (tiedQueue.map waiting) = ok (.Ok ()) ∧
  sp.rank lookupFlow tieIn.target levels (long 24#u64).2.flow priorQ right tiedQueue =
    ok (.Ok 3#usize) ∧
  (∃ raw b, scalar.queue.arrive Storage.bounded OrderedSet.ops listOps tieIn 0#u64
    (long 24#u64).2 tieFlowA none .TailDrop 100#u64 16#u64 buffer
    ⟨none, some 11#u64, some 37#u64⟩ false 0#u64 (ids tiedQueue) (.At 3#usize) none =
      ok (.Ok raw, b, false, 0#u64, ids backlog) ∧ Kept raw ∧ b.bytes.val = 3000 ∧ Recorded) ∧
  SpSpec.Represents (level levels) backlog backlog

theorem arrived : Arrived := by
  obtain ⟨result, valid, accepts⟩ := startup_refines (xs := tiedQueue) levels (enumeration _)
  have order : SpSpec.Ordered (level levels) tiedQueue := by
    simp [SpSpec.Ordered, tiedQueue, level, long, short]
    decide
  have nonempty : levels.val ≠ [] := by decide
  have yes := accepts.mpr ⟨nonempty, order, fun _ => rfl⟩
  have rows : Rows lookupFlow tiedQueue priorQ right tiedQueue := by
    refine ⟨rfl, by change 3 ≤ Usize.max; scalar_tac, ?_⟩
    intro x mem
    simp only [tiedQueue, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  obtain ⟨i, scan, rank, count, size, out, b, pending, drops, rest, run, _, step, write⟩ :=
    arrive_plain Storage.bounded OrderedSet.ops listLine (ids tiedQueue) tieIn 0#u64
      (long 24#u64) rfl nonempty rows (accepts.mp yes).2 rfl .TailDrop trivial 100#u64 16#u64
      buffer rfl (some 11#u64) (some 37#u64) false 0#u64 (by rw [U64.max_eq]; decide)
  have at3 : i = 3#usize := UScalar.eq_of_val_eq rank
  have length : count = 3#u64 := UScalar.eq_of_val_eq size
  subst i count
  change ∃ bytes : U64, bytes.val = 2000 + 1000 ∧ (out, b.bytes, pending, drops, rest) =
    (.Ok ⟨some .Enqueue, true, false, none, (none, none)⟩, bytes, false, 0#u64, ids backlog) at step
  obtain ⟨bytes, value, same⟩ := step
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, eq, rfl, rfl, rfl⟩ := same
  refine ⟨fun F => ⟨(scheduler_state F tiedTable).1, (scheduler_state F tiedTable).2.1⟩,
    yes ▸ valid, scan, ⟨_, b, run, ⟨rfl, rfl, rfl, rfl⟩, eq ▸ value, ?_⟩, write.2⟩
  intro start line
  let g := setScheduler {} (SpSpec.schedulerId 11 0) (before start)
  have lookup : g.schedulers.getD (SpSpec.schedulerId 11 0) {rate := none} = before start := by
    simp [g, setScheduler]
  have free : ∀ b ∈ (before start).pending, b.key ≠ ((0#u64).val, (24#u64).val) := by
    intro packet mem
    cases mem
    change (1, 37) ≠ (0, 24)
    decide
  obtain ⟨_, _, _, r, id, next, record, identify, check, _, queue, busy, _, _, time⟩ :=
    write.record (port := none) rfl nonempty line tieIn.key tieLink.source 0#usize rfl
      (by simp) lookup rfl (configured_pair 7 7 rfl rfl) (by simp [before]) rfl
      (by decide) rfl free
  exact ⟨r, id, next, record, identify, check, queue, busy, time⟩

def Reserved : Prop :=
  pfc.egress.complete finish tieDone (ids backlog).head? (some 37#u64) false 4#u64 () =
      ok (.Ok (some 12#u64), none, true, 5#u64) ∧
  ∃ after, pfc.egress.Suffix.emit (.Wake (some 12#u64)) tieDone 15#u64 empty =
    ok (.Ok (), 16#u64, after) ∧
    Appended empty after [EventProof.wire tieReady false]

theorem reserved : Reserved := by
  let hop : Hop := fun _ _ => none
  obtain ⟨result, run, view, _⟩ :=
    finish_plain (finish := finish) (ctx := ()) arrived.2.2.2.2 hop tieDone (some 37#u64)
      false 15#u64 4#u64 (fun _ => rfl)
  have selected : SwitchRole.completion
      (port {} (backlog.map (traffic hop)) (some 37#u64) false 15#u64) = some (12#u64).val := by
    simp [SwitchRole.completion, port, backlog, PfcControl.eligible, Pfc.eligible, Traffic.waiter,
      traffic, long]
  obtain ⟨rfl, after, emit, child⟩ := wake (e := tieDone) 12#u64 view rfl selected
  exact ⟨run, after, emit, child⟩

def check : QueueRole.Check Unit := ⟨fun _ _ => ok (.Ok ())⟩

def Served : Prop :=
  pfc.egress.claim tieReady 11#u64 none true = ok (.Ok (), false) ∧
  SpSpec.select (level levels) (fun _ => true) backlog = some (long 12#u64) ∧
  ∃ rest, scalar.queue.head PhysicalQueue.ops check 11#u64 allQ none 3000#u64 1000#u64 () =
      ok (.Ok 12#u64, rest, some 12#u64, 2000#u64) ∧
    PhysicalQueue.contents rest = ids tiedRest

theorem served : Served := by
  have pops : QueueRole.Pops PhysicalQueue.ops PhysicalQueue.contents allQ := ⟨_, rfl, rfl⟩
  obtain ⟨first, _, _, rest, bytes, run, wait, value⟩ :=
    serve_plain (work := check) (ctx := ()) (x := long 12#u64) (xs := tiedRest)
      arrived.2.2.2.2 allQ pops rfl 11#u64 3000#u64 0#u64 rfl rfl
  have depth : bytes = 2000#u64 := UScalar.eq_of_val_eq value
  subst bytes
  exact ⟨(SpProof.claim_refines tieReady 11#u64 none true {} backlog (fun _ _ => none) 16#u64).1,
    first, rest, run, wait⟩

def prior : SchedulerState :=
  { classCount := 2, observed := some tieReady.key.time_ns.val, queue := backlog.map (plainRow levels)
    priorities := ((∅ : Std.HashMap Nat Nat).insert 0 7).insert 1 7 }

def Scheduled : Prop :=
  ∀ line, ∃ r id next,
    sp_record .Schedule tieReady.key tieLink.source 0#usize levels (long 12#u64).2 (some 5000#u64) =
      ok (.Ok (.Sp r)) ∧ sp_scheduler_id r.node r.queue_id = ok id ∧
    let e := observe r id 0 none
    ensureClassConfig line prior e = .ok next ∧
    stepSchedule line next e = .ok { next with
      queue := tiedRest.map (plainRow levels)
      pending := some (SpSpec.pending (plainRow levels (long 12#u64)) 5000 line) }

theorem scheduled : Scheduled := by
  intro line
  have config : SpSpec.Config (table levels) prior := configured_pair 7 7 rfl rfl
  have clock := transmitted tieLink 4000#u64 5000#u64 (by decide) (by decide) (by decide)
  obtain ⟨deadline, r, id, next, sub, _, record, identify, valid, _, step⟩ :=
    plain_schedule_record (x := long 12#u64) (xs := tiedRest) (by decide) arrived.2.2.2.2
      tieLink tieReady.key 0#usize line (by decide) (by decide) clock config rfl rfl (by decide) rfl
  have due : deadline = 5000#u64 := Option.some.inj (sub.symm.trans (by rfl))
  subst deadline
  exact ⟨r, id, next, record, identify, valid, step⟩

end SpProof.Witness.Tie
