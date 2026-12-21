import Proof.Stage.Expiry
import Proof.Collective.DependencySpec

/-! Dependency counters include progress already present at a checkpoint. The
transport supplies the local crossing or the increase in its in-order frontier.
Neither a packet size nor a cumulative acknowledgement substitutes for that delta. -/
namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.image

def count : StagePredecessors → U32
  | .None => 0#u32
  | .One _ => 1#u32
  | .Join _ n => n

def required (d : StageDependencies) : StageSpec.Counts :=
  ⟨(count d.local).val, d.inbound_predecessor_bytes.val⟩

def current (d : StageDependencies) : StageSpec.Counts :=
  ⟨d.local_completed.val, d.inbound_bytes_received.val⟩

theorem count_refines (p : StagePredecessors) : p.count = ok (count p) := by cases p <;> rfl

theorem prerequisites_refines (d : StageDependencies) :
    d.prerequisites_complete = ok (StageSpec.ready (required d) (current d)) := by
  simp only [StageDependencies.prerequisites_complete, StageDependencies.local_complete,
    StageDependencies.inbound_complete, count_refines, bind_ok, decide_eq_true_eq,
    StageSpec.ready, required, current, UScalar.eq_equiv]
  split <;> simp_all

theorem releasable_refines (s : Option CollectiveStage) :
    stage_index.releasable s = ok (s.any fun a =>
      StageSpec.member a.activated (required a.dependencies) (current a.dependencies)) := by
  cases s with
  | none => rfl
  | some a =>
    simp [stage_index.releasable, core.option.Option.is_some_and,
      stage_index.releasable.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool.call_once,
      prerequisites_refines, StageSpec.member]
    cases a.activated <;> rfl

private theorem full_sum {α : Type} (xs : List α) (done total : α → Nat)
    (bound : ∀ a ∈ xs, done a ≤ total a) :
    (xs.map done).sum ≤ (xs.map total).sum ∧
    ((xs.map done).sum = (xs.map total).sum ↔ ∀ a ∈ xs, done a = total a) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at bound ⊢
    obtain ⟨le, iff⟩ := ih bound.2
    rw [← iff]
    constructor <;> omega

open DependencySpec CollectiveSpec in
/-- C5 supplies distinct parents and the sum of inbound work. On an imported
state each source can have a different frontier, including zero. -/
theorem entry_ready (P : Plan) (g : Group) (host : Nat)
    (locals : List Key) (remote : List (Key × Nat)) (d : StageDependencies)
    (done : Key → Bool) (front : Key → Nat)
    (waits : EntryWaits P g.after host locals remote d.inbound_predecessor_bytes.val)
    (length : (count d.local).val = locals.length)
    (finished : d.local_completed.val = (locals.map fun k => (done k).toNat).sum)
    (received : d.inbound_bytes_received.val = (remote.map fun m => front m.1).sum)
    (within : ∀ m, Inbound P g host m → front m.1 ≤ m.2) :
    d.prerequisites_complete = ok true ↔
      (∀ k, Local P g host k → done k = true) ∧
      (∀ m, Inbound P g host m → front m.1 = m.2) := by
  have w := waits.waits g rfl
  have localFull := (full_sum locals (fun k => (done k).toNat) (fun _ => 1)
    (by intro k _; cases done k <;> decide)).2
  have remoteFull := (full_sum remote (fun m => front m.1) (·.2)
    (fun m hm => within m ((w.inbound_mem m).mp hm))).2
  have ones : (locals.map fun _ => 1 : List Nat).sum = locals.length := by
    clear length finished w waits
    induction locals <;> simp_all [Nat.add_comm]
  rw [ones] at localFull
  rw [prerequisites_refines, ok.injEq, StageSpec.ready, decide_eq_true_iff]
  simp only [required, current, finished, received, length, w.bytes_sum,
    StageSpec.Counts.mk.injEq, localFull, remoteFull,
    w.local_mem, w.inbound_mem, Bool.toNat_eq_one]

def localCause (d : StageDependencies) (flow parent : U64) (s : CompletionSignal) :
    PendingCollectiveProgress :=
  ⟨flow, .LocalCompletion, parent, 0#u64, d.local_completed,
    decide (d.inbound_bytes_received = d.inbound_predecessor_bytes),
    d.inbound_bytes_received, 0#u64, 0#u64, s⟩

theorem complete_refines (d : StageDependencies) (flow parent : U64) (s : CompletionSignal)
    (within : d.local_completed.val ≤ (count d.local).val) :
    if StageSpec.waiting (required d) (current d) .completed then
      ∃ n, stage.complete d flow parent s =
          ok (some (localCause d flow parent s), { d with local_completed := n }) ∧
        current { d with local_completed := n } = StageSpec.advance (current d) .completed
    else stage.complete d flow parent s = ok (none, d) := by
  simp only [StageSpec.waiting, required, current, stage.complete,
    StageDependencies.local_complete, count_refines, bind_ok, decide_eq_true_eq, UScalar.eq_equiv]
  split
  · rename_i waiting
    have wait := of_decide_eq_true waiting
    have fit : (count d.local).val ≤ U32.max := by rw [U32.max_eq]; exact U32.le_max _
    obtain ⟨n, add, val⟩ := success (U32.add_spec (x := d.local_completed) (y := 1#u32)
      (by change d.local_completed.val + 1 ≤ U32.max; omega))
    simp only [ite_eq_right (Nat.ne_of_lt wait), add, bind_ok]
    exact ⟨n, by simp only [StageDependencies.inbound_complete, bind_ok]; rfl, by simp [StageSpec.advance, val]⟩
  · rename_i full
    have eq := Nat.le_antisymm within (Nat.le_of_not_lt (fun h => full (decide_eq_true h)))
    rw [ite_eq_left eq]

def remoteCause (d : StageDependencies) (flow parent seq size delta : U64) :
    PendingCollectiveProgress :=
  ⟨flow, .InboundArrival, parent, delta, d.local_completed, false, d.inbound_bytes_received,
    seq, size, ⟨0#u64, 0#u64, 0#u64⟩⟩

/-- All three outcomes, including checked overflow and a delta exceeding the
remaining work. A duplicate can advance by zero while the gate is still waiting. -/
theorem receive_refines (d : StageDependencies) (flow parent seq size delta host : U64)
    (within : d.inbound_bytes_received.val ≤ d.inbound_predecessor_bytes.val) :
    let run := stage.receive d flow parent (.Segment seq size delta) host
    let step := StageSpec.Progress.delivered delta.val
    if StageSpec.waiting (required d) (current d) step then
      if (StageSpec.advance (current d) step).received ≤ (required d).received then
        ∃ n, run = ok (.Ok (some (remoteCause d flow parent seq size delta)),
          { d with inbound_bytes_received := n }) ∧
          current { d with inbound_bytes_received := n } = StageSpec.advance (current d) step
      else run = ok (.Err (.CounterOverflow host), d)
    else run = ok (.Ok none, d) := by
  simp only [StageSpec.waiting, StageSpec.advance, required, current, stage.receive,
    StageDependencies.inbound_complete, bind_ok, decide_eq_true_eq, UScalar.eq_equiv, lift]
  split
  · rename_i waiting
    have wait := of_decide_eq_true waiting
    rw [ite_eq_right (Nat.ne_of_lt wait)]
    have add := checked_add d.inbound_bytes_received delta
    have bound := bounded d.inbound_predecessor_bytes
    split at add
    · obtain ⟨n, eq, val⟩ := add
      simp only [eq, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, gt_iff_lt, UScalar.lt_equiv, val]
      split
      · rw [ite_eq_right (by omega)]
        exact ⟨n, by simp only [CompletionSignal.Insts.CoreDefaultDefault.default, bind_ok]; rfl, by rw [val]⟩
      · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), add]
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rename_i full
    have eq := Nat.le_antisymm within (Nat.le_of_not_lt (fun h => full (decide_eq_true h)))
    rw [ite_eq_left eq]

end StageProof
