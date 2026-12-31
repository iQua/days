import Proof.Round.Leaving
import Proof.Round.Sprayed
import Proof.Round.Round
import Proof.Round.Marks

/-! # The serial run up to the horizon of a round

`Shipped.course`: from any point of the shipped run, the driver takes the steps before `globalHorizon`, and these steps meet each premise of
`Whole.round` about the serial engine. So no step sends an event to another LP that is due before the horizon: such an event is later than its cause by at
least the least delay of a channel. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.Start hiding State
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}

/-- The step is one of the shipped run, and the model takes the same step. This is all that the theorems about the handlers know of the serial side. -/
def Stands (r : Setting HeapT M A Y) (SWIFT : Bool) (_ : Node) (s : Step) : Prop := ∃ before b f, Taken r SWIFT s before b f

/-- A child is not before its cause. -/
theorem Backed.after' (T : Taken r SWIFT s before b f) {c : Raw} (mem : c ∈ s.children) : s.parent.key.time_ns.val ≤ c.key.time_ns.val := by
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have := (EventProof.child_obligations (realized _)).1 _ _ _ _ T.called.transition _ inside
  rw [T.called.parent] at this
  have := EventKey.lt_implies_le this
  change EventKey.lexLE _ _ at this
  unfold EventKey.lexLE at this
  change (project r.c.marks s.parent).key.timeNs ≤ (project r.c.marks c).key.timeNs
  omega

/-- A child for another LP is later by the delay of a channel. -/
theorem Backed.delayed (T : Taken r SWIFT s before b f) {c : Raw} (mem : c ∈ s.sent) :
    ∃ channel ∈ r.image.channels, s.parent.key.time_ns.val + channel.minDelayNs ≤ c.key.time_ns.val := by
  obtain ⟨mem, away⟩ := List.mem_filter.mp mem
  have inside : project r.c.marks c ∈ f.result.children := T.called.output.1 ▸ T.output ▸ List.mem_map_of_mem mem
  have away : (project r.c.marks c).target ≠ f.node.id := fun eq => (of_decide_eq_true away) (UScalar.eq_of_val_eq (eq.trans T.called.returned.target))
  obtain ⟨channel, declared, _, advance⟩ := T.effects.channels _ inside away
  have later := advance.lowerBound
  rw [T.called.parent] at later
  exact ⟨channel, declared, later⟩

theorem fewer (ts : List scalar.SupersededTimer) (es : List Event) : ∀ e ∈ ts.foldr withdraw es, e ∈ es := by
  induction ts with
  | nil => exact fun _ h => h
  | cons u ts ih => exact fun e mem => ih e (List.eraseP_subset mem)

/-- No event of a run is before the first one, if no child is before its cause. -/
theorem ascends {m : Mark} {HPCC S F T : Bool} {horizon first : Nat} {g g' : State} {es es' : List Event} {log : List Step} (run : Serial m HPCC S F T horizon g es log g' es')
    (kids : ∀ s ∈ log, ∀ c ∈ s.children, s.parent.key.time_ns.val ≤ c.key.time_ns.val) (least : ∀ e ∈ es, first ≤ e.key.timeNs) :
    ∀ s ∈ log, first ≤ s.parent.key.time_ns.val := by
  induction run with
  | over => exact fun _ mem => absurd mem List.not_mem_nil
  | @step g es log g' es' s n at' head early call rest ih =>
    have here : first ≤ s.parent.key.time_ns.val := least _ (List.mem_of_mem_head? head)
    have more := ih (fun s mem => kids s (List.mem_cons_of_mem _ mem)) fun e mem => by
      rw [Step.next, settle, mem_insertEvents_iff] at mem
      rcases mem with mem | mem
      · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
        exact here.trans (kids s List.mem_cons_self c inside)
      · exact least e (at'.2 ▸ List.mem_of_mem_erase (fewer _ _ e mem))
    exact fun s' mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ here) (more s')

theorem Serial.nonempty {m : Mark} {HPCC S F T : Bool} {horizon : Nat} {g g' : State} {es es' : List Event} {log : List Step} (run : Serial m HPCC S F T horizon g es log g' es')
    (mem : s ∈ log) : ∃ e, e ∈ es := by
  cases run with
  | over => cases mem
  | step _ _ _ head => exact ⟨_, List.mem_of_mem_head? head⟩

/-- **The serial engine up to the horizon of a round.** From any point of the shipped run: the driver takes the steps before a horizon that is not
    behind `globalHorizon`, and they meet the premises of `Whole.round`. -/
theorem Shipped.course (E : Shipped r t SWIFT)
    {last : Queue HeapT M} {final x : State} {before : MachineState Rows} {log : List (Visit HeapT M State)} (P : Point r last final x before log)
    (prior : Prior r (ranBodies SWIFT r) before)
    {horizon : Nat} (within : ∀ t ∈ r.d.cut, horizon ≤ t) (bound : horizon ≤ globalHorizon r.image before) :
    ∃ done rest steps x' after, log = done ++ rest ∧ Serial r.c.marks r.HPCC r.SPRAY SWIFT r.TRIM horizon x before.pending steps x' after.pending ∧
      Course r.c.marks SWIFT (Left r) (Stands r SWIFT) horizon steps x' after.pending ∧
      Point r last final x' after rest ∧ Prior r (ranBodies SWIFT r) after := by
  have stops : horizon ≤ r.image.stopTimeNs + 1 := bound.trans (by
    simp only [globalHorizon, stopExclusive]; split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _)
  obtain ⟨done, rest, steps, x', after, split, run, taken, P', prior'⟩ := E.steps within stops P prior
  refine ⟨done, rest, steps, x', after, split, run, ?_, P', prior'⟩
  obtain ⟨⟨_, _, _, _, _, start⟩, _⟩ := P
  refine { settled := fun s mem => ?_, passes := fun s mem n member owner => ?_, later := fun s mem c inside => ?_, final := ?_ }
  · obtain ⟨m, _, _, T⟩ := taken s mem
    obtain ⟨q, R⟩ := T.queue
    exact T.pending ▸ E.settled T.sync R.machine
  · obtain ⟨m, b, f, T⟩ := taken s mem
    obtain ⟨q, R⟩ := T.queue
    exact ⟨E.passes T member owner (fun host due _ waits _ leaves => E.alone T member owner E.shared.first host due (T.pending ▸ E.settled T.sync R.machine) waits leaves) (fun _ => E.unrouted T member owner)
      (fun switch due q x₀ x was now => by
        obtain ⟨n', call⟩ := run.called mem
        obtain ⟨_, _, target, _⟩ := id call
        obtain ⟨mem', id', _⟩ := dispatch_target target
        have same : n' = n := descriptor_injective (List.inj_on_of_nodup_map E.machine.ids (E.declared T.sync (by simpa using mem')) (E.declared T.sync member) (id'.trans (congrArg UScalar.val owner).symm))
        exact starts_marks (same ▸ call) switch due T.sync.valid.2.2.1.store was now), _, _, _, T⟩
  · obtain ⟨m, b, f, T⟩ := taken s mem
    obtain ⟨channel, declared, delay⟩ := Backed.delayed T inside
    obtain ⟨l, is, le⟩ := minimumChannelDelay_le_of_mem r.image declared
    obtain ⟨e, first⟩ := run.nonempty mem
    obtain ⟨least, frontier, _⟩ := minimumLPFrontier_le_of_pending r.image before start.machine first
    have all : ∀ e ∈ before.pending, least ≤ e.key.timeNs := fun e mem => by
      obtain ⟨least', frontier', le⟩ := minimumLPFrontier_le_of_pending r.image before start.machine mem
      cases frontier.symm.trans frontier'; exact le
    have here := ascends run (fun s mem c inside => by obtain ⟨_, _, _, T⟩ := taken s mem; exact Backed.after' T inside) all s mem
    simp only [globalHorizon, frontier, is, frontierPlusLookahead] at bound
    have := bound.trans (Nat.min_le_right _ _)
    omega
  · obtain ⟨⟨_, _, _, _, _, R⟩, _, sync, _⟩ := P'
    exact E.settled sync R.machine

end RoundProof
