import Proof.Pfc.ReceptionWitnessSwitch
import Proof.Pfc.ReceptionWitnessSender

/-! A live RESUME cut releases one queue pair. The witness uses the
actual inventory validator and the host caller. The before- and
after-positions refer to the same stored array. -/

namespace PfcControl.Reception.Witness.Sender

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open alloc.vec (Vec)
open LeanGuard.Days.Semantics

private def pair : PfcControl.Parked := ⟨0, 3, 1, 0, 1000⟩

private def plan := step (.host input.stop.val [pair]) input.port input.frame

private theorem identified {q : PfcControl.Parked}
    (flow : q.flow = 0) (priority : q.priority = 3) (token : q.token = 1)
    (anchor : q.anchor = 0) (interval : q.interval = 1000) : q = pair := by
  cases q
  simp_all [pair]

private theorem one {qs : List Host.Pair}
    (order : qs.Pairwise (fun q r => q.parked.flow < r.parked.flow))
    (atIndex : Host.PairTable Model.priority [flow] input.frame.now table.items qs)
    (all : ∀ c i, (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
      Host.Selected table.items stages classes input.mask c i) :
    qs.map Host.Pair.parked = [pair] := by
  have same (q : Host.Pair) (mem : q ∈ qs) : q.parked = pair := by
    obtain ⟨g, r, get, entry, _⟩ := atIndex.atIndex q mem
    obtain ⟨_, rfl, rfl⟩ := slot get entry.kind
    have cls := ((selected _ _).mp ((all _ _).mp ⟨q, mem, rfl, rfl⟩)).1
    exact identified entry.parked.flow.symm cls entry.parked.token.symm entry.parked.anchor.symm
      entry.parked.interval.symm
  cases qs with
  | nil =>
    obtain ⟨_, mem, _⟩ := (all 3 0).mpr ((selected _ _).mpr ⟨rfl, rfl⟩)
    cases mem
  | cons x xs =>
    cases xs with
    | nil => exact congrArg (fun q => [q]) (same x List.mem_cons_self)
    | cons y ys =>
      have lt := (List.pairwise_cons.mp order).1 y List.mem_cons_self
      rw [same x List.mem_cons_self, same y (List.mem_cons_of_mem _ List.mem_cons_self)] at lt
      exact False.elim (Nat.lt_irrefl _ lt)

private theorem freed : released input.port input.frame = true := by
  have after : Pfc.eligible (input.frame.maskAfter input.mask) 3 = true := by
    simp [Pfc.eligible, Frame.maskAfter, Pfc.applyControl, Input.frame, Input.mask, input]
  change ((!Pfc.eligible input.mask 3) && Pfc.eligible (input.frame.maskAfter input.mask) 3) = true
  rw [held, after]
  rfl

private def timer : DaysExecutor.Event := ⟨⟨488000, 1, 1, 462⟩, 1, .pacingTimer, 1, false⟩

private theorem scheduled : plan.failure = none ∧ emitted input.port plan = [timer] := by
  have no : wake input.port input.frame = none := by simp [wake, Input.port, input]
  have done : plan.failure = none := by
    simp only [plan, step, no, restartPairs, freed]
    rfl
  refine ⟨done, ?_⟩
  simp only [emitted, plan, step, no, restartPairs, freed]
  rfl

private abbrev Slots := HostSlots OrderedSet PositionSet
private def initial : Projection Slots :=
  ⟨⟨input.sets, positions, false, input.cursor, table⟩, true, [], input.packets⟩
private def write (s : Slots) : Projection Slots := { initial with owner := s }

private theorem queue : Ring Model.read input.packets Model.flow [flow] input.ring (Slice.new _)
    input.port.waiting input.waiting := by
  constructor <;> simp [Input.ring, Input.port, input]

/-- The concrete RESUME commits its stored fields, empties the parked
inventory and numbers one pacing timer for 488000 ns. -/
def Realized (c : Capture) : Prop :=
  c = captured ∧ ∃ actual final out controllers cleared rows endState,
    let changed : Slots := ⟨controllers, cleared, actual.ready, actual.cursor, final⟩
    pfc.reception.host OrderedSet.ops Model.look PositionSet.next Model.priority
      input.event input.header input.stop input.sets input.busy false input.cursor
      (input.ring, Slice.new _) (input.packets, [flow]) table none [0#usize] [flow]
      (Vec.new _) = ok (actual, final, out) ∧
    pfc.reception.HostStep.store OrderedSet.ops PositionSet.ops actual input.sets positions
      false input.cursor = ok (hostReceipt actual, controllers, cleared, actual.ready, actual.cursor) ∧
    pfc.reception.Receipt.finish (Model.sink Slots) (hostReceipt actual) (write changed) =
      ok (.Ok (), endState) ∧
    State OrderedSet.ids controllers input.busy actual.ready actual.cursor (committed input.port plan) ∧
    Positions PositionSet.entries cleared (fun _ => []) ∧
    Inventory PositionSet.entries cleared final stages classes (input.frame.maskAfter input.mask) ∧
    Numbered input.port plan (Vec.new _) out actual.cursor ∧ emitted input.port plan = [timer] ∧
    Delivered plan rows (write changed) endState (.Ok ()) ∧ endState.owner = changed

private theorem iter (w : PositionSet) (slot : positions.val[input.frame.header.priority]? = some w) :
    Host.GetPositions PositionSet.next [0#usize] (PositionSet.entries w) := by
  have three : input.frame.header.priority = 3 := by simp [Input.frame, input]
  rw [three] at slot
  have same : w = ⟨[0#usize], by simp, by simp; scalar_tac⟩ := by
    simpa [positions, class3] using slot.symm
  subst same
  exact PositionSet.iter [0#usize]

theorem applies : Realized captured := by
  have small : input.held.values.length < Usize.max := by simp [input]; scalar_tac
  obtain ⟨qs, actual, final, out, controllers, cleared, rows, status, endState, run, store, finish,
    order, entries, all, _, installed, left, inventory, numbered, delivery, done, _⟩ :=
    host_refines OrderedSet.model PositionSet.parked (input.wire rfl) input.state stored
      (input.room small) queue image check (Model.closures _ _)
      iter input.stop (Vec.new _) (by simp)
      (Model.sink_ops _) initial rfl (fun _ => rfl) write (fun _ _ => rfl) (by simp [initial])
  have proposal : Host.proposal input.port input.frame input.stop.val qs = plan := by
    rw [Host.proposal, one order entries all]
    rfl
  rw [proposal] at installed numbered delivery
  have statusOk : status = .Ok () := by
    obtain ⟨_, id, _, terminal, _, exit⟩ := delivery.row
    change Exit _ (outcome (input.packets id).isSome plan) status at exit
    simpa [outcome, input.resident id terminal, scheduled.1, Exit] using exit
  subst status
  have empty : remaining input.port input.frame parked = fun _ => [] := by
    funext c
    simp only [remaining, freed]
    by_cases eq : c = 3 <;> simp [parked, Input.frame, eq]
  rw [empty] at left
  exact ⟨rfl, actual, final, out, controllers, cleared, rows, endState, run, store, finish,
    installed, left, inventory, numbered, scheduled.2, delivery, done⟩

end PfcControl.Reception.Witness.Sender
