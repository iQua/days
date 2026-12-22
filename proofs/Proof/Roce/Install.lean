import Proof.Roce.Transport

/-! The PFC index is optional. Both forms of respond install the
settled sender and return all timer and stage metadata unchanged. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.mechanism_trace LeanGuard.Days.Roce
open PfcControl PfcControl.Reception
open PfcControl.Grid (senderConfig senderState senderView)
open PfcControl.HostRole (expected Signal Located Reply responseAction publish_refines)

def stage (initial : Host.Generators) (i : Usize) (j : FlowGeneratorState) : Host.Generators :=
  ⟨initial.items.set i j⟩

def noted (g j : FlowGeneratorState) : FlowGeneratorState :=
  {g with feedback := {g.feedback with arrivals := j.feedback.arrivals}}

variable {W T : Type} {initial : Host.Generators} {classes : FlowId → Option U8}
  {i : Usize} {flow : FlowDescriptor} {parent : Event} {signal : Signal} {inside : Bool}
  {g j : FlowGeneratorState} {prior r : RoceGenerator}

theorem staged_slot (source : Located initial classes i g prior flow) (j : FlowGeneratorState) :
    (stage initial i j).items.val[i.val]? = some j ∧
    ∀ n, i.val ≠ n → (stage initial i j).items.val[n]? = initial.items.val[n]? := by
  simp only [stage, Slice.set_val_eq]
  exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp source.slot).choose,
    fun _ h => List.getElem?_set_ne h⟩

theorem Response.finish (step : Response parent signal g j prior r inside)
    {p : U8} {full : Bool} {before : RoceSenderView} {t : FlowGeneratorState}
    {row : Option MechanismTransitionRecord} (reply : Reply parent signal p full before j t r row) :
    senderState t r = (expected parent signal g prior r inside).1 ∧ mirrors t r ∧
      t.kind = .Roce r ∧ t.flow = g.flow ∧
      t.feedback.arrivals = j.feedback.arrivals := by
  refine ⟨reply.settled.trans step.view, ?_, congrArg FlowGeneratorState.kind reply.fields,
    ?_, ?_⟩
  · unfold mirrors
    rw [reply.fields]
    exact ⟨reply.outstanding, reply.outstanding⟩
  · rw [reply.fields, step.transport.writes]
  · rw [reply.fields]

theorem Response.indexed {ops : pfc.reception.Parked W} {entries : W → List Nat}
    {sets : Sets W} {stages : Slice (Option CollectiveStage)}
    {mask : LeanGuard.Days.Semantics.Pfc.PauseMask}
    (step : Response parent signal g j prior r inside)
    (laws : HostRole.SetLaws ops entries)
    (inv : Reception.Inventory entries sets initial stages classes mask)
    (source : Located initial classes i g prior flow) (full : Bool) :
    ∃ before t out row,
      pfc.host.snapshot full (noted g j) prior = ok (if full then some before else none) ∧
      senderView before = senderState g prior ∧
      pfc.host.respond ops parent flow.priority (responseAction signal) i j (some sets) r
        (if full then some before else none) = ok (row, t, some out) ∧
      Reply parent signal flow.priority full before j t r row ∧
      senderState t r = (expected parent signal g prior r inside).1 ∧ mirrors t r ∧
      Reception.Inventory entries out (stage (stage initial i j) i t) stages classes mask := by
  obtain ⟨slot, others⟩ := staged_slot source j
  obtain ⟨before, t, out, row, snapshot, first, run, reply, _, inventory⟩ :=
    HostRole.respond_refines laws inv source slot others step.transport step.outstanding
      step.maximum full
  exact ⟨before, t, out, row, snapshot, first, run, reply, (step.finish reply).1,
    (step.finish reply).2.1, inventory⟩

theorem Response.unindexed (ops : pfc.reception.Parked W)
    (step : Response parent signal g j prior r inside)
    (i : Usize) (flow : FlowDescriptor) (full : Bool) :
    ∃ before t row,
      pfc.host.snapshot full (noted g j) prior = ok (if full then some before else none) ∧
      senderView before = senderState g prior ∧
      pfc.host.respond ops parent flow.priority (responseAction signal) i j none r
        (if full then some before else none) = ok (row, t, none) ∧
      Reply parent signal flow.priority full before j t r row ∧
      senderState t r = (expected parent signal g prior r inside).1 ∧ mirrors t r := by
  obtain ⟨before, snapshot, first⟩ := HostRole.snapshot_refines full (noted g j) prior
  let start := if full then some before else none
  obtain ⟨t, after, due, finish, fields, count, settled, view, time⟩ :=
    Host.response_refines (responseAction signal) parent flow.priority none j r start
      step.outstanding step.maximum
  let row := start.map (Host.responseRecord (responseAction signal) parent flow.priority t r after due)
  have reply : Reply parent signal flow.priority full before j t r row :=
    ⟨fields, count, settled, ⟨after, due, view, time, by cases full <;> rfl⟩,
      fun advance => publish_refines full advance row⟩
  refine ⟨before, t, row, snapshot, first, ?_, reply, (step.finish reply).1,
    (step.finish reply).2.1⟩
  unfold start at finish
  simp only [pfc.host.respond, core.option.Option.is_some, core.bool.Bool.then_some, Option.isSome_none,
    Bool.false_eq_true, ite_false, bind_ok, finish, uncurry, pfc.host.remove]
  rfl

end RoceProof
