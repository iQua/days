import Proof.Pfc.SettlementState
import Proof.Pfc.SettlementStorage
import Proof.Pfc.HostRoleObservation

/-! The host's common ACK, NACK and timeout exit. The transport can
change pacing or report an error. The class write and its effect on
the whole physical index follow here. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.roce RustTime.mechanism_trace RustTime.stage_index
open LeanGuard.Days.Semantics Reception

/-- The caller carries the received header into a full trace. -/
def responseAction : Signal → pfc.Response
  | some (true, h) => .Nack h
  | some (false, h) => .Ack h
  | none => .Timeout

structure Reply (parent : Event) (signal : Signal) (p : U8) (full : Bool)
    (before : RoceSenderView) (staged t : FlowGeneratorState) (r : RoceGenerator)
    (row : Option MechanismTransitionRecord) : Prop where
  fields : t = { staged with
    kind := .Roce r
    next_emission := { staged.next_emission with status := t.next_emission.status }
    feedback := { staged.feedback with
      outstanding_bytes := t.feedback.outstanding_bytes
      unacknowledged_bytes := t.feedback.outstanding_bytes } }
  outstanding : t.feedback.outstanding_bytes.val = staged.bytes_emitted.val - r.snd_una.val
  settled : Settled staged t r
  trace : ∃ (after : RoceSenderView) (due : U64), Grid.senderView after = Grid.senderState t r ∧
    due.val = DcqcnProof.due r.controller ∧
    row = if full then
      some (Host.responseRecord (responseAction signal) parent p t r after due before) else none
  published : ∀ advance, Published full advance row

variable {W T : Type} {ops : pfc.reception.Parked W} {entries : W → List Nat}
  {sets out : Sets W} {initial table : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8} {mask : Pfc.PauseMask} {i : Usize} {flow : FlowDescriptor}
  {parent : Event} {signal : Signal} {withinStop full : Bool}
  {g staged t : FlowGeneratorState} {prior r : RoceGenerator}

private theorem preserved (inv : Inventory entries sets initial stages classes mask)
    (source : Located initial classes i g prior flow)
    (slot : table.items.val[i.val]? = some staged)
    (others : ∀ j, i.val ≠ j → table.items.val[j]? = initial.items.val[j]?)
    (transport : Transport g staged prior r (expected parent signal g prior r withinStop))
    {before : RoceSenderView} {row : Option MechanismTransitionRecord}
    (reply : Reply parent signal flow.priority full before staged t r row)
    (changed : ∀ c j, Contains entries out c j ↔ Contains entries sets c j ∧
      ¬(flow.priority.val = c ∧ (Host.releaseSlot (some i) (Grid.senderConfig r)
        (Grid.senderState t r)).map UScalar.val = some j)) :
    Inventory entries out ⟨table.items.set i t⟩ stages classes mask := by
  have installed : t.kind = .Roce r := congrArg FlowGeneratorState.kind reply.fields
  have sameFlow : t.flow = g.flow := by rw [reply.fields, transport.writes]
  refine inventory_write inv slot others installed (sameFlow.symm ▸ source.priority) ?_ ?_
  · intro c
    rw [changed, inv, selected_at source.slot source.kind source.priority,
      transport.membership reply.settled]
    by_cases same : flow.priority.val = c
    · by_cases held : ParkedWork (Grid.senderConfig r) (Grid.senderState t r) <;>
        unfold ParkedWork at held ⊢ <;> simp [same, Host.releaseSlot, held]
    · simp [same]
  · intro c j different
    rw [changed]
    unfold Host.releaseSlot
    split <;> simp [different]

/-- A transport error propagates before any installation, index edit
or response record. This includes arithmetic failure on a restart. -/
theorem response_error (ops : pfc.reception.Parked W) (parent : Event) (flow : FlowDescriptor)
    (signal : Signal) (i : Usize) (table : Host.Generators) (sets : Option (Sets W))
    (r : RoceGenerator) (before : Option RoceSenderView) (e : ExecutionError) :
    pfc.host.respond (T := T) ops parent flow signal i table sets r before (.Err e) =
      ok (.Err e, table, fun t => t, sets) := by
  simp [pfc.host.respond, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Before settlement, an ACK or NACK can already have incremented the
arrival counter. That write alone preserves the entire index. -/
theorem arrival_inventory (inv : Inventory entries sets initial stages classes mask)
    (source : Located initial classes i g prior flow) (arrivals : U64) :
    Inventory entries sets ⟨initial.items.set i
      {g with feedback := {g.feedback with arrivals}}⟩ stages classes mask := by
  refine inventory_write inv source.slot (fun _ _ => rfl) source.kind source.priority
    (fun c => ?_) (fun _ _ _ => Iff.rfl)
  exact (inv c i.val).trans (selected_at source.slot source.kind source.priority c)

/-- A successful transport response installs the settled sender at its
actual table position, removes precisely the obsolete pause index and
returns the optional typed record. Timer and collective metadata pass
through unchanged. The post-state inventory is a conclusion. -/
theorem respond_refines (laws : SetLaws ops entries)
    (inv : Inventory entries sets initial stages classes mask)
    (source : Located initial classes i g prior flow)
    (slot : table.items.val[i.val]? = some staged)
    (others : ∀ j, i.val ≠ j → table.items.val[j]? = initial.items.val[j]?)
    (transport : Transport g staged prior r (expected parent signal g prior r withinStop))
    (outstanding : r.snd_una.val ≤ staged.bytes_emitted.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)
    (full : Bool) (output : T) :
    ∃ before t out row,
      pfc.host.snapshot full {g with feedback := {g.feedback with arrivals := staged.feedback.arrivals}}
        prior = ok (if full then some before else none) ∧
      Grid.senderView before = Grid.senderState g prior ∧
      pfc.host.respond ops parent flow signal i table (some sets) r
        (if full then some before else none) (.Ok output) =
        ok (.Ok (output, row), ⟨table.items.set i t⟩, fun u => u, some out) ∧
      Reply parent signal flow.priority full before staged t r row ∧
      (∀ c j, Contains entries out c j ↔ Contains entries sets c j ∧
        ¬(flow.priority.val = c ∧ (Host.releaseSlot (some i) (Grid.senderConfig r)
          (Grid.senderState t r)).map UScalar.val = some j)) ∧
      Inventory entries out ⟨table.items.set i t⟩ stages classes mask := by
  obtain ⟨before, snapshot, first⟩ := snapshot_refines full
    {g with feedback := {g.feedback with arrivals := staged.feedback.arrivals}} prior
  let start := if full then some before else none
  obtain ⟨t, after, due, finish, fields, count, settled, view, time⟩ :=
    Host.response_refines (responseAction signal) parent flow.priority (some i) staged r start
      outstanding maximum
  let row := start.map (Host.responseRecord (responseAction signal) parent flow.priority t r after due)
  obtain ⟨out, erase, changed⟩ := remove_refines laws flow.priority source.bound
    (Host.releaseSlot (some i) (Grid.senderConfig r) (Grid.senderState t r)) sets
  have reply : Reply parent signal flow.priority full before staged t r row :=
    ⟨fields, count, settled, ⟨after, due, view, time, by cases full <;> rfl⟩,
      fun advance => publish_refines full advance row⟩
  refine ⟨before, t, out, row, snapshot, first, ?_, reply, changed,
    preserved inv source slot others transport reply changed⟩
  obtain ⟨get, _, write⟩ := Host.at_index table.items i staged slot
  cases table
  unfold start at finish
  rcases signal with _ | ⟨_ | _, h⟩ <;>
    simp only [responseAction] at finish <;>
    simp only [pfc.host.respond, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      get, core.option.Option.is_some, RustTime.core.bool.Bool.then_some, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, finish, uncurry, write, erase] <;> rfl

end PfcControl.HostRole
