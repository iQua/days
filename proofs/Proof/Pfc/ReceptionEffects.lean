import Proof.Pfc.Reception
import Proof.Pfc.PortStateControllers

/-! Receipt publication and terminal descriptor accounting at either
egress. The projection keeps an arbitrary remainder so that preserving
the port, its queue and the sender table is part of the contract. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace

abbrev Row := MechanismTransitionRecord
abbrev Status := core.result.Result Unit ExecutionError

structure Resident where
  descriptor : PacketDescriptor
  created : Option U64
  transmitters : U64
  terminal : Bool

abbrev Packets := PayloadId → Option Resident

/-- Terminal packets with a pending transmission remain available to
its completion. Payloads outside the operation are unchanged. -/
def consumed (packets : Packets) (id : PayloadId) : Packets :=
  fun q =>
    if q.val = id.val then
      (packets id).bind fun d =>
        if d.transmitters.val = 0 then none else some { d with terminal := true }
    else packets q

structure Projection (B : Type) where
  owner : B
  full : Bool
  log : List Row
  packets : Packets

def Projection.append {B : Type} (x : Projection B) (rows : List Row) : Projection B :=
  { x with log := x.log ++ rows }

def Projection.consume {B : Type} (x : Projection B) (id : PayloadId) : Projection B :=
  { x with packets := consumed x.packets id }

/-- Ordinary log, mode and packet-store operations. The caller decides
what to append, which mode retains rows, and which payload to retire. -/
structure SinkOps {T B : Type} (ops : pfc.reception.Sink T) (view : T → Projection B) : Prop where
  mode : ∀ t, ops.mode t = ok (if (view t).full then .Full else .Summary)
  push : ∀ t row, (view t).log.length < Usize.max → ∃ u,
    ops.push t row = ok u ∧ view u = (view t).append [row]
  extend : ∀ t (rows : alloc.vec.Vec Row), (view t).log.length + rows.val.length ≤ Usize.max →
    ∃ u, ops.extend t rows = ok u ∧ view u = (view t).append rows.val
  terminal : ∀ t id, ∃ u, ops.terminal t id = ok
    ((if ((view t).packets id).isSome then .Ok () else .Err (.UnknownPacket id)), u) ∧
    view u = (view t).consume id

def Exit (node : Nat) (expected : Option Error) (status : Status) : Prop :=
  match expected with
  | none => status = .Ok ()
  | some (.missing id) => ∃ x : PayloadId, x.val = id ∧ status = .Err (.UnknownPacket x)
  | some (.deferred .origin) =>
      ∃ x : NodeId, x.val = node ∧ status = .Err (.OriginSequenceOverflow x)
  | some (.deferred (.tick flow)) =>
      ∃ x : FlowId, x.val = flow ∧ status = .Err (.GeneratorTimeOverflow x)

structure Prepared (receipt : pfc.reception.Receipt) (s : Step) (written : List Row) : Prop where
  record : Switch.RecordView receipt.record s.record
  terminal : receipt.terminal.val = s.record.frame.payload
  restarts : receipt.restarts.val = match s.failure with
    | some (.tick _) => []
    | _ => written
  status : Exit s.record.frame.node (s.failure.map .deferred) receipt.result

structure Delivered {B : Type} (s : Step) (written : List Row)
    (before after : Projection B) (status : Status) : Prop where
  row : ∃ (r : PfcControlTransitionRecord) (id : PayloadId),
    Switch.RecordView r s.record ∧ id.val = s.record.frame.payload ∧
    after = (before.append (observations before.full s (.PfcControl r) written)).consume id ∧
    Exit s.record.frame.node (outcome (before.packets id).isSome s) status

variable {T B : Type} {ops : pfc.reception.Sink T} {view : T → Projection B}
  {receipt : pfc.reception.Receipt} {s : Step} {written : List Row}

private theorem publish (lib : SinkOps ops view) (t : T)
    (ready : Prepared receipt s written)
    (room : (view t).log.length + 1 + receipt.restarts.val.length ≤ Usize.max) :
    ∃ mid, (match (if (view t).full then ObservationMode.Full else .Summary) with
      | .Summary => ok t
      | .Full => do
        let u ← ops.push t (.PfcControl receipt.record)
        ops.extend u receipt.restarts) = ok mid ∧
      view mid = (view t).append
        (observations (view t).full s (.PfcControl receipt.record) written) := by
  cases full : (view t).full with
  | false =>
    exact ⟨t, rfl, by simp [observations, Projection.append]⟩
  | true =>
    obtain ⟨u, pushed, first⟩ := lib.push t (.PfcControl receipt.record) (by omega)
    obtain ⟨v, added, final⟩ := lib.extend u receipt.restarts
      (by simpa [first, Projection.append] using room)
    refine ⟨v, by simp [pushed, added], ?_⟩
    rw [final, first]
    simp [observations, Projection.append, ready.restarts]
    cases s.failure with
    | none => rfl
    | some e => cases e <;> rfl

/-- A storage error overrides the deferred result. In both modes the
control packet is retired, and no further sender or port write occurs. -/
theorem finish_refines (lib : SinkOps ops view) (t : T)
    (ready : Prepared receipt s written)
    (room : (view t).log.length + 1 + receipt.restarts.val.length ≤ Usize.max) :
    ∃ status out, pfc.reception.Receipt.finish ops receipt t = ok (status, out) ∧
      Delivered s written (view t) (view out) status := by
  obtain ⟨mid, run, logged⟩ := publish lib t ready room
  obtain ⟨out, retire, done⟩ := lib.terminal mid receipt.terminal
  rw [logged] at done retire
  simp only [Projection.append] at retire
  simp only [pfc.reception.Receipt.finish, lib.mode, bind_ok]
  cases full : (view t).full <;>
    simp only [full, Bool.false_eq_true, ↓reduceIte] at run ⊢ <;>
    simp only [run, bind_ok, retire]
  all_goals
    by_cases present : ((view t).packets receipt.terminal).isSome
    case neg =>
      refine ⟨.Err (.UnknownPacket receipt.terminal), out, ?_,
        ⟨receipt.record, receipt.terminal, ready.record, ready.terminal, done, ?_⟩⟩
      · simp [uncurry, present, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp [outcome, present, Exit, ready.terminal]
    case pos =>
      refine ⟨receipt.result, out, ?_,
        ⟨receipt.record, receipt.terminal, ready.record, ready.terminal, done, ?_⟩⟩
      · simp [uncurry, present, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [outcome, present] using ready.status

end PfcControl.Reception
