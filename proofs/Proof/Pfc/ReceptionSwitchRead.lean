import Proof.Pfc.ReceptionSwitchActivation

/-! Resolving the addressed egress and executing its control arrival.
An absent egress or an attached scheduler without PFC fails before any
writes. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open LeanGuard.Days.Semantics
open EventProof (Children)

variable {T S K : Type} {ops : pfc.reception.SwitchStore T S K} {view : T → Bank S K}
  {slot : Usize} {flows : FlowId → Option FlowDescriptor} {contents : K → List U64}
  {t : T} {e : Egress S K} {sets : Sets S} {ids : S → List NodeId}
  {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}

theorem controlled {A : Type} (node : NodeId) (state : Option A) :
    pfc.reception.controlled node state = ok (match state with
      | none => .Err (.InvalidSchedulerState node)
      | some x => .Ok x) := by cases state <;> rfl

theorem locate_refines (lib : SwitchOps ops view slot flows contents)
    (frame : Control parent header f) (t : T) (node : NodeId) :
    pfc.reception.locate ops t slot node header.controlled_link =
      ok (if addressed f (((view t).owner.bind Egress.link).map (·.val)) then .Ok 0#usize
          else .Err (.MissingSwitchQueue node (some header.controlled_link))) := by
  rw [pfc.reception.locate, pfc.reception.locate_loop.eq_def]
  cases owner : (view t).owner with
  | none => simp [lib.count, owner, addressed]
  | some e =>
    have last : pfc.reception.locate_loop ops t slot node header.controlled_link 1#usize =
        ok (.Err (.MissingSwitchQueue node (some header.controlled_link))) := by
      rw [pfc.reception.locate_loop.eq_def]
      simp [lib.count, owner]
    obtain ⟨i, inc, eq⟩ := Protocols.success
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have one : i = 1#usize := (UScalar.eq_equiv _ _).mpr (by rw [eq]; rfl)
    subst i
    cases link : e.link <;>
      simp [lib.count, owner, lib.link _ _ owner, link, UScalar.lt_equiv, UScalar.eq_equiv,
        inc, last, addressed, frame.link]
    split <;> rfl

theorem switch_reject (ops : pfc.reception.SwitchStore T S K) (t : T)
    (slot : Usize) (node : NodeDescriptor) (parent : Event) (header : PfcHeader)
    (children out : Children) (error : ExecutionError)
    (run : pfc.reception.prepare ops t slot node parent header children = ok (.Err error, out)) :
    pfc.reception.switch ops t slot node parent header children = ok (.Err error, t, out) := by
  simp [pfc.reception.switch, run, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem switch_missing (lib : SwitchOps ops view slot flows contents)
    (frame : Control parent header f) (node : NodeDescriptor) (children : Children)
    (wrong : addressed f (((view t).owner.bind Egress.link).map (·.val)) = false) :
    pfc.reception.switch ops t slot node parent header children =
      ok (.Err (.MissingSwitchQueue node.id (some header.controlled_link)), t, children) := by
  apply switch_reject
  rw [pfc.reception.prepare, locate_refines lib frame, wrong]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem switch_uncontrolled (lib : SwitchOps ops view slot flows contents)
    (owner : (view t).owner = some e) (frame : Control parent header f)
    (link : addressed f (e.link.map (·.val))) (node : NodeDescriptor) (children : Children)
    (absent : e.port.sets = none) :
    pfc.reception.switch ops t slot node parent header children =
      ok (.Err (.InvalidSchedulerState node.id), t, children) := by
  apply switch_reject
  simp [pfc.reception.prepare, locate_refines lib frame, owner, link, lib.read _ _ owner,
    absent, controlled, lift, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Only a RESUME may borrow an existing index. Both cases visit the
same payload slices and classify through the real packet and flow reads. -/
theorem prepare_refines (lib : SwitchOps ops view slot flows contents)
    (ordered : Ordered ops.ControllersInst ids) (owner : (view t).owner = some e)
    (frame : Control parent header f) (link : addressed f (e.link.map (·.val)))
    (active : e.port.sets = some sets)
    (state : State ids sets e.port.in_service e.port.ready e.port.cursor p)
    (room : (p.mask.getD f.header.priority []).length < Usize.max)
    (queue : Residents flows (view t).packets e.port.payloads p.waiting)
    (old : Indexed contents e.keys p.waiting e.port.cursor)
    (node : NodeDescriptor) (children : Children) (space : children.val.length < Usize.max) :
    ∃ q actual out, pfc.reception.prepare ops t slot node parent header children =
        ok (.Ok (0#usize, actual), out) ∧
      q.order.isSome = (!f.header.pause && e.keys.isSome) ∧
      Switch.Output p f q children actual out := by
  obtain ⟨port, snapshot, input⟩ := snapshot_refines ordered frame state room
  let order := if f.header.pause then none else e.keys
  have wake : pfc.reception.wake_order ops t slot 0#usize header.pause = ok order := by
    simp only [pfc.reception.wake_order, frame.action, lib.order _ _ owner, order]
    split <;> rfl
  have stored : Indexed contents order p.waiting e.port.cursor := by
    cases action : f.header.pause
    · simpa [order, action] using old
    · simp [Indexed, order, action]
  obtain ⟨q, load, used, viewQueue⟩ := Switch.Storage.queue_view lib.rings order (queue.rows lib)
    queue.fits (fun o h => by
      obtain ⟨es, table, same⟩ := stored o h
      exact ⟨es, _, table, same⟩)
  obtain ⟨actual, out, receive, done⟩ := Switch.receive_refines input viewQueue children space
  refine ⟨q, actual, out, ?_, ?_, done⟩
  · change pfc.order.Waiting.from_slices ops.orderLaneInst e.port.payloads order = ok q at load
    have cast : UScalar.cast .U64 0#usize = 0#u64 := by scalar_tac
    simp only [pfc.reception.prepare, locate_refines lib frame, owner, Option.bind_some, link,
      ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lib.read _ _ owner,
      lift, cast, active, controlled, snapshot, wake, load, switchClass] at receive ⊢
    simp only [receive, bind_ok, uncurry]
  · rw [used]
    cases action : f.header.pause <;> simp [order, action]

end PfcControl.Reception
