import Proof.Pfc.Append
import Proof.Pfc.Assign
import Proof.Pfc.Waiting

/-!
The switch receives a resolved PFC control arrival. The header, local port
and borrowed queue are inputs. The output describes one persistent controller
edit, terminal consumption, pending state and an ordered child write. The
lookup supplies a class for each packet, independently of the mask.
-/
namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar RustTime.mechanism_trace
open LeanGuard.Days.Semantics
open EventProof (wire Children)

/-- Only one egress is addressed. The frame selects a slot in an
eight-entry mask. Its controller list is the ordered snapshot of that slot. -/
structure Input (port : pfc.Port) (parent : Event) (header : RustTime.image.PfcHeader)
    (p : Port) (f : Frame) : Prop where
  frame : wire parent false = f.event
  link : header.controlled_link.val = f.header.controlledLink
  priority : header.priority.val = f.header.priority
  action : header.pause = f.header.pause
  bound : f.header.priority < 8
  queue : port.queue_id.val = 0
  before : port.controllers.val.map (·.val) = p.mask.getD f.header.priority []
  strict : (p.mask.getD f.header.priority []).Pairwise (· < ·)
  room : Room port.controllers.val parent.key.origin_node header.pause
  mask : Mask port.paused p.mask
  busy : port.in_service.map (·.val) = p.busy
  ready : port.ready = p.ready
  cursor : port.cursor.val = p.cursor

/-- All persistent control record fields, including the ordered sets. -/
structure RecordView (actual : PfcControlTransitionRecord) (r : Record) : Prop where
  key : EventProof.key actual.key = r.frame.event.key
  node : actual.node.val = r.frame.node
  queue : actual.queue_id.val = 0
  link : actual.controlled_link.val = r.frame.header.controlledLink
  controller : actual.controller.val = r.frame.controller
  priority : actual.priority.val = r.frame.header.priority
  action : actual.action = if r.frame.header.pause then .Pause else .Resume
  before : actual.before_controllers.val.map (·.val) = r.before
  after : actual.after_controllers.val.map (·.val) = r.after

/-- A successful write preserves the prefix and appends exactly the
specified suffix. Exhaustion leaves both the cursor and buffer intact. -/
def Issued (p : Port) (f : Frame) (before : Children)
    (status : core.result.Result Unit ExecutionError) (cursor : U64) (out : Children) : Prop :=
  let s := step .switch p f
  match s.failure with
  | none => status = .Ok () ∧ cursor.val = s.port.cursor ∧
      ∃ suffix, out.val = before.val ++ suffix ∧ suffix.map (fun e => wire e false) = s.children
  | some .origin => (∃ node, node.val = f.node ∧ status = .Err (.OriginSequenceOverflow node)) ∧
      cursor.val = p.cursor ∧ out = before
  | some (.tick _) => False

structure Output (p : Port) (f : Frame) (q : pfc.Waiting) (before : Children)
    (actual : pfc.Step) (out : Children) : Prop where
  record : RecordView actual.record (step .switch p f).record
  terminal : actual.terminal.val = f.payload
  ready : actual.ready = (step .switch p f).port.ready
  cached : q.order.isSome → actual.reads.val = 0
  emitted : Issued p f before actual.emission actual.cursor out

variable {port : pfc.Port} {parent : Event} {header : RustTime.image.PfcHeader}
  {p : Port} {f : Frame}

private theorem empty_iff (v : alloc.vec.Vec NodeId) (xs : List Nat)
    (view : v.val.map (·.val) = xs) : v.is_empty = ok xs.isEmpty := by
  subst xs
  unfold alloc.vec.Vec.is_empty alloc.vec.Vec.length
  cases v.val <;> simp

private theorem set_gate (inp : Input port parent header p f)
    (slot : Usize) (eq : slot.val = f.header.priority) :
    Mask (port.paused.set slot (!Pfc.eligible (f.maskAfter p.mask) f.header.priority))
      (f.maskAfter p.mask) := by
  intro i hi
  rw [Array.set_val_eq, eq]
  by_cases same : i = f.header.priority
  · subst i
    exact List.getElem?_set_self (by simpa using hi)
  have other : (f.maskAfter p.mask).getD i [] = p.mask.getD i [] :=
    step_other_priority .switch p f same
  rw [List.getElem?_set_ne (Ne.symm same), inp.mask i hi]
  simp only [Pfc.eligible, other]

private theorem silent (inp : Input port parent header p f)
    (children : Children) (no : wake p f = none) :
    Issued p f children (.Ok ()) port.cursor children := by
  have limit : p.cursor ≤ maxWord := by
    rw [← inp.cursor]
    exact U64.le_max port.cursor
  have ok := Nat.not_lt_of_ge limit
  simp [Issued, step, Step.failure, restartPairs, requests, no, issue, ok, inp.cursor]

private theorem waking (inp : Input port parent header p f)
    (children : Children) (space : children.val.length < Usize.max)
    (id : PayloadId) (hit : wake p f = some id.val) :
    ∃ status next out, RustTime.scalar.switch.ChildEmission.emit
      ⟨parent.target, .TxReady, id, parent.key.time_ns⟩ parent.target port.cursor parent children =
        ok (status, next, out) ∧ Issued p f children status next out := by
  obtain ⟨status, next, out, run, result⟩ := append_ready parent f id port.cursor children inp.frame space
  refine ⟨status, next, out, run, ?_⟩
  have node : parent.target.val = f.node := congrArg DaysExecutor.Event.target inp.frame
  have small : port.cursor.val ≤ U64.max := by
    rw [U64.max_eq]
    exact U64.le_max port.cursor
  simp only [Issued, step, Step.failure, restartPairs, requests, hit, issue, Option.toList,
    List.map_cons, List.map_nil, List.filter_nil, List.append_nil, List.find?_nil, List.length_cons,
    List.length_nil, show maxWord = U64.max from U64.max_eq.symm, ← inp.cursor]
  split at result
  · rename_i full
    rw [ite_eq_left (by omega)]
    exact ⟨⟨_, node, result.1⟩, congrArg UScalar.val result.2.1, result.2.2⟩
  · obtain ⟨success, advance, one, write, value⟩ := result
    rw [ite_eq_right (by omega)]
    exact ⟨success, advance, [one], write, by simp [value]⟩

/-- Both roles assign the same controller bit and agree on the release edge.
The queue-zero record has the same interpretation for either role. -/
theorem apply_refines (inp : Input port parent header p f) :
    ∃ edit, pfc.apply port.controllers port.paused port.queue_id parent header = ok edit ∧
      RecordView edit.record (step .switch p f).record ∧
      edit.released = released p f ∧ Mask edit.paused (f.maskAfter p.mask) := by
  have key : EventProof.key parent.key = f.event.key := congrArg DaysExecutor.Event.key inp.frame
  have node : parent.target.val = f.node := congrArg DaysExecutor.Event.target inp.frame
  have control : parent.key.origin_node.val = f.controller :=
    congrArg DaysExecutor.EventKey.originNode key
  obtain ⟨after, assign, value⟩ := assign_refines p f port.controllers.deref parent.key.origin_node
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using inp.before) control inp.strict
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val, ← inp.action] using inp.room)
  have record : RecordView
      ⟨parent.key, parent.target, port.queue_id, header.controlled_link, parent.key.origin_node,
        header.priority, if f.header.pause then .Pause else .Resume, port.controllers, after⟩
      (step .switch p f).record :=
    ⟨key, node, inp.queue, inp.link, control, inp.priority, rfl, inp.before, value⟩
  have old : port.controllers.is_empty = ok (Pfc.eligible p.mask f.header.priority) :=
    empty_iff _ _ inp.before
  let free := Pfc.eligible (f.maskAfter p.mask) f.header.priority
  have new : after.is_empty = ok free := empty_iff _ _ value
  have release : (if Pfc.eligible p.mask f.header.priority then ok false else ok free) =
      ok (released p f) := by
    unfold released
    cases Pfc.eligible p.mask f.header.priority <;> rfl
  let i := core.convert.num.FromUsizeU8.from header.priority
  have at_slot : i.val = f.header.priority :=
    (core.convert.num.FromUsizeU8.from_val_eq _).trans inp.priority
  have index : port.paused.index_usize i = ok (!Pfc.eligible p.mask f.header.priority) := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, at_slot, inp.mask _ inp.bound]

  have slot : core.convert.num.FromUsizeU8.from header.priority = i := rfl
  have bit : decide (¬free = true) = !Pfc.eligible (f.maskAfter p.mask) f.header.priority := by
    change decide (¬free = true) = !free
    cases free <;> rfl
  simp only [pfc.apply, inp.action, assign, bind_ok, old, new, release, lift, slot,
    Array.index_mut_usize, index, bind_tc_ok, bit]
  cases h : f.header.pause <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at record ⊢ <;>
    refine ⟨_, rfl, record, rfl, ?_⟩ <;> exact set_gate inp i at_slot

/-- The shipped switch control step terminates on the supplied owner and
packet views. No assumption says which controller releases the port, which
waiter wins, or whether the origin cursor has room for another child. -/
theorem receive_refines {T : Type} {lookup : ClassRead T} {ctx : T} {q : pfc.Waiting}
    (inp : Input port parent header p f) (view : QueueView lookup ctx q p.waiting)
    (children : Children) (space : children.val.length < Usize.max) :
    ∃ actual out, pfc.Port.receive lookup port parent header q ctx children = ok (.Ok actual, out) ∧
      Output p f q children actual out := by
  obtain ⟨edit, runEdit, record, release, gates⟩ := apply_refines inp
  have consumed : parent.payload.val = f.payload := congrArg DaysExecutor.Event.payload inp.frame
  have idle : core.option.Option.is_none port.in_service = p.busy.isNone := by
    rw [← inp.busy]
    simp [core.option.Option.is_none]
  obtain ⟨hit, reads, selected, first, cached⟩ :=
    waiting_refines view gates parent.target
  have quiet (no : wake p f = none) (n : Usize) (cost : q.order.isSome → n.val = 0) :
      Output p f q children ⟨_, parent.payload, p.ready, port.cursor, n, .Ok ()⟩ children :=
    ⟨record, consumed, by simp [step, no], cost, silent inp children no⟩
  simp only [pfc.Port.receive, runEdit, bind_ok, release, idle, inp.ready]
  by_cases go : (released p f && p.busy.isNone && !p.ready) = true
  · have ⟨⟨last, available⟩, clear⟩ : (released p f ∧ p.busy.isNone) ∧ p.ready = false := by
      simpa using go
    simp only [last, available, clear, Bool.false_eq_true, ↓reduceIte, selected,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have chosen : hit.map (fun a => a.2.val) = wake p f := by
      have payload := congrArg (Option.map Prod.snd) first
      simpa [wake, go, Option.map_map, Function.comp_def] using payload
    cases hit with
    | none =>
      refine ⟨_, _, rfl, ?_⟩
      simpa only [clear] using quiet chosen.symm reads cached
    | some pair =>
      rcases pair with ⟨pos, id⟩
      have wakeup : wake p f = some id.val := chosen.symm
      obtain ⟨status, next, out, run, issued⟩ := waking inp children space id wakeup
      simp only [run, bind_ok, uncurry]
      exact ⟨_, _, rfl, record, consumed, by simp [step, wakeup], cached, issued⟩
  · have no : wake p f = none := by simp [wake, go]
    have done := quiet no 0#usize (fun _ => rfl)
    cases h : released p f <;> cases b : p.busy.isNone <;> cases r : p.ready <;>
      simp only [h, b, r, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at go done ⊢ <;>
      first | contradiction | exact ⟨_, _, rfl, done⟩

variable {q : pfc.Waiting} {children out : Children} {actual : pfc.Step}

/-- Applying the record's single membership edit to the observed pre-state
gives exactly the post-state in that record, including repeated frames. -/
theorem RecordView.controller_edit {actual : PfcControlTransitionRecord}
    (row : RecordView actual (step .switch p f).record)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·)) (id : NodeId) :
    id ∈ actual.after_controllers.val ↔
      if id = actual.controller then actual.action = .Pause
      else id ∈ actual.before_controllers.val := by
  have mem (v : alloc.vec.Vec NodeId) :
      id.val ∈ v.val.map (·.val) ↔ id ∈ v.val := by
    simp [List.mem_map, ← UScalar.eq_equiv]
  rw [← mem, ← mem, row.after, row.before]
  simp only [UScalar.eq_equiv id, row.controller, row.action]
  change id.val ∈ (step .switch p f).port.mask.getD f.header.priority [] ↔
    if id.val = f.controller then
      (if f.header.pause then PfcControlAction.Pause else .Resume) = .Pause
    else id.val ∈ p.mask.getD f.header.priority []
  rw [step_controller_mem .switch p f _ (strict.imp Nat.ne_of_lt)]
  cases f.header.pause <;> simp

theorem Output.controller_edit (output : Output p f q children actual out)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·)) (id : NodeId) :
    id ∈ actual.record.after_controllers.val ↔
      if id = actual.record.controller then actual.record.action = .Pause
      else id ∈ actual.record.before_controllers.val :=
  output.record.controller_edit strict id

/-- The only failure on these inputs is an attempted wake at the maximum cursor. -/
theorem Output.success_iff (output : Output p f q children actual out)
    (bound : p.cursor ≤ maxWord) :
    actual.emission = .Ok () ↔ p.cursor < maxWord ∨ wake p f = none := by
  have status : actual.emission = .Ok () ↔ (step .switch p f).failure = none := by
    have issued := output.emitted
    unfold Issued at issued
    cases fail : (step .switch p f).failure with
    | none =>
      simp only [fail] at issued
      simp [issued.1]
    | some err =>
      cases err with
      | tick _ => simp [fail] at issued
      | origin =>
        simp only [fail] at issued
        obtain ⟨_, _, eq⟩ := issued.1
        simp [eq]
  rw [status, failure_none_iff]
  cases wakeup : wake p f <;>
    simp [step, restartPairs, requests, issue, wakeup]
  omega

end PfcControl.Switch
