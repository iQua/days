import Proof.Dispatch.SwitchEnds
import Proof.Dispatch.SwitchLanes

/-! # A pause or resume frame arrives at a switch

The frame changes the controller set of one class of the output port that it names. A pause
frame at a FIFO port also builds the class order, if the port has none. A resume frame that
releases the class wakes an idle transmitter for the first packet whose class is open. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (result)
open HostArm (Commands firstClear)
open scoped HostArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

abbrev portOps :=
  scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global

/-! ## The landing -/

open Classical in
/-- The change of the frame's class and the controller sets after it. -/
noncomputable def commanded (a : Raw) (header : image.PfcHeader) (sets : Paused) : Option (scalar.pfc.Change × Paused) :=
  if is : ∃ r : scalar.pfc.Change × Paused, Commands a header sets r.1 r.2 then some is.choose else none

theorem commanded_of {a : Raw} {header : image.PfcHeader} {sets sets' : Paused} {change : scalar.pfc.Change}
    (is : Commands a header sets change sets') : commanded a header sets = some (change, sets') := by
  have some' : ∃ r : scalar.pfc.Change × Paused, Commands a header sets r.1 r.2 := ⟨(change, sets'), is⟩
  rw [commanded, dite_eq_left some']
  obtain ⟨one, two⟩ := some'.choose_spec.once is
  exact congrArg some (Prod.ext one two)

/-- **The class order after the frame.** The first pause frame at a FIFO port builds it. -/
def ordered (pause : Bool) (kind : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q))
    (net : image.SimulationImage) (old : Option Order) (seen : List Seen) : Option Order :=
  match pause, kind, old with
  | true, .Fifo, none => indexed net seen
  | _, _, _ => old

/-- **What a pause or resume frame does at a switch.** `none` if the packet is no such frame,
    or if the port is no PFC port of the link that the frame names. -/
noncomputable def pauses (content : Nat → Nat → Option Content) : Landings (Role H)
  | .host, _, _, _ => none
  | .switch, input, a, seq =>
    let p := input.privateState
    match content a.payload.val a.target.val, p.rest.queues with
    | some (_, packet), [q] =>
      match packet.kind, pfcOf q.pfc with
      | .Pfc header, some control =>
        if q.egress_link = some header.controlled_link then
          (commanded a header control.paused_by_controller).map fun r =>
            let next := if r.1.released = true ∧ input.committedService = [] ∧ p.wake = false
              then (firstClear p.rest.net r.1.paused input.serviceQueue p.waiting).map tokenOf else none
            rung { p.rest with
                queues := [{ q with pfc := withPfc q.pfc { control with paused_by_controller := r.2 } }]
                order := ordered header.pause q.scheduler p.rest.net p.rest.order p.waiting }
              (p.wake || next.isSome) next a seq
        else none
      | _, _ => none
    | _, _ => none

/-! ## The operations of the shipped port -/

theorem reads_class (x : Rust) : Classes (scalar.pfc.reception.prepare.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
    portOps) x x := fun _ => rfl

theorem builds_class (x : Rust) : Classes (scalar.pfc.reception.ensure.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
    portOps) x x := fun _ => rfl

theorem port_located {x : Rust} {slot n : Usize} {s : image.SwitchState} {q : image.SwitchQueueState} {node : event.NodeId}
    {link : event.LinkId} (at' : x.switch_states.val[slot.val]? = some s) (one : s.queues.val = [q])
    (run : scalar.pfc.reception.locate portOps x slot node link = ok (.Ok n)) : n.val = 0 ∧ q.egress_link = some link := by
  unfold scalar.pfc.reception.locate at run
  rw [scalar.pfc.reception.locate_loop.eq_def] at run
  obtain ⟨i, count, run⟩ := bound run
  have len : ∀ {i}, portOps.count x slot = ok i → i.val = 1 := by
    intro i count
    change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.count x slot = _ at count
    unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.count at count
    obtain ⟨s', look, count⟩ := bound count
    have look := looked look
    rw [at'] at look
    obtain rfl := Option.some.inj look
    rw [← same count]; simp [one]
  have more : 0#usize < i := by rw [UScalar.lt_equiv, len count]; simp
  rw [ite_eq_left more] at run
  obtain ⟨o, ask, run⟩ := bound run
  have port : o = q.egress_link := by
    change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.link x slot 0#usize = _ at ask
    unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.link at ask
    obtain ⟨s', look, ask⟩ := bound ask
    have look := looked look
    rw [at'] at look
    obtain rfl := Option.some.inj look
    obtain ⟨q', look, ask⟩ := bound ask
    have look := looked look
    rw [one] at look
    obtain rfl : q = q' := by simpa using look
    exact (same ask).symm
  subst port
  have past : ∀ {j : Usize}, 0#usize + 1#usize = ok j →
      scalar.pfc.reception.locate_loop portOps x slot node link j ≠ ok (.Ok n) := by
    intro j step run
    have eq : j.val = 1 := by
      have := UScalar.add_equiv 0#usize 1#usize
      rw [step] at this; simpa using this.2.1
    rw [scalar.pfc.reception.locate_loop.eq_def] at run
    obtain ⟨i', count', run⟩ := bound run
    have stop : ¬j < i' := by rw [UScalar.lt_equiv, len count', eq]; omega
    rw [ite_eq_right stop] at run
    simp at run
  cases which : q.egress_link with
  | none =>
    rw [which] at run
    obtain ⟨j, step, run⟩ := bound run
    exact absurd run (past step)
  | some l =>
    rw [which] at run
    dsimp only at run
    split at run
    · rename_i eq
      cases same run
      exact ⟨rfl, by rw [eq]⟩
    · obtain ⟨j, step, run⟩ := bound run
      exact absurd run (past step)

/-- Whether a port serves in the order of arrival. -/
def firstCome : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q) → Bool
  | .Fifo => true
  | _ => false

theorem pfc_state_is (q : image.SwitchQueueState) : image.SwitchQueueState.pfc_state q = ok (pfcOf q.pfc) := by
  exact pfc_read (HPCC := true) nofun

theorem port_read {x : Rust} {slot n : Usize} {s : image.SwitchState} {q : image.SwitchQueueState} {out}
    (at' : x.switch_states.val[slot.val]? = some s) (one : s.queues.val = [q]) (zero : n.val = 0)
    (run : portOps.read x slot n = ok out) :
    ∃ left right, alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (left, right) ∧
      out = ⟨(pfcOf q.pfc).map (·.paused_by_controller), q.in_service, q.tx_ready_pending, s.next_origin_seq,
        firstCome q.scheduler, (left, right)⟩ := by
  change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read x slot n = _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read at run
  obtain ⟨s', look, run⟩ := bound run
  have look := looked look
  rw [at'] at look
  obtain rfl := Option.some.inj look
  obtain ⟨q', look, run⟩ := bound run
  have look := looked look
  rw [one, zero] at look
  obtain rfl : q = q' := by simpa using look
  obtain ⟨o, control, run⟩ := bound run
  have which : o = pfcOf q.pfc := by
    exact (same ((pfc_state_is q).symm.trans control)).symm
  subst which
  cases h : pfcOf q.pfc <;> cases k : q.scheduler <;> simp only [h, k] at run <;> obtain ⟨⟨left, right⟩, cut, run⟩ := bound run <;>
    exact ⟨left, right, cut, (same run).symm⟩

theorem port_written {x : Rust} {slot n : Usize} {s : image.SwitchState} {q : image.SwitchQueueState} {out back}
    {control : image.PfcQueueState}
    (at' : x.switch_states.val[slot.val]? = some s) (one : s.queues.val = [q]) (zero : n.val = 0)
    (pfc : pfcOf q.pfc = some control) (run : portOps.write x slot n = ok (out, back)) :
    out.sets = some control.paused_by_controller ∧ ∀ sets ready cursor, ∃ states queues,
      back ⟨some sets, ready, cursor⟩ = { x with switch_states := states } ∧
      states.val = x.switch_states.val.set slot.val { s with queues := queues, next_origin_seq := cursor } ∧
      queues.val = [{ q with pfc := withPfc q.pfc { control with paused_by_controller := sets }, tx_ready_pending := ready }] := by
  change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write x slot n = _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write at run
  obtain ⟨⟨s', put⟩, lend, run⟩ := bound run
  obtain ⟨look, puts⟩ := taken lend
  rw [at'] at look
  obtain rfl := Option.some.inj look
  try simp only [uncurry] at run
  obtain ⟨⟨q', put'⟩, lend', run⟩ := bound run
  obtain ⟨look', puts'⟩ := taken lend'
  rw [one, zero] at look'
  obtain rfl : q = q' := by simpa using look'
  try simp only [uncurry] at run
  obtain ⟨⟨o, back'⟩, lend'', run⟩ := bound run
  obtain ⟨which, gives⟩ := pfc_lent (HPCC := true) nofun pfc lend''
  subst which
  try simp only [uncurry] at run
  cases same run
  refine ⟨rfl, fun sets ready cursor => ⟨_, _, rfl, puts _, ?_⟩⟩
  rw [puts', one, zero]
  simp only [gives]
  rfl

/-- The search for a packet to wake for, and the wake-up. -/
theorem port_decided {x : Rust} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) {slot n : Usize}
    {s : image.SwitchState} {q : image.SwitchQueueState} {control : image.PfcQueueState} {node : image.NodeDescriptor}
    {a : Raw} {header : image.PfcHeader} {blank out : Children} {step : scalar.pfc.Step} {cursor : Nat}
    (at' : x.switch_states.val[slot.val]? = some s) (one : s.queues.val = [q]) (pfc : pfcOf q.pfc = some control)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) = (q.queue.contents.map (·.val)).map some)
    (lined : Lined x.image (orderAt x.switch_pfc_orders slot.val) cursor (seenOf x q.queue.contents))
    (run : scalar.pfc.reception.prepare portOps x slot node a header blank = ok (.Ok (n, step), out)) :
    n.val = 0 ∧ q.egress_link = some header.controlled_link ∧ step.terminal = a.payload ∧
      ∃ change old row bits, control.paused_by_controller.val[header.priority.val]? = some old ∧
        setOps.members old = ok row ∧ scalar.pfc.reception.mask setOps control.paused_by_controller = ok bits ∧
        scalar.pfc.apply row bits 0#u64 a header = ok change ∧ step.record = change.record ∧ (step.emission = .Ok () → ∃ next : Option event.PayloadId,
        next.map (·.val) = (if change.released = true ∧ q.in_service = none ∧ q.tx_ready_pending = false
          then firstClear x.image change.paused (q.queue.contents.map UScalar.val) (seenOf x q.queue.contents) else none) ∧
        step.ready = (q.tx_ready_pending || next.isSome) ∧
        scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq blank = ok (.Ok (), step.cursor, out)) := by
  unfold scalar.pfc.reception.prepare at run
  obtain ⟨r, find, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok m =>
  obtain ⟨zero, link⟩ := port_located at' one find
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨port, read, run⟩ := bound run
  obtain ⟨left, right, cut, rfl⟩ := port_read at' one zero read
  rw [pfc] at run
  simp only [lift, bind_ok, scalar.pfc.reception.controlled, Option.map_some, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨before, snap, run⟩ := bound run
  unfold scalar.pfc.reception.snapshot at snap
  obtain ⟨old, slot', snap⟩ := bound snap
  obtain ⟨row, list, snap⟩ := bound snap
  obtain ⟨bits, mask, snap⟩ := bound snap
  cases same snap
  have small : (core.convert.num.FromUsizeU8.from header.priority).val = header.priority.val := by simp
  have old' : control.paused_by_controller.val[header.priority.val]? = some old := by
    rw [Array.index_usize, Array.getElem?_Usize_eq, small] at slot'
    cases h : control.paused_by_controller.val[header.priority.val]? <;> simp [h] at slot'; rw [slot']
  obtain ⟨order, ask, run⟩ := bound run
  have which : order = none ∨ order = orderAt x.switch_pfc_orders slot.val := by
    unfold scalar.pfc.reception.wake_order at ask
    split at ask
    · exact .inl (same ask).symm
    · exact .inr (order_read zero ask)
  obtain ⟨waiting, load, run⟩ := bound run
  obtain ⟨⟨r2, out2⟩, receive, run⟩ := bound run
  cases r2 with
  | Err e => simp [uncurry] at run
  | Ok step' =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  have eq := same run
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
  have id' : UScalar.cast .U64 m = 0#u64 := UScalar.eq_of_val_eq (by simp [zero])
  unfold scalar.pfc.Port.receive at receive
  obtain ⟨change, apply, receive⟩ := bound receive
  try simp only [id'] at apply
  refine ⟨zero, link, ?_⟩
  by_cases go : change.released = true ∧ q.in_service = none ∧ q.tx_ready_pending = false
  · obtain ⟨released, idle, calm⟩ := go
    simp only [released, idle, calm, core.option.Option.is_none, Option.isNone_none, ite_true, Bool.false_eq_true, ite_false] at receive
    obtain ⟨r3, search, receive⟩ := bound receive
    cases r3 with
    | Err e => simp at receive
    | Ok pair =>
    obtain ⟨hit, reads⟩ := pair
    have found := first_clear (reads_class x) store cut named lined which load search
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at receive
    cases hit with
    | none =>
      cases same receive
      exact ⟨rfl, change, old, row, bits, old', list, mask, apply, rfl, fun _ =>
        ⟨none, by simp [released, idle, calm, ← found], by simp [calm], rfl⟩⟩
    | some hit =>
      obtain ⟨pos, id⟩ := hit
      try simp only [uncurry] at receive
      obtain ⟨⟨r4, last, out3⟩, emit, receive⟩ := bound receive
      cases same receive
      refine ⟨rfl, change, old, row, bits, old', list, mask, apply, rfl, fun good => ?_⟩
      dsimp only at good
      subst good
      exact ⟨some id, by simp [released, idle, calm, ← found], by simp, emit⟩
  · have quiet : step' = ⟨change.record, a.payload, q.tx_ready_pending, s.next_origin_seq, 0#usize, .Ok ()⟩ ∧ out2 = blank := by
      cases released : change.released <;> cases idle : q.in_service <;> cases calm : q.tx_ready_pending <;>
        simp [released, idle, calm, core.option.Option.is_none] at go receive ⊢ <;>
        exact ⟨receive.1.symm, receive.2.symm⟩
    obtain ⟨rfl, rfl⟩ := quiet
    exact ⟨rfl, change, old, row, bits, old', list, mask, apply, rfl, fun _ => ⟨none, by rw [ite_eq_right go]; rfl, by simp, rfl⟩⟩

/-- `commit` tells a pause frame from a resume frame. -/
theorem committed {a : Raw} {header : image.PfcHeader} {row : alloc.vec.Vec event.NodeId} {bits : Array Bool 8#usize}
    {change : scalar.pfc.Change} {old new : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global} {held : Bool}
    (apply : scalar.pfc.apply row bits 0#u64 a header = ok change)
    (commit : scalar.pfc.commit setOps old change.record = ok (held, new)) :
    held = header.pause ∧ change.record.priority = header.priority := by
  have action : change.record.action = (if header.pause = true then .Pause else .Resume) ∧
      change.record.priority = header.priority := by
    unfold scalar.pfc.apply at apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨⟨_, _⟩, _, apply⟩ := bound apply
    try simp only [uncurry] at apply
    split at apply <;> rename_i h <;> cases same apply <;> simp [h]
  refine ⟨?_, action.2⟩
  unfold scalar.pfc.commit at commit
  rw [action.1] at commit
  cases h : header.pause <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at commit <;>
    obtain ⟨⟨_, _⟩, one, commit⟩ := bound commit <;> obtain ⟨_, _, one⟩ := bound one <;> cases same one <;>
    obtain ⟨_, _, commit⟩ := bound commit <;> obtain ⟨_, _, commit⟩ := bound commit <;> exact (Prod.mk.inj (same commit)).1.symm

/-- **`ensure` after a pause frame**: the class order that `ordered` says, for this port only. -/
theorem port_ensured {z w : Rust} (store : StoreProof.StoreInv StoreProof.payloadOf z.packets) {slot n reads : Usize}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (at' : z.switch_states.val[slot.val]? = some s) (one : s.queues.val = [q]) (zero : n.val = 0)
    (pfc : (pfcOf q.pfc).isSome) (run : scalar.pfc.reception.ensure portOps z slot n = ok (.Ok reads, w)) :
    ∃ t, w = { z with switch_pfc_orders := t } ∧ ∀ i, orderAt t i = if i = slot.val
      then ordered true q.scheduler z.image (orderAt z.switch_pfc_orders slot.val) (seenOf z q.queue.contents)
      else orderAt z.switch_pfc_orders i := by
  unfold scalar.pfc.reception.ensure at run
  obtain ⟨port, read, run⟩ := bound run
  obtain ⟨left, right, cut, rfl⟩ := port_read at' one zero read
  try simp only [uncurry] at run
  obtain ⟨old, ask, run⟩ := bound run
  obtain rfl := order_read zero ask
  obtain ⟨need, ask', run⟩ := bound run
  have needs : need = (firstCome q.scheduler && (orderAt z.switch_pfc_orders slot.val).isNone) := by
    cases h : pfcOf q.pfc with
    | none => simp [h] at pfc
    | some _ =>
      cases k : firstCome q.scheduler <;> cases o : orderAt z.switch_pfc_orders slot.val <;>
        simp [h, k, o, scalar.pfc.order.needed, core.option.Option.is_some] at ask' ⊢ <;> exact ask'
  cases need with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    refine ⟨_, rfl, fun i => ?_⟩
    have keeps : ordered true q.scheduler z.image (orderAt z.switch_pfc_orders slot.val) (seenOf z q.queue.contents) =
        orderAt z.switch_pfc_orders slot.val := by
      cases k : q.scheduler <;> cases o : orderAt z.switch_pfc_orders slot.val <;> simp [k, o, firstCome] at needs <;> rfl
    rw [keeps]; split
    · rename_i eq; rw [eq]
    · rfl
  | true =>
    simp only [ite_true] at run
    obtain ⟨empty, fresh, run⟩ := bound run
    obtain ⟨r, build, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok o =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨total, _, run⟩ := bound run
    obtain ⟨w', install, run⟩ := bound run
    cases same run
    obtain ⟨t, rfl, order⟩ := order_installed zero install
    refine ⟨t, rfl, fun i => ?_⟩
    have makes : ordered true q.scheduler z.image (orderAt z.switch_pfc_orders slot.val) (seenOf z q.queue.contents) =
        some o := by
      have := built (builds_class z) store (sliced cut).1 fresh build
      cases k : q.scheduler <;> cases old : orderAt z.switch_pfc_orders slot.val <;> simp [k, old, firstCome] at needs <;> exact this
    rw [makes, order i]

theorem port_noted {x y : Rust} {node : image.NodeDescriptor} {slot n reads : Usize} (run : portOps.note x node slot n reads = ok y) :
    x = y := by
  change scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note x node slot n reads = _ at run
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note at run
  obtain ⟨probe, note, run⟩ := bound run
  cases same note
  obtain ⟨_, _, run⟩ := bound run
  exact same run

/-- The class order after the frame agrees with the queue, which the frame does not change. -/
theorem ordered_lined {x : Rust} {ids : List event.PayloadId} {old : Option Order} {cursor : Nat} {later : U64} {pause : Bool}
    {kind : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q)}
    (named : (seenOf x ids).map (fun x => x.map fun y => y.2.id.val) = (ids.map (·.val)).map some)
    (lined : Lined x.image old cursor (seenOf x ids)) (le : cursor ≤ later.val) :
    Lined x.image (ordered pause kind x.image old (seenOf x ids)) later.val (seenOf x ids) := by
  have keep : Lined x.image old later.val (seenOf x ids) := by
    refine ⟨lined.flows, fun o mem => ?_⟩
    obtain ⟨es, c, eq, rows, names⟩ := lined.table o mem
    exact ⟨es, later, rfl, ⟨rows.valid.advance later (eq ▸ le), rows.read⟩, names⟩
  unfold ordered
  split
  · cases is : indexed x.image (seenOf x ids) with
    | none => exact ⟨lined.flows, fun o mem => by cases mem⟩
    | some o => exact indexed_lined later named lined is
  · exact keep

/-- The packet that a resume frame wakes for is one that waits. -/
theorem clear_waits {net : image.SimulationImage} {bits : Array Bool 8#usize} {queue : List Nat} {seen : List Seen} {p : Nat}
    (is : firstClear net bits queue seen = some p) : p ∈ queue := by
  obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp is
  exact (List.of_mem_zip (List.mem_of_find?_eq_some found)).1

/-- The end of a frame keeps the saved sizes of the packets that stay. -/
theorem finished_lengths {x y : Rust} {receipt : scalar.pfc.reception.Receipt}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.pfc.reception.Receipt.finish scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink
      receipt x = ok (.Ok (), y)) :
    ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p := by
  obtain ⟨_, trace, ran⟩ := HostArm.ended_in run
  exact SwitchArrive.retired_lengths (x := { x with mechanism_transitions := trace }) store ran

/-- **A pause or resume frame at a switch**, on the shipped handler. `stays` says that the
    facts about a port do not read its controller sets, and that only a FIFO port gets a
    class order. -/
theorem paused_took {SPRAY : Bool} {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {good : Kept → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    (stays : ∀ (rest : Kept) q (control : RustTime.image.PfcQueueState) sets order, good rest → rest.queues = [q] →
      pfcOf q.pfc = some control → order = rest.order ∨ q.scheduler = .Fifo →
      good { rest with queues := [{ q with pfc := withPfc q.pfc { control with paused_by_controller := sets } }], order := order })
    {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {R : Row Kept}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {header : RustTime.image.PfcHeader}
    {blank out : Children} (real : Real (hostStorage fix.sent) x) (ordinary : Routing.adaptive x.image = false)
    (faces : Facing SPRAY x.image good fix x a node.state_slot.val R e) (is : e.descriptor.kind = .Pfc header)
    (run : scalar.switch.TransitionState.switch_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent good x y ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq
      blank out ∧ pauses fix.content .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq
        = some l := by
  by_contra no
  unfold scalar.switch.TransitionState.switch_pfc_remote_arrival at run
  obtain ⟨r, home, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok p =>
  obtain ⟨slot, s⟩ := p
  obtain ⟨slotV, atState⟩ : slot.val = node.state_slot.val ∧ x.switch_states.val[slot.val]? = some s := by
    unfold scalar.TransitionState.switch_slot_and_state scalar.TransitionState.local_state_slot
      scalar.state_slot at home
    simp only [real.whole, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at home
    split at home
    swap
    · cases same home
    obtain ⟨state, read, home⟩ := bound home
    cases same home
    exact ⟨by simp, looked read⟩
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp (real.one ordinary s (List.mem_of_getElem? atState))
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  -- The row of the switch.
  rw [slotV] at atState
  have R1 : R = row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image node.state_slot.val s :=
    Option.some.inj (faces.old.symm.trans (row_at (sentBits := fix.sent) (hosts := HostArm.hosts fix.sent) atState))
  have busyR : R.busy = q.in_service.map (·.val) := by rw [R1]; simp only [row, one]; rfl
  have wakeR : R.wake = q.tx_ready_pending := by rw [R1]; simp only [row, one, Row.wake, portRow, List.map_cons, List.head?_cons, Option.any_some]
  have orderR : R.rest.order = orderAt x.switch_pfc_orders node.state_slot.val := by rw [R1]; rfl
  have queuesR : R.rest.queues = [erase q] := by rw [R1]; simp only [row, one]; rfl
  have netR : R.rest.net = x.image := by rw [R1]; rfl
  have cursorR : R.cursor = s.next_origin_seq.val := by rw [R1]; rfl
  -- The decision.
  unfold scalar.pfc.reception.switch at run
  obtain ⟨⟨r, out1⟩, decide', run⟩ := bound run
  cases r with
  | Err e => simp [uncurry] at run
  | Ok p =>
  obtain ⟨n, step⟩ := p
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, lift] at run
  obtain ⟨⟨port, back⟩, lend, run⟩ := bound run
  cases pfc : pfcOf q.pfc with
  | none =>
    unfold scalar.pfc.reception.prepare at decide'
    obtain ⟨r, find, decide'⟩ := bound decide'
    cases r with
    | Err e => simp at decide'
    | Ok m =>
    obtain ⟨zero, _⟩ := port_located (slotV ▸ atState) one find
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at decide'
    obtain ⟨port, read, decide'⟩ := bound decide'
    obtain ⟨left, right, _, rfl⟩ := port_read (slotV ▸ atState) one zero read
    rw [pfc] at decide'
    simp [lift, scalar.pfc.reception.controlled, core.option.Option.ok_or] at decide'
  | some control =>
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (faces.lines.controls _ queuesR)
  have flat : waitingPackets q = q.queue.contents := no_high_pause mix pfc
  have queueR : R.queue = q.queue.contents.map (·.val) := by rw [← flat, R1]; simp only [row, one]; rfl
  have seenR : seenOf x q.queue.contents = seenIn x R.queue := by
    rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have names : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some := by
    rw [seenR, ← queueR]
    have c := faces.named
    unfold Named at c
    rw [Row.wire, Row.committed_one _ (switch_layout real ordinary faces.old), show seenIn x (_ ++ _) = seenIn x _ ++ seenIn x _ from List.map_append, List.map_append, List.map_append] at c
    exact (List.append_inj c (by simp [seenIn])).1
  have lined : Lined x.image (orderAt x.switch_pfc_orders slot.val) R.cursor (seenOf x q.queue.contents) := by
    have := faces.lines.classes (erase q) control queuesR (by simp only [erase, pfcOf_unrecorded]; exact pfc)
    rwa [netR, orderR, ← seenR, ← slotV] at this
  obtain ⟨zero, link, terminal, change, old, row1, bits, old', list, mask, apply, record, wakes⟩ :=
    port_decided real.store (slotV ▸ atState) one pfc names lined decide'
  obtain ⟨sets', puts⟩ := port_written (slotV ▸ atState) one zero pfc lend
  try simp only [uncurry] at run
  rw [sets'] at run
  try simp only at run
  obtain ⟨⟨t, back2⟩, pick, run⟩ := bound run
  try simp only [uncurry] at run
  obtain ⟨⟨held, t1⟩, commit, run⟩ := bound run
  try simp only [uncurry] at run
  have small : (core.convert.num.FromUsizeU8.from header.priority).val = header.priority.val := by simp
  have prior : step.record.priority = header.priority := by
    rw [record]
    unfold scalar.pfc.apply at apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨_, _, apply⟩ := bound apply
    obtain ⟨⟨_, _⟩, _, apply⟩ := bound apply
    try simp only [uncurry] at apply
    split at apply <;> cases same apply <;> rfl
  rw [prior] at pick
  unfold Array.index_mut_usize at pick
  obtain ⟨t', again, pick⟩ := bound pick
  cases same pick
  obtain rfl : t = old := by
    rw [Array.index_usize, Array.getElem?_Usize_eq, small, old'] at again
    exact (same again).symm
  rw [record] at commit
  obtain ⟨which, _⟩ := committed apply commit
  let sets1 : Paused := control.paused_by_controller.set (core.convert.num.FromUsizeU8.from header.priority) t1
  have commands : Commands a header control.paused_by_controller change sets1 :=
    ⟨t, row1, bits, held, t1, old', list, mask, apply, commit, by simp [sets1, small]⟩
  obtain ⟨states, queues, stored, statesV, queuesV⟩ := puts sets1 step.ready step.cursor
  rw [stored] at run
  -- From the port to the end of the packet.
  have close : ∀ (w : Rust), w = { x with switch_states := states, switch_pfc_orders := w.switch_pfc_orders } →
      (∀ i, orderAt w.switch_pfc_orders i = if i = node.state_slot.val then
        ordered header.pause q.scheduler x.image (orderAt x.switch_pfc_orders node.state_slot.val) (seenOf x q.queue.contents)
        else orderAt x.switch_pfc_orders i) →
      scalar.pfc.reception.Receipt.finish portOps.SinkInst ⟨step.record, step.terminal, step.emission⟩ w =
        ok (.Ok (), y) → out1 = out → False := by
    rintro w whole orders finish rfl
    have storeW : StoreProof.StoreInv StoreProof.payloadOf w.packets := by rw [whole]; exact real.store
    obtain ⟨good, trace, ps, eqY, store1, ends⟩ := HostArm.finished storeW finish
    have lengths := finished_lengths storeW finish
    obtain ⟨next, chosen, ready, sends⟩ := wakes good
    let port1 : Option RustTime.image.SwitchLinkControl := withPfc q.pfc { control with paused_by_controller := sets1 }
    have control1 : unrecorded port1 = withPfc (unrecorded q.pfc) { control with paused_by_controller := sets1 } := by
      simp only [port1]
      rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, pfcOf] at pfc <;> first | rfl | cases pfc
    have records : recordsOf port1 = recordsOf q.pfc := by
      simp only [port1]
      rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, pfcOf] at pfc <;> first | rfl | cases pfc
    have mix1 : SwitchArm.Compatible port1 := compatible_withPfc mix pfc _
    have stay : port1.isSome = q.pfc.isSome := by
      simp only [port1]
      rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, pfcOf] at pfc <;> first | rfl | cases pfc
    have packetsW : packets w = packets x := by rw [whole]
    have order' : orderAt y.switch_pfc_orders node.state_slot.val =
        ordered header.pause q.scheduler x.image R.rest.order (seenIn x R.queue) := by
      rw [eqY, ← seenR, orderR]
      exact (orders _).trans (ite_eq_left rfl)
    have later : R.cursor ≤ step.cursor.val := by rw [cursorR, (HostArm.token_sent sends).1]; omega
    obtain ⟨N, touched⟩ := ended (image := image) (course := course) (fits := fits) (y := y) (next := next) (wake := step.ready)
      (control := port1) rfl faces real.single ordinary atState one (by rw [eqY, whole]; exact slotV ▸ statesV) rfl queuesV rfl records
      (optionsOf_withPfc pfc _) (high_withPfc pfc _) (tuningOf_withPfc pfc _ rfl rfl) mix1
      (fun id is => by
        subst is
        rw [Option.map_some] at chosen
        split at chosen
        · rw [queueR]; exact clear_waits chosen.symm
        · cases chosen)
      stay
      (by rw [eqY, whole]) (fun i ne => by rw [eqY]; exact (orders i).trans (ite_eq_right ne))
      (by rw [eqY, whole]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [eqY]; exact store1) (by rw [← show w.packets = x.packets by rw [whole]]; exact lengths) (by rw [← packetsW, ← terminal]; exact ends) sends
      ⟨_, by rw [is]; rfl⟩ (by rw [eqY, whole]; rfl)
      (by
        have := stays R.rest (erase q) control sets1 (orderAt y.switch_pfc_orders node.state_slot.val) faces.good queuesR
          (by simp only [erase, pfcOf_unrecorded]; exact pfc) (by
            rw [order']
            cases k : q.scheduler with
            | Fifo => exact .inr k
            | _ => left; cases header.pause <;> rfl)
        rw [control1]; exact this)
      (by
        intro q' control' is pfc'
        change Lined R.rest.net _ _ _
        rw [order', netR, ← seenR]
        exact ordered_lined names (by rw [orderR, ← slotV]; exact lined) later)
    refine no ⟨N, _, _, touched, ?_⟩
    have content : fix.content a.payload.val a.target.val = some (e.sourceTime, e.descriptor) := faces.sent
    have token : next = if change.released = true ∧ R.busy.toList = [] ∧ q.tx_ready_pending = false
        then (firstClear x.image change.paused R.queue (seenIn x R.queue)).map tokenOf else none := by
      have := congrArg (Option.map tokenOf) chosen
      rw [Option.map_map, show tokenOf ∘ UScalar.val = id from funext token_val, Option.map_id, id_eq, seenR, ← queueR] at this
      rw [this, busyR]
      cases q.in_service <;> cases change.released <;> cases q.tx_ready_pending <;> rfl
    have bare : pfcOf (unrecorded q.pfc) = some control := by rw [pfcOf_unrecorded]; exact pfc
    simp only [pauses, content, switch_decode (switch_layout real ordinary faces.old), queuesR, is, erase, bare, link, ite_true, commanded_of commands]
    have waiting : R.queue.map (fun p => ((hostStorage fix.sent).table x p).map Resident.seen) = seenIn x R.queue := rfl
    simp only [waiting, wakeR, order', netR, rung]
    rw [control1]
    refine congrArg some ?_
    beta_reduce
    by_cases go : change.released = true ∧ R.busy.toList = [] ∧ q.tx_ready_pending = false
    · rw [ite_eq_left go] at token
      rw [ready, token, ite_eq_left go]
    · rw [ite_eq_right go] at token
      rw [ready, token, ite_eq_right go]
  cases held with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨w, note, run⟩ := bound run
    obtain ⟨⟨r, z⟩, finish, run⟩ := bound run
    cases same run
    obtain rfl := port_noted note
    refine close _ rfl (fun i => ?_) finish rfl
    rw [← which]
    change orderAt x.switch_pfc_orders i = _
    split
    · rename_i eq; rw [eq]; rfl
    · rfl
  | true =>
    simp only [ite_true] at run
    obtain ⟨⟨r, w⟩, ensure, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok reads =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨w1, note, run⟩ := bound run
    obtain ⟨⟨r, z⟩, finish, run⟩ := bound run
    cases same run
    obtain rfl := port_noted note
    have inside : slot.val < x.switch_states.val.length := (List.getElem?_eq_some_iff.mp (slotV ▸ atState)).1
    obtain ⟨t2, rfl, orders⟩ := port_ensured (z := { x with switch_states := states }) real.store
      (by change states.val[slot.val]? = _; rw [statesV, List.getElem?_set_self inside]) queuesV zero
      (by
        rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, pfcOf] at pfc <;> first | rfl | cases pfc) ensure
    refine close _ rfl (fun i => ?_) finish rfl
    rw [← which, ← slotV]
    exact orders i

end DispatchProof.SwitchReady
