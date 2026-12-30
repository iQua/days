import Proof.Dispatch.Model
import Proof.Dispatch.Library
import Proof.Dispatch.Choices
import Proof.PacketStore.Shipped2

/-! # What the switch completion's callees do to the real `TransitionState`

Each lemma inverts one successful call of the extracted arm
(`executor/src/scalar/switch.rs`, `switch_tx_complete`). -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime

abbrev Rust := scalar.TransitionState

theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- Recording changes only the four observation fields. -/
def Recorded (x y : Rust) : Prop :=
  ∃ summary observed departures mechanism, y = { x with
    summary := summary, observed_packets := observed, departures := departures
    mechanism_transitions := mechanism }

theorem Recorded.refl (x : Rust) : Recorded x x := ⟨_, _, _, _, rfl⟩

theorem Recorded.trans {x y z : Rust} (a : Recorded x y) (b : Recorded y z) : Recorded x z := by
  obtain ⟨_, _, _, _, rfl⟩ := a
  obtain ⟨_, _, _, _, rfl⟩ := b
  exact ⟨_, _, _, _, rfl⟩

abbrev sink := scalar.TransitionState.Insts.Days_executorScalarRecordSink

/-- The scheduler's row, of which this says nothing. All else stays. -/
def Rowed (x y : Rust) : Prop := ∃ mechanism, y = { x with mechanism_transitions := mechanism }

theorem Rowed.refl (x : Rust) : Rowed x x := ⟨_, rfl⟩

theorem Rowed.trans {x y z : Rust} (a : Rowed x y) (b : Rowed y z) : Rowed x z := by
  obtain ⟨_, rfl⟩ := a
  obtain ⟨_, rfl⟩ := b
  exact ⟨_, rfl⟩

theorem Rowed.recorded {x y : Rust} (h : Rowed x y) : Recorded x y := by
  obtain ⟨_, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩

theorem completed {x y : Rust} {node : event.NodeId} {key : event.EventKey}
    {packet : image.PacketDescriptor} {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.TransitionState.observe_scheduler_completion x node key packet = ok (status, y)) :
    Rowed x y := by
  unfold scalar.TransitionState.observe_scheduler_completion at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue val =>
  cases val with
  | none => cases same run; exact .refl x
  | some t =>
  obtain ⟨at', slot, link⟩ := t
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue state =>
  dsimp only at run
  obtain ⟨queue, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  case' isTrue =>
    obtain ⟨_, _, run⟩ := bound run
    split at run
    case' isFalse =>
      obtain ⟨_, _, run⟩ := bound run
      split at run
      case isFalse => cases same run; exact .refl x
  all_goals
    generalize queue.scheduler = kind at run
    cases kind with
    | Fifo =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue row => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | StaticPriority priorities =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue row => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | WeightedFairQueue wfq =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue link =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue row => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | DeficitRoundRobin state => cases same run; exact .refl x
    | WeightedRoundRobin state => cases same run; exact .refl x

theorem enqueued {x y : Rust} {node : event.NodeId} {key : event.EventKey}
    {packet : image.PacketDescriptor} {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.TransitionState.observe_scheduler_enqueue x node key packet = ok (status, y)) :
    Rowed x y := by
  unfold scalar.TransitionState.observe_scheduler_enqueue at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue val =>
  cases val with
  | none => cases same run; exact .refl x
  | some t =>
  obtain ⟨at', slot, link⟩ := t
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨cf, _, run⟩ := bound run
  cases cf with
  | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
  | Continue state =>
  dsimp only at run
  obtain ⟨queue, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  case' isTrue =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf
    case Break => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
    dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    split at run
    case' isFalse =>
      obtain ⟨_, _, run⟩ := bound run
      split at run
      case isFalse => cases same run; exact .refl x
      obtain ⟨_, _, run⟩ := bound run
  all_goals
    generalize queue.scheduler = kind at run
    cases kind with
    | Fifo =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | StaticPriority priorities =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | WeightedFairQueue wfq =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨cf, _, run⟩ := bound run
      cases cf with
      | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
      | Continue _ =>
      obtain ⟨_, _, run⟩ := bound run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
        | Continue _ =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
        | Continue _ =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
        | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
        | Continue _ =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl x
        | Continue _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨_, rfl⟩
    | DeficitRoundRobin state => cases same run; exact .refl x
    | WeightedRoundRobin state => cases same run; exact .refl x

theorem observed_packets {x y : Rust} {packet : image.PacketDescriptor}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.observe sink x packet = ok (status, y)) : ∃ m, y = { x with observed_packets := m } := by
  unfold scalar.record.observe at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  have lens : ∀ v, ∃ m, back v = { x with observed_packets := m } := by
    intro v
    simp only [
      scalar.TransitionState.Insts.Days_executorScalarRecordSink.retained] at read
    obtain ⟨⟨_, _⟩, _, read⟩ := bound read
    cases same read
    exact ⟨_, rfl⟩
  cases o with
  | none =>
    obtain ⟨m, eq⟩ := lens none
    obtain ⟨_, add, run⟩ := bound run
    cases same run
    simp only [
      scalar.TransitionState.Insts.Days_executorScalarRecordSink.retain] at add
    obtain ⟨⟨_, _⟩, _, add⟩ := bound add
    cases same add
    rw [eq]
    exact ⟨_, rfl⟩
  | some old =>
    obtain ⟨⟨_, _⟩, _, run⟩ := bound run
    cases same run; exact lens _

theorem observed {x y : Rust} {packet : image.PacketDescriptor}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.observe sink x packet = ok (status, y)) : Recorded x y := by
  obtain ⟨_, rfl⟩ := observed_packets run
  exact ⟨_, _, _, _, rfl⟩

theorem departure {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {key : event.EventKey} {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.departure sink x node packet key = ok (status, y)) : Recorded x y := by
  unfold scalar.record.departure at run
  obtain ⟨full, _, run⟩ := bound run
  split at run
  case' isTrue =>
    obtain ⟨⟨_, z⟩, first, run⟩ := bound run
    have saved := observed first
    obtain ⟨cf, _, run⟩ := bound run
    cases cf
    case Break => obtain ⟨_, _, run⟩ := bound run; cases same run; exact saved
    dsimp only at run
  case' isFalse => have saved := Recorded.refl x
  all_goals
    obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
    have lens : ∀ v, Recorded x (back v) := by
      intro v; cases same read; exact saved.trans ⟨_, _, _, _, rfl⟩
    obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Break e =>
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact lens _
    | Continue _ =>
      dsimp only at run
      first
      | cases same run; exact lens _
      | obtain ⟨⟨r', w⟩, last, run⟩ := bound run
        have tail : Recorded (back { totals with departed_packets := i, departed_bytes := j }) w := by
          unfold scalar.record.departed at last
          obtain ⟨u, push, last⟩ := bound last
          refine Recorded.trans ?_ (completed last).recorded
          simp only [
            scalar.TransitionState.Insts.Days_executorScalarRecordSink.departed] at push
          obtain ⟨_, _, push⟩ := bound push
          cases same push; exact ⟨_, _, _, _, rfl⟩
        refine (lens _).trans (tail.trans ?_)
        obtain ⟨cf, _, run⟩ := bound run
        cases cf with
        | Continue _ => cases same run; exact .refl _
        | Break e => obtain ⟨_, _, run⟩ := bound run; cases same run; exact .refl _

/-- The wake's emission: nothing, or one event at the stored cursor. -/
theorem emitted {parent : event.Event} {next : Option event.PayloadId} {cursor last : U64}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Wake next) parent cursor before =
      ok (.Ok (), last, out)) :
    (next.isSome = true → cursor.val < U64.max) ∧
      last.val = cursor.val + (if next.isSome then 1 else 0) ∧
      out.val = before.val ++ (if next.isSome then
        [(Host.wake { parent with payload := next.getD parent.payload } cursor).event] else []) := by
  cases next with
  | none =>
    simp [scalar.pfc.egress.Suffix.emit] at run
    obtain ⟨rfl, rfl⟩ := run
    simp
  | some payload =>
    let proposal := (Host.wake { parent with payload := payload } cursor).event
    have send := PfcControl.Switch.emit_eq parent proposal cursor before
    simp only [scalar.pfc.egress.Suffix.emit] at run
    change scalar.switch.ChildEmission.emit _ _ _ _ _ = _ at send
    simp only [proposal, Host.wake] at send
    rw [send] at run
    by_cases full : cursor.val = U64.max
    · rw [EventProof.overflow _ _ _ _ full] at run; simp at run
    have room : cursor.val < U64.max := by scalar_tac
    obtain ⟨n, ph, inc, _, phase, step⟩ := EventProof.emit_exact parent proposal cursor before room
    have ready : ph = 2#u16 := by
      refine UScalar.eq_of_val_eq (phase.trans ?_); rfl
    subst ready
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨ch, sent, grown⟩ := step
        simp only [proposal, Host.wake] at sent
        rw [sent] at run
        cases same run
        exact ⟨fun _ => room, by simpa using inc, by simpa [EventProof.stamped, proposal, Host.wake] using grown⟩
      · simp only [proposal, Host.wake] at step; rw [step] at run; simp at run
    · simp only [proposal, Host.wake] at step; rw [step] at run; simp at run

abbrev idle (SPRAY : Bool) := scalar.switch.TransitionState.switch_tx_complete.closure.Insts.CoreOpsFunctionFnOnceTupleResultTupleExecutionError SPRAY

/-- A port that completes held the parent's packet. It releases it, counts it
    and keeps at most one pending wake. -/
theorem port {SPRAY : Bool} {parent : event.Event} {next busy left token : Option event.PayloadId}
    {pending held : Bool} {departed count : U64}
    (run : scalar.pfc.egress.complete (idle SPRAY) parent next busy pending departed () =
      ok (.Ok token, left, held, count)) :
    busy = some parent.payload ∧ token = (if pending then none else next) ∧ left = none ∧
      held = (pending || next.isSome) ∧ count.val = departed.val + 1 := by
  unfold scalar.pfc.egress.complete at run
  cases busy with
  | none => simp at run
  | some id =>
  dsimp only at run
  split at run
  · rename_i eq
    subst eq
    simp only [scalar.switch.TransitionState.switch_tx_complete.closure.Insts.CoreOpsFunctionFnOnceTupleResultTupleExecutionError.call_once,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at run
    have add := U64.checked_add_bv_spec departed 1#u64
    cases sum : U64.checked_add departed 1#u64 with
    | none => rw [sum] at run; cases pending <;> cases next <;>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some n =>
      rw [sum] at run add
      cases pending <;> cases next <;>
        simp [core.option.Option.ok_or] at run <;>
        (obtain ⟨rfl, rfl, rfl, rfl⟩ := run; simpa using add.2.1)
  · simp at run

/-- **A call that drops the path choice of a packet that is no longer stored** keeps the
    paths of the stored packets and writes the choices only. -/
theorem dropped {z w : Rust} {payload : event.PayloadId} {o : Option scalar.ResidentPacket}
    (look : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy z.packets payload = ok o)
    (gone : core.option.Option.is_none o = true)
    (drop : scalar.TransitionState.drop_spray_choice z payload = ok w) :
    (StoreProof.StoreInv StoreProof.payloadOf z.packets → KeepsPaths z w) ∧
      ∃ choices, w = { z with spray := choices } := by
  refine ⟨fun inv => dropped_choice drop ?_, ?_⟩
  · rw [StoreProof.store_get _ _ _ StoreProof.reads _ inv] at look
    rw [same look]
    cases o with
    | none => rfl
    | some _ => simp [core.option.Option.is_none] at gone
  unfold scalar.TransitionState.drop_spray_choice at drop
  obtain ⟨full, _, drop⟩ := bound drop
  cases kind : z.spray with
  | none => simp only [kind] at drop; cases same drop; exact ⟨_, rfl⟩
  | some runtime =>
  simp only [kind] at drop
  obtain ⟨⟨o, ps⟩, _, drop⟩ := bound drop
  cases o with
  | none => cases same drop; exact ⟨_, rfl⟩
  | some entry =>
  cases full with
  | true => obtain ⟨v, _, drop⟩ := bound drop; cases same drop; exact ⟨_, rfl⟩
  | false => cases same drop; exact ⟨_, rfl⟩

/-- Finishing may also drop the packet's path choice, when the run sprays, but only if
    the packet is no longer stored. -/
theorem finish_mode {SPRAY : Bool} {x y : Rust} {node : event.NodeId} {payload : event.PayloadId}
    {packet : image.PacketDescriptor}
    (run : scalar.TransitionState.finish_transmission_mode SPRAY x node payload =
      ok (.Ok packet, y)) :
    ∃ z, scalar.TransitionState.finish_transmission x node payload = ok (.Ok packet, z) ∧
      (StoreProof.StoreInv StoreProof.payloadOf z.packets → KeepsPaths z y) ∧
      ∃ choices, y = { z with spray := choices } := by
  unfold scalar.TransitionState.finish_transmission_mode at run
  obtain ⟨⟨r, z⟩, finish, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packet' =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases SPRAY with
  | false => cases same run; exact ⟨_, finish, fun _ => .of rfl rfl, _, rfl⟩
  | true =>
  obtain ⟨o, look, run⟩ := bound (m := packet_store.PacketStore.get _ _ _ _) run
  cases gone : core.option.Option.is_none o with
  | false => simp only [gone] at run; cases same run; exact ⟨_, finish, fun _ => .of rfl rfl, _, rfl⟩
  | true =>
  simp only [gone, ite_true] at run
  obtain ⟨w, drop, run⟩ := bound run
  cases same run
  exact ⟨z, finish, dropped look gone drop⟩

/-- What the arm runs after the discipline's own step, on the queue `queue`
    as that step left it. The extracted arm repeats this text per discipline;
    `arm_split` checks each copy against it. -/
def rest (SPRAY : Bool) (x : Rust) (probe : scalar.PfcServiceProbe) (slot : Usize)
    (state : image.SwitchState) (putState : image.SwitchState → alloc.vec.Vec image.SwitchState)
    (queue : image.SwitchQueueState)
    (putQueue : image.SwitchQueueState → alloc.vec.Vec image.SwitchQueueState)
    (node : event.NodeId) (packet : image.PacketDescriptor) (parent : event.Event)
    (next : Option event.PayloadId) (children : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event) := do
  let (r2, o, b, i) ←
    scalar.pfc.egress.complete
      (idle SPRAY)
      parent next queue.in_service queue.tx_ready_pending
      state.departed_packets ()
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let v :=
      putQueue
        { queue with in_service := o, tx_ready_pending := b }
    let v1 :=
      putState { state with queues := v, departed_packets := i }
    let (r3, y) ←
      scalar.record.departure
        scalar.TransitionState.Insts.Days_executorScalarRecordSink
        { x with switch_states := v1, pfc_service_probe := probe }
        node packet parent.key
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (ss, putLast) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          image.SwitchState) y.switch_states slot
      let (r4, i1, children1) ←
        scalar.pfc.egress.Suffix.emit (scalar.pfc.egress.Suffix.Wake
          val2) parent ss.next_origin_seq children
      let v2 := putLast { ss with next_origin_seq := i1 }
      ok (r4, { y with switch_states := v2 }, children1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
      ok (r4, y, children)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame scalar.ExecutionError) residual
    let v :=
      putQueue
        { queue with in_service := o, tx_ready_pending := b }
    let v1 :=
      putState { state with queues := v, departed_packets := i }
    ok (r3, { x with switch_states := v1, pfc_service_probe := probe },
      children)

/-- One queue after a completion: the wire is free, and a wake is pending if
    one was or if the port may serve next. -/
def freed (queue : image.SwitchQueueState) (next : Option event.PayloadId) : image.SwitchQueueState :=
  { queue with in_service := none, tx_ready_pending := queue.tx_ready_pending || next.isSome }

theorem rest_effect {SPRAY : Bool} {x y : Rust} {probe : scalar.PfcServiceProbe} {slot : Usize}
    {state : image.SwitchState} {putState : image.SwitchState → alloc.vec.Vec image.SwitchState}
    {queue : image.SwitchQueueState}
    {putQueue : image.SwitchQueueState → alloc.vec.Vec image.SwitchQueueState}
    {node : event.NodeId} {packet : image.PacketDescriptor} {parent : event.Event}
    {next : Option event.PayloadId} {before out : alloc.vec.Vec event.Event}
    (run : rest SPRAY x probe slot state putState queue putQueue node packet parent next before =
      ok (.Ok (), y, out)) :
    queue.in_service = some parent.payload ∧
    ∃ (count last : U64) (z : Rust) (stored : image.SwitchState)
      (put : image.SwitchState → alloc.vec.Vec image.SwitchState),
      count.val = state.departed_packets.val + 1 ∧
      scalar.record.departure sink { x with
        switch_states := putState { state with
          queues := putQueue (freed queue next), departed_packets := count }
        pfc_service_probe := probe } node packet parent.key = ok (.Ok (), z) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState)
        z.switch_states slot = ok (stored, put) ∧
      scalar.pfc.egress.Suffix.emit (.Wake (if queue.tx_ready_pending then none else next)) parent
        stored.next_origin_seq before = ok (.Ok (), last, out) ∧
      y = { z with switch_states := put { stored with next_origin_seq := last } } := by
  unfold rest at run
  obtain ⟨⟨r, left, held, count⟩, step, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok token =>
  obtain ⟨busy, shape, rfl, rfl, counted⟩ := port step
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, z⟩, record, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨stored, put⟩, look, run⟩ := bound run
  obtain ⟨⟨r, last, ch⟩, send, run⟩ := bound run
  cases same run
  exact ⟨busy, count, last, z, stored, put, counted, record, look, shape ▸ send, rfl⟩

/-- The scheduler after the discipline's completion step. Only WFQ has one. -/
def Advanced (queue : image.SwitchQueueState) (packet : image.PacketDescriptor) (now rate : U64)
    (node : event.NodeId) (after : image.SwitchQueueState) : Prop :=
  match queue.scheduler with
  | .WeightedFairQueue wfq => ∃ wfq', scalar.wfq.complete
      scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint
      Library.tagOps wfq packet now rate node = ok (.Ok (), wfq') ∧
      after = { queue with scheduler := .WeightedFairQueue wfq' }
  | _ => after = queue

/-- The discipline's completion step writes the scheduler only. -/
theorem advanced_control {q q' : image.SwitchQueueState} {packet : image.PacketDescriptor} {now rate : U64}
    {node : event.NodeId} (step : Advanced q packet now rate node q') : q'.pfc = q.pfc := by
  unfold Advanced at step
  split at step
  · obtain ⟨_, _, rfl⟩ := step; rfl
  · rw [step]

/-- **The shipped arm, taken apart.** A successful `switch_tx_complete`
    finishes the transmission, reads its decision, advances the discipline
    and runs `rest`. -/
theorem arm_split {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.switch.TransitionState.switch_tx_complete SPRAY x node parent before =
      ok (.Ok (), y, out)) :
    ∃ packet x' c state putState queue putQueue queue',
      scalar.TransitionState.finish_transmission_mode SPRAY x node.id parent.payload =
        ok (.Ok packet, x') ∧
      scalar.switch.TransitionState.switch_completion x' node parent.payload = ok (.Ok c) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState)
        x'.switch_states c.state_slot = ok (state, putState) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState)
        state.queues c.queue_slot = ok (queue, putQueue) ∧
      Advanced queue packet parent.key.time_ns c.rate_bps node.id queue' ∧
      rest SPRAY x' x'.pfc_service_probe c.state_slot state putState queue' putQueue node.id packet parent
        c.next before = ok (.Ok (), y, out) := by
  unfold scalar.switch.TransitionState.switch_tx_complete at run
  obtain ⟨⟨r, x'⟩, finish, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packet =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨r, decide, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok c =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨probe, noted, run⟩ := bound run
  cases same noted
  obtain ⟨⟨state, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨⟨link, kind, capacity, policy, control, waiting, busy, wake⟩, putQueue⟩, readQueue, run⟩ :=
    bound run
  cases kind with
  | WeightedFairQueue wfq =>
    change (scalar.wfq.complete
      scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint Library.tagOps wfq
      packet parent.key.time_ns c.rate_bps node.id >>= _) = _ at run
    obtain ⟨⟨r, wfq'⟩, step, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    exact ⟨packet, x', c, state, putState, _, putQueue, _, finish, decide, readState, readQueue,
      ⟨wfq', step, rfl⟩, run⟩
  | Fifo => exact ⟨packet, x', c, state, putState, _, putQueue, _, finish, decide, readState,
      readQueue, rfl, run⟩
  | StaticPriority _ => exact ⟨packet, x', c, state, putState, _, putQueue, _, finish, decide,
      readState, readQueue, rfl, run⟩
  | DeficitRoundRobin _ => exact ⟨packet, x', c, state, putState, _, putQueue, _, finish, decide,
      readState, readQueue, rfl, run⟩
  | WeightedRoundRobin _ => exact ⟨packet, x', c, state, putState, _, putQueue, _, finish, decide,
      readState, readQueue, rfl, run⟩

theorem looked {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) :
    v.val[i.val]? = some a := by
  by_cases h : i.val < v.val.length
  · rw [StoreProof.vindex v i h] at run
    cases same run
    exact List.getElem?_eq_getElem h
  · simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
      alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_none (Nat.not_lt.mp h)] at run

/-- The rate of the link behind a port, as `TransitionState::link` finds it. -/
def rateOf (net : image.SimulationImage) (link : Option event.LinkId) : U64 :=
  match link with
  | none => 0#u64
  | some id => match (scalar.indexed_lookup
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
      (alloc.vec.Vec.deref net.links) id id).match with
    | .ok (some found) => found.rate_bps
    | _ => 0#u64

theorem linked {x : Rust} {id : event.LinkId} {found : image.LinkDescriptor}
    (run : scalar.TransitionState.link x id = ok (.Ok found)) :
    rateOf x.image (some id) = found.rate_bps := by
  unfold scalar.TransitionState.link at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some d =>
    simp only [core.option.Option.ok_or] at run
    cases same run
    simp only [rateOf, look, Result.match.ok]

/-- The decision on a queue with a pause monitor. -/
def paused (x : Rust) (node : image.NodeDescriptor) (state_slot queue_slot : Usize)
    (queue : image.SwitchQueueState) (rate : U64) (pfc : image.PfcQueueState) :
    Result (core.result.Result scalar.switch.SwitchCompletion scalar.ExecutionError) := do
  let r1 ←
    scalar.switch.TransitionState.pfc_first_eligible x node
      state_slot queue_slot queue pfc
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (first, reads) := val
    let next ←
      core.option.Option.map
        scalar.switch.TransitionState.switch_completion.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizePayloadIdPayloadId
        first ()
    ok (core.result.Result.Ok
      { state_slot, queue_slot, rate_bps := rate, next, reads })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      scalar.switch.SwitchCompletion (core.convert.FromSame
      scalar.ExecutionError) residual

/-- The decision on a queue that needs credits. -/
def credited (x : Rust) (node : image.NodeDescriptor) (state_slot queue_slot : Usize)
    (queue : image.SwitchQueueState) (rate : U64) (credit : image.CreditQueueState) :
    Result (core.result.Result scalar.switch.SwitchCompletion scalar.ExecutionError) := do
  let r1 ←
    scalar.switch.TransitionState.switch_credit_next_eligible x
      node queue credit
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok
      { state_slot, queue_slot, rate_bps := rate, next := val, reads := 0#usize })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      scalar.switch.SwitchCompletion (core.convert.FromSame
      scalar.ExecutionError) residual

/-- The decision on a queue without a pause monitor or credits. -/
def head (state_slot queue_slot : Usize) (queue : image.SwitchQueueState) (rate : U64) :
    Result (core.result.Result scalar.switch.SwitchCompletion scalar.ExecutionError) := do
  let o ← alloc.collections.vec_deque.VecDeque.front queue.queue
  let next ←
    core.option.OptionShared0T.copied
      event.PayloadId.Insts.CoreMarkerCopy o
  ok (core.result.Result.Ok
    { state_slot, queue_slot, rate_bps := rate, next, reads := 0#usize })

/-- The high FIFO is served before the ordinary discipline. -/
def high : Option image.SwitchLinkControl → List event.PayloadId
  | some (.Trim port) => port.high.contents
  | some (.Sack port) => (port.trim.map (·.high.contents)).getD []
  | _ => []

def waitingPackets (q : image.SwitchQueueState) : List event.PayloadId :=
  high q.pfc ++ q.queue.contents

def highFirst (state_slot queue_slot : Usize) (q : image.SwitchQueueState) (rate : U64)
    (port : trim.TrimQueueState) :
    Result (core.result.Result scalar.switch.SwitchCompletion scalar.ExecutionError) := do
  let o ← trim.next_high port
  match o with
  | none => head state_slot queue_slot q rate
  | some _ => ok (.Ok { state_slot, queue_slot, rate_bps := rate, next := o, reads := 0#usize })

/-- The control part of `switch_completion`. The extracted function repeats
    this text per discipline; `decided` checks each copy against it. -/
def choice (x : Rust) (node : image.NodeDescriptor) (state_slot queue_slot : Usize)
    (queue : image.SwitchQueueState) (rate : U64) :
    Result (core.result.Result scalar.switch.SwitchCompletion scalar.ExecutionError) :=
  match queue.pfc with
  | none => head state_slot queue_slot queue rate
  | some slc =>
    match slc with
    | image.SwitchLinkControl.Pfc pfc => paused x node state_slot queue_slot queue rate pfc
    | image.SwitchLinkControl.Credit credit => credited x node state_slot queue_slot queue rate credit
    | image.SwitchLinkControl.Int _ => head state_slot queue_slot queue rate
    | image.SwitchLinkControl.PfcInt both => paused x node state_slot queue_slot queue rate both.pfc
    | image.SwitchLinkControl.CreditInt both =>
      credited x node state_slot queue_slot queue rate both.credit
    | image.SwitchLinkControl.Trim port => highFirst state_slot queue_slot queue rate port
    | image.SwitchLinkControl.Sack port =>
      match port.pfc with
      | none =>
        match port.trim with
        | none => head state_slot queue_slot queue rate
        | some t => highFirst state_slot queue_slot queue rate t
      | some pfc => paused x node state_slot queue_slot queue rate pfc

/-- The pause monitor of a queue. HPCC's telemetry may stand beside it. -/
def pfcOf : Option image.SwitchLinkControl → Option image.PfcQueueState
  | some (.Pfc pfc) => some pfc
  | some (.PfcInt both) => some both.pfc
  | some (.Sack port) => port.pfc
  | _ => none

/-- The credits of a queue. HPCC's telemetry may stand beside them. -/
def creditOf : Option image.SwitchLinkControl → Option image.CreditQueueState
  | some (.Credit credit) => some credit
  | some (.CreditInt both) => some both.credit
  | _ => none

/-- What a decision at queue `q` answers under each control. -/
structure Answer (x : Rust) (node : image.NodeDescriptor) (q : image.SwitchQueueState)
    (c : scalar.switch.SwitchCompletion) : Prop where
  open_ : pfcOf q.pfc = none → creditOf q.pfc = none → c.next = (waitingPackets q).head?
  pfc : ∀ ctl, pfcOf q.pfc = some ctl → ∃ first reads,
    scalar.switch.TransitionState.pfc_first_eligible x node c.state_slot c.queue_slot q ctl =
      ok (.Ok (first, reads)) ∧ c.next = first.map Prod.snd
  credit : ∀ ctl, creditOf q.pfc = some ctl →
    scalar.switch.TransitionState.switch_credit_next_eligible x node q ctl = ok (.Ok c.next)

section
variable {x : Rust} {node : image.NodeDescriptor} {at' slot : Usize}
  {q : image.SwitchQueueState} {rate : U64} {c : scalar.switch.SwitchCompletion}

theorem head_answer (run : head at' slot q rate = ok (.Ok c)) :
    c = ⟨at', slot, rate, q.queue.contents.head?, 0#usize⟩ := by
  simp only [head, alloc.collections.vec_deque.VecDeque.front, bind_ok] at run
  cases first : q.queue.contents.head? <;>
    simp only [first, core.option.OptionShared0T.copied, bind_ok] at run <;>
    cases same run <;> rfl

theorem paused_answer {pfc : image.PfcQueueState} (run : paused x node at' slot q rate pfc = ok (.Ok c)) :
    c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ ∃ first reads,
      scalar.switch.TransitionState.pfc_first_eligible x node at' slot q pfc =
        ok (.Ok (first, reads)) ∧ c.next = first.map Prod.snd := by
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok pair =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨first, reads⟩ := pair
  obtain ⟨next, mapped, run⟩ := bound run
  have named : next = first.map Prod.snd := by
    rcases first with _ | ⟨i, id⟩ <;> simp [core.option.Option.map,
      scalar.switch.TransitionState.switch_completion.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizePayloadIdPayloadId.call_once]
      at mapped <;> simp [mapped]
  cases same run
  exact ⟨rfl, rfl, rfl, first, reads, read, named⟩

theorem credited_answer {credit : image.CreditQueueState}
    (run : credited x node at' slot q rate credit = ok (.Ok c)) :
    c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧
      scalar.switch.TransitionState.switch_credit_next_eligible x node q credit = ok (.Ok c.next) := by
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok next =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases same run
  exact ⟨rfl, rfl, rfl, read⟩

theorem choice_answer (run : choice x node at' slot q rate = ok (.Ok c)) :
    c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ Answer x node q c := by
  have byHead : high q.pfc = [] → pfcOf q.pfc = none → creditOf q.pfc = none → head at' slot q rate = ok (.Ok c) →
      c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ Answer x node q c := by
    intro empty a b run
    rw [head_answer run]
    exact ⟨rfl, rfl, rfl, fun _ _ => by simp [waitingPackets, empty], by simp [a], by simp [b]⟩
  have byPfc : ∀ pfc, pfcOf q.pfc = some pfc → creditOf q.pfc = none →
      paused x node at' slot q rate pfc = ok (.Ok c) →
      c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ Answer x node q c := by
    intro pfc a b run
    obtain ⟨one, two, three, first, reads, read, next⟩ := paused_answer run
    refine ⟨one, two, three, by simp [a], ?_, by simp [b]⟩
    intro ctl eq
    cases a.symm.trans eq
    exact ⟨first, reads, by rw [one, two]; exact read, next⟩
  have byCredit : ∀ credit, creditOf q.pfc = some credit → pfcOf q.pfc = none →
      credited x node at' slot q rate credit = ok (.Ok c) →
      c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ Answer x node q c := by
    intro credit b a run
    obtain ⟨one, two, three, read⟩ := credited_answer run
    refine ⟨one, two, three, by simp [b], by simp [a], ?_⟩
    intro ctl eq
    cases b.symm.trans eq
    exact read
  have byTrim : ∀ port : trim.TrimQueueState, high q.pfc = port.high.contents → pfcOf q.pfc = none →
      creditOf q.pfc = none → highFirst at' slot q rate port = ok (.Ok c) →
      c.state_slot = at' ∧ c.queue_slot = slot ∧ c.rate_bps = rate ∧ Answer x node q c := by
    intro port rows pfc credit run
    unfold highFirst at run
    simp only [trim.next_high, alloc.collections.vec_deque.VecDeque.front, bind_ok] at run
    cases order : port.high.contents with
    | nil =>
      simp only [order, List.head?_nil, core.option.OptionShared0T.copied, bind_ok] at run
      exact byHead (rows.trans order) pfc credit run
    | cons id rest =>
      simp only [order, List.head?_cons, core.option.OptionShared0T.copied, bind_ok] at run
      cases same run
      exact ⟨rfl, rfl, rfl, fun _ _ => by simp [waitingPackets, rows, order],
        by simp [pfc], by simp [credit]⟩
  unfold choice at run
  cases control : q.pfc with
  | none => rw [control] at run; exact byHead (by rw [control]; rfl) (by rw [control]; rfl) (by rw [control]; rfl) run
  | some ctl =>
    rw [control] at run
    cases ctl with
    | Pfc pfc => exact byPfc pfc (by rw [control]; rfl) (by rw [control]; rfl) run
    | Credit credit => exact byCredit credit (by rw [control]; rfl) (by rw [control]; rfl) run
    | Int int => exact byHead (by rw [control]; rfl) (by rw [control]; rfl) (by rw [control]; rfl) run
    | PfcInt both => exact byPfc both.pfc (by rw [control]; rfl) (by rw [control]; rfl) run
    | CreditInt both => exact byCredit both.credit (by rw [control]; rfl) (by rw [control]; rfl) run
    | Trim port => exact byTrim port (by rw [control]; rfl) (by rw [control]; rfl) (by rw [control]; rfl) run
    | Sack port =>
      cases h : port.pfc with
      | some ctl =>
        simp only [h] at run
        exact byPfc ctl (by rw [control]; exact h) (by rw [control]; rfl) run
      | none =>
        have bare : pfcOf q.pfc = none := by rw [control]; exact h
        cases t : port.trim with
        | none =>
          simp only [h, t] at run
          exact byHead (by simp [control, high, t]) bare (by rw [control]; rfl) run
        | some state =>
          simp only [h, t] at run
          exact byTrim state (by simp [control, high, t]) bare (by rw [control]; rfl) run

end

/-- **The shipped decision, taken apart**, for every discipline and control. -/
theorem decided {x : Rust} {node : image.NodeDescriptor} {payload : event.PayloadId}
    {c : scalar.switch.SwitchCompletion} (whole : x.local_node = none)
    (run : scalar.switch.TransitionState.switch_completion x node payload = ok (.Ok c)) :
    c.state_slot.val = node.state_slot.val ∧
      ∃ s q, x.switch_states.val[c.state_slot.val]? = some s ∧
        s.queues.val[c.queue_slot.val]? = some q ∧
        (∀ wfq, q.scheduler = .WeightedFairQueue wfq → c.rate_bps = rateOf x.image q.egress_link) ∧
        Answer x node q c := by
  unfold scalar.switch.TransitionState.switch_completion at run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.switch_slot_and_state scalar.TransitionState.local_state_slot
    scalar.state_slot at look
  simp only [whole, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at look
  split at look
  swap
  · cases same look; simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨state, read, look⟩ := bound look
  cases same look
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  obtain ⟨slot, _, run⟩ := bound run
  split at run
  · obtain ⟨b, _, run⟩ := bound run
    split at run
    · cases same run
    · obtain ⟨_, _, run⟩ := bound run; cases same run
  obtain ⟨queue, readQueue, run⟩ := bound run
  have placed : ∃ rate, (∀ wfq, queue.scheduler = .WeightedFairQueue wfq →
      rate = rateOf x.image queue.egress_link) ∧
      choice x node (UScalar.cast .Usize node.state_slot) slot queue rate = ok (.Ok c) := by
    obtain ⟨link, kind, capacity, policy, control, waiting, busy, wake⟩ := queue
    cases kind with
    | WeightedFairQueue wfq =>
      cases link with
      | none => cases same run
      | some link =>
        change (scalar.TransitionState.link x link >>= _) = _ at run
        obtain ⟨r, found, run⟩ := bound run
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok val =>
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        exact ⟨val.rate_bps, fun _ _ => (linked found).symm, run⟩
    | Fifo => exact ⟨_, (by intro _ kind; cases kind), run⟩
    | StaticPriority _ => exact ⟨_, (by intro _ kind; cases kind), run⟩
    | DeficitRoundRobin _ => exact ⟨_, (by intro _ kind; cases kind), run⟩
    | WeightedRoundRobin _ => exact ⟨_, (by intro _ kind; cases kind), run⟩
  obtain ⟨rate, known, run⟩ := placed
  obtain ⟨atState, atQueue, atRate, answer⟩ := choice_answer run
  refine ⟨by rw [atState]; simp, state, queue, ?_, ?_, fun w kind => atRate.trans (known w kind), answer⟩
  · rw [atState]; exact looked read
  · rw [atQueue]; exact looked readQueue

end DispatchProof.Completion
