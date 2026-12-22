import Proof.Dispatch.Routed
import Proof.Dispatch.Split

/-! # Each arm is the call that the dispatcher of a Swift run makes

A run with Swift calls `dispatch_swift_selected` (`executor/src/scalar.rs`). It takes the
Swift packets of a host out first, and sends every other call to `dispatch_selected`. Two
calls get a second step: a pause frame and a credit return may let parked Swift pairs send
again, and a wake of the transmitter writes the departure time into the Swift packet that
leaves. `enters_swift` proves `Enters` for this dispatcher. The other theorems say which
handler runs, for each transition and each kind of packet. -/

namespace DispatchProof.Into

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm
open HostArm (packet_read)

variable {A Y : Type} {d : Driver A Rust Y} {HPCC SPRAY : Bool}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The dispatcher of a run with Swift. -/
def swiftly : Selected := scalar.TransitionState.dispatch_swift_selected

/-- Reading a triple and returning it again changes nothing. -/
private theorem pass3 {R C D : Type} {m : Result (R × C × D)} : (do let (r, x, out) ← m; ok (r, x, out)) = m := by
  cases m with
  | ret a => obtain ⟨r, x, out⟩ := a; simp
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | div => simp

/-- **`dispatch_into` clears the buffer and calls `dispatch_swift_selected`** in a run with Swift. -/
theorem enters_swift (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY true) :
    Enters d swiftly := fun x n h a old => by
  rw [ops]
  simp only [scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into, alloc.vec.Vec.clear, swiftly,
    bind_ok, ite_true]
  exact pass3

/-- **The handler of a transition for some of its calls.** `Routes` is this for all of them. -/
def RoutesFor (d : Driver A Rust Y) (arm : model.TransitionHandler)
    (step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event))
    (on : Rust → image.NodeDescriptor → event.Event → Prop) : Prop :=
  ∀ {x n a old y out}, on x n a → d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧ step x n a blank = ok (.Ok (), y, out)

/-! ## The calls that the common dispatcher takes -/

/-- The packet of the event is stored, and its kind satisfies `P`. -/
def Carries (P : image.PacketKind → Prop) (x : Rust) (a : event.Event) : Prop :=
  StoreProof.StoreInv StoreProof.payloadOf x.packets ∧ ∃ e, packets x a.payload.val = some e ∧ P e.descriptor.kind

/-- A packet that arrives at a host and that Swift leaves alone. -/
def Foreign : image.PacketKind → Prop
  | .SwiftData _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ | .Pfc _ | .CreditReturn _ => False
  | _ => True

/-- A timer packet that Swift leaves alone. -/
def Unclocked : image.PacketKind → Prop
  | .SwiftPacingTimer | .SwiftDrainTimer => False
  | _ => True

/-- **The calls that the Swift dispatcher sends to the common one** and leaves alone. -/
inductive Common (x : Rust) (n : image.NodeDescriptor) (a : event.Event) : Prop
  | switch (here : n.kind = .Switch)
  | source (due : a.kind = .PacketArrival)
  | done (due : a.kind = .TxComplete)
  | arrival (due : a.kind = .RemoteArrival) (carries : Carries Foreign x a)
  | timer (due : a.kind = .PacingTimer) (carries : Carries Unclocked x a)
  | timeout (due : a.kind = .RetransmissionTimeout) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
      (other : ∀ e, packets x a.payload.val = some e → e.descriptor.kind ≠ .SwiftPacingTimer)

/-- A stored packet is read. -/
theorem Carries.reads {P : image.PacketKind → Prop} {x : Rust} {a : event.Event} (carries : Carries P x a)
    {r : core.result.Result image.PacketDescriptor scalar.ExecutionError}
    (read : scalar.TransitionState.packet x a.payload = ok r) : (∃ e, r = .Err e) ∨ ∃ p, r = .Ok p ∧ P p.kind := by
  obtain ⟨store, e, stored, is⟩ := carries
  cases r with
  | Err e => exact .inl ⟨e, rfl⟩
  | Ok p =>
    obtain ⟨e', stored', rfl⟩ := packet_read store read
    obtain rfl := Option.some.inj (stored'.symm.trans stored)
    exact .inr ⟨_, rfl, is⟩

/-- The test of a timeout reads the kind of the stored packet. -/
theorem Carries.clocked {P : image.PacketKind → Prop} {x : Rust} {a : event.Event} (carries : Carries P x a) {b : Bool}
    (read : (do
      let o ← packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets a.payload
      core.option.Option.is_some_and
        scalar.TransitionState.dispatch_swift_selected.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ResidentPacketBool
        o ()) = ok b) : ∃ k, P k ∧ (b = true ↔ k = .SwiftPacingTimer) := by
  obtain ⟨store, e, stored, is⟩ := carries
  obtain ⟨o, got, read⟩ := bound read
  have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
    StoreProof.reads x.packets store a.payload
  have eq := same (get.symm.trans got)
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, eq] at stored
  cases o with
  | none => simp at stored
  | some r =>
    have desc : e.descriptor = r.descriptor := by
      simp only [Option.map_some, Option.some.injEq] at stored
      rw [← stored]; rfl
    refine ⟨r.descriptor.kind, desc ▸ is, ?_⟩
    simp only [core.option.Option.is_some_and,
      scalar.TransitionState.dispatch_swift_selected.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ResidentPacketBool.call_once]
      at read
    cases kind : r.descriptor.kind <;> rw [kind] at read <;> cases same read <;> simp

/-- A timer whose packet is gone, as with an acknowledged TCP segment, passes the same test. -/
theorem unclocked {x : Rust} {a : event.Event} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (other : ∀ e, packets x a.payload.val = some e → e.descriptor.kind ≠ .SwiftPacingTimer) {b : Bool}
    (read : (do
      let o ← packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets a.payload
      core.option.Option.is_some_and
        scalar.TransitionState.dispatch_swift_selected.closure.Insts.CoreOpsFunctionFnOnceTupleShared2ResidentPacketBool
        o ()) = ok b) : b = false := by
  cases stored : packets x a.payload.val with
  | some e =>
    obtain ⟨k, is, iff⟩ := Carries.clocked (P := (· ≠ .SwiftPacingTimer)) ⟨store, e, stored, other e stored⟩ read
    cases b with
    | true => exact absurd (iff.mp rfl) is
    | false => rfl
  | none =>
    obtain ⟨o, got, read⟩ := bound read
    have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
      StoreProof.reads x.packets store a.payload
    have eq := same (get.symm.trans got)
    simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, eq] at stored
    cases o with
    | none => exact (same read).symm
    | some r => simp at stored

/-- The dispatcher tests the kind of the node. -/
private theorem hosted (k : model.NodeKind) :
    ∃ b, model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq k .Host = ok b ∧ (b = true ↔ k = .Host) := by
  cases k <;> simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]

/-- **The Swift dispatcher leaves these calls to `dispatch_selected`.** -/
theorem common {x n h a blank y out} (is : Common x n a) (run : swiftly x n h a blank = ok (.Ok (), y, out)) :
    shipped false false x n h a blank = ok (.Ok (), y, out) := by
  unfold swiftly scalar.TransitionState.dispatch_swift_selected at run
  obtain ⟨b, test, iff⟩ := hosted n.kind
  rw [test, bind_ok] at run
  unfold shipped
  cases is with
  | switch here =>
    rw [ite_eq_right (fun yes => by rw [iff.mp yes] at here; cases here)] at run
    exact run
  | source due =>
    rw [due] at run
    split at run <;> exact run
  | done due =>
    rw [due] at run
    split at run <;> exact run
  | arrival due carries =>
    split at run
    case isFalse => exact run
    simp only [due] at run
    obtain ⟨r, read, run⟩ := bound run
    rcases carries.reads read with ⟨e, rfl⟩ | ⟨p, rfl, kind⟩
    · simp at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases is : p.kind <;> rw [is] at run kind <;> first | exact kind.elim | exact run
  | timer due carries =>
    split at run
    case isFalse => exact run
    simp only [due] at run
    obtain ⟨r, read, run⟩ := bound run
    rcases carries.reads read with ⟨e, rfl⟩ | ⟨p, rfl, kind⟩
    · simp at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases is : p.kind <;> rw [is] at run kind <;> first | exact kind.elim | exact run
  | timeout due store other =>
    split at run
    case isFalse => exact run
    simp only [due] at run
    obtain ⟨o, got, run⟩ := bound run
    obtain ⟨b, test, run⟩ := bound run
    obtain rfl := unclocked store other (b := b) (by rw [got, bind_ok]; exact test)
    exact run

/-- The driver of a run without Swift. -/
private def plain (d : Driver A Rust Y) : Driver A Rust Y :=
  { d with ops := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false false false }

/-- **A common call runs the handler of a run without Swift.** `without` is the route there. -/
theorem commonly {arm : model.TransitionHandler}
    {step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (enters : Enters d swiftly)
    (without : ∀ {d : Driver A Rust Y}, Enters d (shipped false false) → Routes d arm step) :
    RoutesFor d arm step Common := fun is run =>
  without (d := plain d) (Into.enters rfl) (old := alloc.vec.Vec.new _) (by
    rw [Into.enters (d := plain d) (HPCC := false) (SPRAY := false) rfl]
    exact common is (enters _ _ _ _ _ ▸ run))

/-- **On the common calls the driver of a Swift run has the routes of a run without Swift.** So each arm of such a
    run holds for these calls (`HandlesAt.part`). -/
theorem common_routes {arm : model.TransitionHandler}
    {step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (enters : Enters d swiftly)
    (without : ∀ {d : Driver A Rust Y}, Enters d (shipped false false) → Routes d arm step) :
    Routes (d.only Common) arm step := fun ran =>
  have ⟨is, ran⟩ := Driver.only_ran ran
  commonly enters without is ran

/-! ## The calls of the Swift handlers

Each theorem starts from a successful call of the driver, and from the packet of the event if
the dispatcher reads it. -/

section Swift

variable {arm : model.TransitionHandler} {x y : Rust} {n : image.NodeDescriptor} {a : event.Event}
  {old out : alloc.vec.Vec event.Event} {e : StoreSpec.Entry image.PacketDescriptor}

/-- The common dispatcher calls the handler of the arrivals. -/
private theorem arrival_call {blank r probe}
    (run : scalar.TransitionState.dispatch_selected false false x n .HostRemoteArrival a blank none = ok (r, y, out, probe)) :
    scalar.host.TransitionState.host_remote_arrival false false x n a blank = ok (r, y, out) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨r1, y1, out1⟩, call, run⟩ := bound run
  cases same run; exact call

private theorem ready_call {blank r probe}
    (run : scalar.TransitionState.dispatch_selected false false x n .HostTxReady a blank none = ok (r, y, out, probe)) :
    HostArm.step false false x n a blank = ok (r, y, out) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  unfold HostArm.step
  change scalar.host.TransitionState.host_tx_ready false false x n a blank none = _ at run
  rw [run, bind_ok]; rfl

/-- The read of the packet of an event. -/
private theorem reads (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) {r : core.result.Result image.PacketDescriptor scalar.ExecutionError}
    (read : scalar.TransitionState.packet x a.payload = ok r) : (∃ e, r = .Err e) ∨ r = .Ok e.descriptor := by
  cases r with
  | Err e => exact .inl ⟨e, rfl⟩
  | Ok p =>
    obtain ⟨e', stored', rfl⟩ := packet_read store read
    exact .inr (by rw [Option.some.inj (stored'.symm.trans stored)])

set_option hygiene false in
/-- What the dispatcher does with a packet at a host, up to its kind. -/
local macro "arrival" : tactic => `(tactic| (
  rw [enters] at run
  unfold swiftly scalar.TransitionState.dispatch_swift_selected at run
  obtain ⟨b, test, iff⟩ := hosted n.kind
  rw [test, bind_ok, ite_eq_left (iff.mpr host)] at run
  simp only [due] at run
  obtain ⟨r, read, run⟩ := bound run
  rcases reads store stored read with ⟨_, rfl⟩ | rfl
  · simp at run))

/-- **A Swift data packet** goes to `host_swift_data_arrival`. -/
theorem swift_data {header : image.SwiftDataHeader} (enters : Enters d swiftly) (host : n.kind = .Host)
    (due : a.kind = .RemoteArrival) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .SwiftData header)
    (run : d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_swift_data_arrival x n a e.descriptor header (alloc.vec.Vec.new _) = ok (.Ok (), y, out) := by
  arrival
  simpa [kind, stage_index.StageScanProbe.note_dispatch] using run

/-- The packet of a Swift feedback, and the kind that its handler gets. -/
def SwiftSays : image.PacketKind → swift.SwiftFeedbackKind → image.SwiftAckHeader → Prop
  | .SwiftAck h, .Ack, header | .SwiftNack h, .Nack, header | .SwiftResourceNack h, .ResourceNack, header => h = header
  | _, _, _ => False

/-- **An ACK, NACK or resource NACK of Swift** goes to `host_swift_feedback_arrival`. -/
theorem swift_feedback {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} (enters : Enters d swiftly)
    (host : n.kind = .Host) (due : a.kind = .RemoteArrival) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : SwiftSays e.descriptor.kind said header)
    (run : d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_swift_feedback_arrival x n a e.descriptor said header (alloc.vec.Vec.new _) =
      ok (.Ok (), y, out) := by
  arrival
  cases is : e.descriptor.kind <;> cases said <;> rw [is] at kind <;> first
    | exact kind.elim
    | (obtain rfl : _ = _ := kind
       simpa [is, stage_index.StageScanProbe.note_dispatch] using run)

/-- **A pause frame** goes to the common handler first. If it lifts the pause of its class, the
    parked Swift pairs of the class get their turn. -/
theorem swift_pause {header : image.PfcHeader} (enters : Enters d swiftly) (host : n.kind = .Host)
    (due : a.kind = .RemoteArrival) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .Pfc header)
    (run : d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, out)) :
    ∃ was x1 out1, scalar.host.TransitionState.host_pfc_class_paused x n header.priority = ok (.Ok was) ∧
      scalar.host.TransitionState.host_remote_arrival false false x n a (alloc.vec.Vec.new _) = ok (.Ok (), x1, out1) ∧
      if was then ∃ now, scalar.host.TransitionState.host_pfc_class_paused x1 n header.priority = ok (.Ok now) ∧
        if now then y = x1 ∧ out = out1
        else scalar.host.TransitionState.host_swift_resume_pfc x1 n a header.priority out1 = ok (.Ok (), y, out)
      else y = x1 ∧ out = out1 := by
  arrival
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, kind] at run
  obtain ⟨r1, before, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok was =>
  simp only [bind_ok] at run
  obtain ⟨⟨r3, x2, out2, _⟩, step, run⟩ := bound run
  have common := arrival_call step
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  refine ⟨was, x2, out2, before, common, ?_⟩
  cases was with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    cases same run; exact ⟨rfl, rfl⟩
  | true =>
  simp only [ite_true] at run ⊢
  obtain ⟨r4, after, run⟩ := bound run
  cases r4 with
  | Err e => simp at run
  | Ok now =>
  simp only [bind_ok] at run
  refine ⟨now, after, ?_⟩
  cases now with
  | true =>
    simp only [ite_true] at run ⊢
    cases same run; exact ⟨rfl, rfl⟩
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run ⊢
  obtain ⟨⟨r5, x3, out3⟩, resume, run⟩ := bound run
  cases r5 with
  | Err e => simp at run
  | Ok _ =>
    simp only [uncurry, bind_ok] at run
    cases same run; exact resume

/-- **A credit return** goes to the common handler first. Then the parked Swift pairs of the
    host get their turn. -/
theorem swift_credit {header : image.CreditReturnHeader} (enters : Enters d swiftly) (host : n.kind = .Host)
    (due : a.kind = .RemoteArrival) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .CreditReturn header)
    (run : d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, out)) :
    ∃ x1 out1, scalar.host.TransitionState.host_remote_arrival false false x n a (alloc.vec.Vec.new _) = ok (.Ok (), x1, out1) ∧
      scalar.host.TransitionState.host_swift_resume_credit x1 n a out1 = ok (.Ok (), y, out) := by
  arrival
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, kind] at run
  obtain ⟨⟨r3, x2, out2, _⟩, step, run⟩ := bound run
  have common := arrival_call step
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  exact ⟨x2, out2, common, run⟩

/-- **The tick of a Swift pair** goes to `host_swift_pacing_timer`. -/
theorem swift_pacing (enters : Enters d swiftly) (host : n.kind = .Host) (due : a.kind = .PacingTimer)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (kind : e.descriptor.kind = .SwiftPacingTimer) (run : d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_swift_pacing_timer x n a e.descriptor (alloc.vec.Vec.new _) = ok (.Ok (), y, out) := by
  arrival
  simpa [kind, stage_index.StageScanProbe.note_dispatch] using run

/-- **The drain timer of a Swift receiver** goes to `host_swift_drain_timer`. -/
theorem swift_drain (enters : Enters d swiftly) (host : n.kind = .Host) (due : a.kind = .PacingTimer)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (kind : e.descriptor.kind = .SwiftDrainTimer) (run : d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_swift_drain_timer x n a e.descriptor (alloc.vec.Vec.new _) = ok (.Ok (), y, out) := by
  arrival
  simpa [kind, stage_index.StageScanProbe.note_dispatch] using run

/-- **The timeout of a Swift pair** goes to `host_swift_timeout`. -/
theorem swift_timeout (enters : Enters d swiftly) (host : n.kind = .Host) (due : a.kind = .RetransmissionTimeout)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (kind : e.descriptor.kind = .SwiftPacingTimer) (run : d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out)) :
    scalar.host.timeout.TransitionState.host_swift_timeout x n a (alloc.vec.Vec.new _) = ok (.Ok (), y, out) := by
  rw [enters] at run
  unfold swiftly scalar.TransitionState.dispatch_swift_selected at run
  obtain ⟨b, test, iff⟩ := hosted n.kind
  rw [test, bind_ok, ite_eq_left (iff.mpr host)] at run
  simp only [due] at run
  obtain ⟨o, got, run⟩ := bound run
  obtain ⟨b, test, run⟩ := bound run
  obtain ⟨k, rfl, iff⟩ := Carries.clocked (P := (· = .SwiftPacingTimer)) ⟨store, e, stored, kind⟩ (b := b)
    (by rw [got, bind_ok]; exact test)
  obtain rfl := iff.mpr rfl
  simpa [stage_index.StageScanProbe.note_dispatch] using run

/-- **A wake of the transmitter** goes to the common handler. If a packet leaves, the dispatcher
    then writes the time of the event into it, if it is a Swift packet. -/
theorem swift_ready (enters : Enters d swiftly) (host : n.kind = .Host) (due : a.kind = .TxReady)
    (run : d.ops.dispatch_into x n .HostTxReady a old = ok (.Ok (), y, out)) :
    ∃ x1, HostArm.step false false x n a (alloc.vec.Vec.new _) = ok (.Ok (), x1, out) ∧
      match out.val.head? with
      | none => y = x1
      | some first => scalar.host.TransitionState.stamp_swift_tx_ready x1 n.id first.payload a.key.time_ns = ok (.Ok (), y) := by
  rw [enters] at run
  unfold swiftly scalar.TransitionState.dispatch_swift_selected at run
  obtain ⟨b, test, iff⟩ := hosted n.kind
  rw [test, bind_ok, ite_eq_left (iff.mpr host)] at run
  simp only [due] at run
  obtain ⟨⟨r3, x2, out2, _⟩, step, run⟩ := bound run
  have common := ready_call step
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, first, run⟩ := bound run
  have first' : o = out2.val.head? := by
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at first
    rw [← same first]
    simp [alloc.vec.Vec.deref, List.head?_eq_getElem?]
  cases o with
  | none =>
    cases same run
    exact ⟨_, common, by rw [← first']⟩
  | some f =>
    obtain ⟨⟨r4, x3⟩, stamp, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok _ =>
      simp only [uncurry, bind_ok] at run
      cases same run
      exact ⟨_, common, by rw [← first']; exact stamp⟩

end Swift

end DispatchProof.Into
