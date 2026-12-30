import Proof.Dispatch.OnSpec.SprayMoves
import Proof.Dispatch.SackEndpoint
import Proof.Dispatch.HostReply
import Proof.Dispatch.Facts
import Aeneas

/-! # Each call of the dispatcher changes the sprayer only by `SprayMoves`

The five shipped functions that write the sprayer, the three loops over the activated stages and the segments, the three arrivals of a data
packet that make a reply, and then the dispatcher. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open Lean.Order

prove_moves RustTime.scalar.TransitionState.mark_terminal
prove_moves RustTime.scalar.TransitionState.finish_transmission
prove_moves RustTime.scalar.TransitionState.insert_packet

/-- The state `y` has the image and the sprayer of `x`. -/
def SprayRests (x y : RustTime.scalar.TransitionState) : Prop := y.image = x.image ∧ y.spray = x.spray

theorem SprayRests.trans {x y z : RustTime.scalar.TransitionState} (one : SprayRests x y) (two : SprayRests y z) :
    SprayRests x z := ⟨two.1.trans one.1, two.2.trans one.2⟩

namespace Moved.scalar.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (self : RustTime.scalar.TransitionState)

theorem spray_commit_injection (packet : image.PacketDescriptor) (time : U64) (before : SprayMoves now asks x self)
    (eq : time = now) : Yields (self.spray_commit_injection packet.flow packet.id time) fun a => SprayMoves now asks x a.2 := by
  subst eq
  exact fun a run => .step before (.inject packet a.1 run)

theorem spray_record_marked_feedback (flow : event.FlowId) (time : U64) (value : U32) (before : SprayMoves now asks x self)
    (eq : time = now) (heard : asks.note flow value) : Yields (self.spray_record_marked_feedback flow time value) fun a => SprayMoves now asks x a.2 := by
  subst eq
  exact fun a run => .step before (.note flow value a.1 heard run)

theorem plb_ack (flow : event.FlowId) (event : plb.AckEvent) (before : SprayMoves now asks x self) (labels : asks.label flow event) :
    Yields (self.plb_ack flow event) fun a => SprayMoves now asks x a.2 :=
  fun a run => .step before (.label flow event a.1 labels run)

theorem drop_spray_choice (payload : event.PayloadId) (may : asks.drop) (before : SprayMoves now asks x self)
    (gone : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy self.packets payload = ok none) :
    Yields (self.drop_spray_choice payload) fun a => SprayMoves now asks x a :=
  fun _ run => .step before (.drop may payload gone run)

theorem install_spray_choice (reply : image.PacketDescriptor) (value : U32) (before : SprayMoves now asks x self) (asked : asks reply value)
    (made : ∃ w, RustTime.scalar.TransitionState.insert_packet w reply (some now) = ok (.Ok (), self)) :
    Yields (self.install_spray_choice reply.id value) fun a => SprayMoves now asks x a :=
  fun _ run => .step before (.copy reply value asked made run)

/-- A choice is dropped only when its packet is no longer stored. -/
theorem mark_terminal_mode (SPRAY : Bool) (payload : event.PayloadId) (may : asks.drop) (before : SprayMoves now asks x self) :
    Yields (self.mark_terminal_mode SPRAY payload) fun a => SprayMoves now asks x a.2 := by
  unfold RustTime.scalar.TransitionState.mark_terminal_mode
  walk x now asks
  case gone a got none' => cases a with
    | none => exact got
    | some => cases none'

theorem finish_transmission_mode (SPRAY : Bool) (node : event.NodeId) (payload : event.PayloadId) (may : asks.drop) (before : SprayMoves now asks x self) :
    Yields (self.finish_transmission_mode SPRAY node payload) fun a => SprayMoves now asks x a.2 := by
  unfold RustTime.scalar.TransitionState.finish_transmission_mode
  walk x now asks
  case gone a got none' => cases a with
    | none => exact got
    | some => cases none'

end Moved.scalar.TransitionState

section
unseal Result
theorem Yields.admissible {α γ : Type} (P : α → Prop) (x : γ) : admissible (fun f : γ → Result α => Yields (f x) P) := by
  apply admissible_apply (fun _ (m : Result α) => Yields m P) x
  intro chain hc ih a eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) a rfl
end

variable {B : Type}

theorem publish_moves (SPRAY : Bool) (ops : scalar.tcp.SegmentSink B) (node : image.NodeDescriptor) (now : U64) (P : B → Prop)
    (send : ∀ b p, P b → Yields (ops.send SPRAY b node now p) fun a => P a.2) (packets : Slice image.PacketDescriptor) :
    ∀ b i, P b → Yields (scalar.tcp.publish_loop SPRAY ops b node now packets i) fun a => P a.2 := by
  refine scalar.tcp.publish_loop.fixpoint_induct SPRAY ops node now packets
    (fun loop => ∀ b i, P b → Yields (loop b i) fun a => P a.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b i before
    dsimp only
    refine .branch (.skip fun p => .bind _ (send b p before) ?_) (.ret before)
    rintro ⟨r, b'⟩ after
    refine .skip fun cf => ?_
    cases cf with
    | Continue => exact .skip fun j => ih _ _ after
    | Break => exact .skip fun _ => .ret after

/-- What each function of a stage batch keeps. -/
structure Batched (ops : scalar.stage.Batch B) (P : B → scalar.stage.Work → Prop) : Prop where
  ready : ∀ b w, P b w → Yields (ops.ready b w) fun a => P a.2.1 a.2.2
  prepare : ∀ b w f, P b w → Yields (ops.prepare b w f) fun a => P a.2.1 a.2.2
  record : ∀ b w c n first, P b w → Yields (ops.record b w c n first) fun a => P a.2.1 a.2.2
  publish : ∀ SPRAY b w p, P b w → Yields (ops.publish SPRAY b w p) fun a => P a.2.1 a.2.2

theorem activate_moves (SPRAY : Bool) {ops : scalar.stage.Batch B} {P : B → scalar.stage.Work → Prop} (keeps : Batched ops P) :
    ∀ b w n, P b w → Yields (scalar.stage.activate_loop SPRAY ops b w n) fun a => P a.2.1 a.2.2 := by
  refine scalar.stage.activate_loop.fixpoint_induct SPRAY ops
    (fun loop => ∀ b w n, P b w → Yields (loop b w n) fun a => P a.2.1 a.2.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b w n before
    dsimp only
    refine .bind _ (keeps.ready b w before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue o =>
    cases o with
    | none => exact .ret before
    | some cause =>
    refine .bind _ (keeps.prepare b w _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue p =>
    refine .bind _ (keeps.record b w _ _ _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .bind _ (keeps.publish SPRAY b w _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ => exact ih _ _ _ before

theorem finish_moves {F : Type} {ops : scalar.stage.Batch B} {P : B → scalar.stage.Work → Prop} (keeps : Batched ops P)
    (next : core.ops.function.FnMut F Unit (Option scalar.PendingCollectiveProgress)) :
    ∀ b w n f, P b w → Yields (scalar.stage.finish_progress_loop ops next b w n f) fun a => P a.2.1 a.2.2 := by
  refine scalar.stage.finish_progress_loop.fixpoint_induct ops next
    (fun loop => ∀ b w n f, P b w → Yields (loop b w n f) fun a => P a.2.1 a.2.2) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Yields.admissible _ _ | apply admissible_pi; intro)
  · intro loop ih b w n f before
    dsimp only
    refine .skip ?_
    rintro ⟨o, f⟩
    cases o with
    | none => exact .ret before
    | some cause =>
    refine .bind _ (keeps.record b w _ _ _ before) ?_
    rintro ⟨r, b, w⟩ before
    refine .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ =>
    refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
    cases cf with
    | Break => exact .skip fun _ => .ret before
    | Continue _ => exact ih _ _ _ _ before

prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare
prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.record

theorem Moved.scalar.tcp.publish_loop (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
    (node : image.NodeDescriptor) (time : U64) (packets : Slice image.PacketDescriptor) (i : Usize) (before : SprayMoves now asks x self) (eq : time = now) :
    Yields (RustTime.scalar.tcp.publish_loop SPRAY RustTime.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink self node time packets i)
      fun a => SprayMoves now asks x a.2 :=
  publish_moves SPRAY _ node time (SprayMoves now asks x) (fun _ _ before => Moved.scalar.TransitionState.Insts.Days_executorScalarTcpSegmentSink.send
    (x := x) (now := now) (asks := asks) _ _ _ _ _ before eq) packets self i before

prove_moves RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish

/-- A stage batch keeps the claim: the state comes from `x` by `SprayMoves`, and the work has the event of the call. -/
theorem batched (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) : Batched RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch
    (fun y w => SprayMoves now asks x y ∧ w.parent.key.time_ns = now) where
  ready _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready x now asks _ _ h.1 h.2
  prepare _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x now asks _ _ _ h.1 h.2
  record _ _ _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.record x now asks _ _ _ _ _ h.1 h.2
  publish _ _ _ _ h := Moved.scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish x now asks _ _ _ _ h.1 h.2

theorem Moved.scalar.stage.activate_loop (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
    (work : RustTime.scalar.stage.Work) (n : U64) (before : SprayMoves now asks x self) (eq : work.parent.key.time_ns = now) :
    Yields (RustTime.scalar.stage.activate_loop SPRAY RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch self work n)
      fun a => SprayMoves now asks x a.2.1 ∧ a.2.2.parent.key.time_ns = now :=
  activate_moves SPRAY (batched x now asks) _ _ _ ⟨before, eq⟩

theorem Moved.scalar.stage.finish_progress {F : Type} (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks)
    (next : core.ops.function.FnMut F Unit (Option RustTime.scalar.PendingCollectiveProgress)) (self : RustTime.scalar.TransitionState)
    (work : RustTime.scalar.stage.Work) (n : U64) (f : F) (before : SprayMoves now asks x self) (eq : work.parent.key.time_ns = now) :
    Yields (RustTime.scalar.stage.finish_progress RustTime.scalar.TransitionState.Insts.Days_executorScalarStageBatch next self work n f)
      fun a => SprayMoves now asks x a.2.1 ∧ a.2.2.parent.key.time_ns = now :=
  finish_moves (batched x now asks) next _ _ _ _ ⟨before, eq⟩

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_packet_arrival

/-- The operator `?` goes on only with the value of an `Ok`. -/
theorem Moved.passed {α E : Type} {r : core.result.Result α E} {a : α}
    (run : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue a)) : r = .Ok a := by
  cases r with
  | Ok => cases Completion.same run; rfl
  | Err => cases Completion.same run

theorem Moved.read {x : RustTime.scalar.TransitionState} {a : event.PayloadId} {r packet} (run : x.packet a = ok r)
    (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue packet)) : x.packet a = ok (.Ok packet) := by rw [run, passed went]

theorem Moved.passed_run {α β E : Type} {m : Result (core.result.Result α E × β)} {r : core.result.Result α E} {a : α} {b : β} (run : m = ok (r, b))
    (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue a)) : m = ok (.Ok a, b) := by rw [run, passed went]

theorem Moved.refused {E : Type} {r : core.result.Result Bool E} {b : Bool} (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue b))
    (no : ¬b = true) : r = .Ok false := by rw [passed went, Bool.eq_false_iff.mpr no]

/-- The operator `?` returns an error. -/
theorem Moved.failed {α : Type} {x : core.result.Result Never scalar.ExecutionError} {r : core.result.Result α scalar.ExecutionError}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame scalar.ExecutionError) x = ok r) {a : α} : r ≠ .Ok a := by
  rintro rfl
  cases x with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run

/-- Walk through a body that does not touch the sprayer. `rest` says it of the state that a call hands back. -/
local macro "same_sprayer" rest:term : tactic => `(tactic| repeat' first
  | exact Yields.ret ⟨rfl, rfl⟩
  | exact Yields.ret ($rest _)
  | exact Yields.ret fun _ => ⟨rfl, rfl⟩
  | (refine Yields.skip ?_; intro a)
  | split
  | dsimp only [uncurry])

namespace Moved.scalar.host.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
  (node : image.NodeDescriptor) (parent : event.Event)

/-- A reply gets the choice that the caller has read. -/
theorem send_reply (reply : image.PacketDescriptor) (echoed : Option U32) (ready : Bool) (children : alloc.vec.Vec event.Event)
    (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ v, echoed = some v → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.send_reply SPRAY self node parent reply echoed ready children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.send_reply
  walk x now asks
  case asked => exact asked ‹_› _ rfl
  case made r z run u passed' _ _ => exact ⟨self, by rw [← eq, run, Moved.passed passed']⟩

end Moved.scalar.host.TransitionState

/-- `reply` answers `packet`: it has the flow and the other routing fields of the packet. Its number, its size and its mark are its own, and it is
    no data packet. -/
def ReplyTo (packet reply : image.PacketDescriptor) : Prop :=
  reply = { packet with id := reply.id, size_bytes := reply.size_bytes, ecn_marked := reply.ecn_marked, kind := reply.kind } ∧
    HostArm.forward reply.kind = false

/-- `p` is the next packet number that the host `node` gives in the state `x`: the shipped `allocate_payload_id` makes it from the host's counter. -/
def NextNumber (x : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (p : event.PayloadId) : Prop :=
  ∃ state back count, x.host_state_mut node = ok (.Ok state, back) ∧
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count ∧
    RustTime.scalar.allocate_payload_id node.id (core.result.Result.unwrap_or count core.num.U64.MAX) state.next_payload_seq = ok (some p)

theorem NextNumber.state {x : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {state back count nodes p}
    (at' : x.host_state_mut node = ok (.Ok state, back))
    (many : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
    (is : lift (core.result.Result.unwrap_or count core.num.U64.MAX) = ok nodes)
    (number : RustTime.scalar.allocate_payload_id node.id nodes state.next_payload_seq = ok (some p)) : NextNumber x node p := by
  cases Completion.same is
  exact ⟨state, back, count, at', many, number⟩

theorem parts_state {x : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {view index back}
    (at' : x.host_parts_mut node = ok (.Ok (view, index), back)) :
    ∃ state back', x.host_state_mut node = ok (.Ok state, back') ∧ view.next_payload_seq = state.next_payload_seq := by
  unfold RustTime.scalar.TransitionState.host_parts_mut at at'
  obtain ⟨slot, found, at'⟩ := Completion.bound at'
  cases slot with
  | Err => cases Completion.same at'
  | Ok slot =>
  obtain ⟨⟨o, put⟩, lent, at'⟩ := Completion.bound at'
  cases o with
  | none => cases Completion.same at'
  | some e =>
  obtain ⟨state, reads⟩ := e
  obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨⟨_, _⟩, _, at'⟩ := Completion.bound at'
  obtain ⟨eq, -⟩ := Prod.mk.inj (Completion.same at')
  have cursor : state.next_payload_seq = view.next_payload_seq := by cases eq; rfl
  have here : ∃ back, x.host_state_mut node = ok (.Ok state, back) := by
    unfold RustTime.scalar.TransitionState.host_state_mut
    rw [found, bind_ok]
    dsimp only
    rw [lent, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨back, here⟩ := here
  exact ⟨state, back, here, cursor.symm⟩

theorem NextNumber.parts {x : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {view index back count nodes p}
    (at' : x.host_parts_mut node = ok (.Ok (view, index), back))
    (many : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
    (is : lift (core.result.Result.unwrap_or count core.num.U64.MAX) = ok nodes)
    (number : RustTime.scalar.allocate_payload_id node.id nodes view.next_payload_seq = ok (some p)) : NextNumber x node p := by
  obtain ⟨state, back', here, cursor⟩ := parts_state at'
  exact .state here many is (cursor ▸ number)

theorem Moved.held {α : Type} {o : Option α} {e : RustTime.scalar.ExecutionError} {r : core.result.Result α RustTime.scalar.ExecutionError} {a : α}
    (run : core.option.Option.ok_or o e = ok r) (went : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue a)) : o = some a := by
  rw [passed went] at run
  cases o with
  | none => cases Completion.same run
  | some => cases Completion.same run; rfl

theorem tcp_numbers {node nodes cursor} : Yields (RustTime.scalar.tcp.allocate node nodes cursor) fun a => ∀ p, a.1 = .Ok p →
    RustTime.scalar.allocate_payload_id node nodes cursor = ok (some p) := by
  unfold RustTime.scalar.tcp.allocate
  refine .skipEq fun o run => .skipEq fun r is => .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue => exact .ret fun _ eq => by cases eq; rw [run, Moved.held is went]

theorem selective_numbers {node nodes cursor sourced} : Yields (RustTime.scalar.selective.allocate node nodes cursor sourced) fun a => ∀ p, a.1 = .Ok p →
    RustTime.scalar.allocate_payload_id node nodes cursor = ok (some p) := by
  unfold RustTime.scalar.selective.allocate
  refine .skipEq fun o run => .skipEq fun r is => .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue => exact .ret fun _ eq => by cases eq; rw [run, Moved.held is went]

theorem swift_numbers {node nodes cursor sourced} : Yields (RustTime.scalar.swift.allocate node nodes cursor sourced) fun a => ∀ p, a.1 = .Ok p →
    RustTime.scalar.allocate_payload_id node nodes cursor = ok (some p) := by
  unfold RustTime.scalar.swift.allocate
  refine .skipEq fun o run => .skipEq fun r is => .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue => exact .ret fun _ eq => by cases eq; rw [run, Moved.held is went]

theorem tcp_answers {node nodes packet sent dctcp receiver cursor received sourced} :
    Yields (RustTime.scalar.tcp.reply node nodes packet sent dctcp receiver cursor received sourced)
      fun a => ∀ reply, a.1 = .Ok reply → ReplyTo packet reply ∧ RustTime.scalar.allocate_payload_id node nodes cursor = ok (some reply.id) := by
  unfold RustTime.scalar.tcp.reply
  refine .bindEq _ tcp_numbers ?_
  rintro ⟨r, _⟩ _ number
  refine .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ is => (Moved.failed failed is).elim
  | Continue v =>
  have number := number v (Moved.passed went)
  repeat' (first | (refine .skipEq ?_; intro a run) | refine .ret ?_ | split | dsimp only)
  · rintro _ ⟨⟩; exact ⟨⟨rfl, rfl⟩, number⟩
  all_goals exact fun _ is => (Moved.failed run is).elim

theorem selective_answers {packet} {feedback : RustTime.scalar.selective.SelectiveFeedback}
    (back : HostArm.forward feedback.kind = false) : Yields (RustTime.scalar.selective.reply packet feedback) fun reply =>
    ReplyTo packet reply ∧ reply.id = feedback.payload :=
  .ret ⟨⟨rfl, back⟩, rfl⟩

/-- A Swift receiver answers with the next number of its host. -/
theorem swift_answers {node nodes key packet header stop full receiver received cursor sourced idle pending} :
    Yields (RustTime.scalar.swift.receive_data node nodes key packet header stop full receiver received cursor sourced idle pending)
      fun a => ∀ out reply, a.1 = .Ok out → out.reply = some reply →
        ReplyTo packet reply ∧ RustTime.scalar.allocate_payload_id node nodes cursor = ok (some reply.id) := by
  unfold RustTime.scalar.swift.receive_data
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue =>
  generalize v.feedback = wants
  cases wants with
  | none =>
    refine .skip fun _ => .branch (.skip fun _ => .ret ?_) (.ret ?_) <;>
    · rintro _ _ ⟨⟩ is; cases is
  | some wants =>
  refine .bindEq _ swift_numbers ?_
  rintro ⟨r, _, _⟩ _ number
  refine .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue p =>
  have number := number p (Moved.passed went)
  dsimp only
  refine .bind (fun reply => ReplyTo packet reply ∧ reply.id = p) ?_ ?_
  · unfold RustTime.scalar.swift.feedback_packet
    cases wants.kind <;> exact .ret ⟨⟨rfl, rfl⟩, rfl⟩
  rintro reply ⟨answers, rfl⟩
  refine .skip fun _ => .skip fun _ => .skip fun _ => .branch (.skip fun _ => .ret ?_) (.ret ?_) <;>
  · rintro _ _ ⟨⟩ is; cases is; exact ⟨answers, number⟩

theorem selective_feedback {node nodes key packet header receiver arrival counted received cursor sourced idle pending full} :
    Yields (RustTime.scalar.selective.answer node nodes key packet header receiver arrival counted received cursor sourced idle pending full)
      fun a => ∀ feedback ready record, a.1 = .Ok (some feedback, ready, record) →
        RustTime.scalar.allocate_payload_id node nodes cursor = ok (some feedback.payload) ∧ HostArm.forward feedback.kind = false := by
  unfold RustTime.scalar.selective.answer
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => ?_
  generalize arrival.outcome.reply = wants
  cases wants with
  | none => exact .branch (.skip fun _ => .ret (by intro _ _ _ is; simp at is)) (.ret (by intro _ _ _ is; simp at is))
  | some wants =>
  refine .bindEq _ selective_numbers ?_
  rintro ⟨r, _, _⟩ _ number
  refine .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  have number := number v (Moved.passed went)
  refine .skip fun _ => .skip fun _ => ?_
  refine .skipEq fun _ ok' => ?_
  cases counted <;> dsimp only at ok'
  case' none => cases Completion.same ok'
  case' some =>
    obtain ⟨_, _, ok'⟩ := Completion.bound ok'
    obtain ⟨_, _, ok'⟩ := Completion.bound ok'
    obtain ⟨_, _, ok'⟩ := Completion.bound ok'
    cases Completion.same ok'
  all_goals
    exact .branch (.skip fun _ => .ret fun _ _ _ is => by cases is; exact ⟨number, rfl⟩)
      (.ret fun _ _ _ is => by cases is; exact ⟨number, rfl⟩)

/-- The receiver replies whenever its step of the protocol asks for a reply. -/
theorem selective_silent {node nodes key packet header receiver arrival counted received cursor sourced idle pending full} :
    Yields (RustTime.scalar.selective.answer node nodes key packet header receiver arrival counted received cursor sourced idle pending full)
      fun a => ∀ ready record, a.1 = .Ok (none, ready, record) → arrival.outcome.reply = none := by
  unfold RustTime.scalar.selective.answer
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => ?_
  generalize arrival.outcome.reply = wants
  cases wants with
  | none => exact fun _ _ _ _ _ => rfl
  | some wants =>
  refine .skip ?_
  rintro ⟨r, _, _⟩
  refine .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => ?_
  refine .skip ?_
  rintro ⟨_, _, _, _, _⟩
  exact .branch (.skip fun _ => .ret fun _ _ is => by cases is) (.ret fun _ _ is => by cases is)

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.deliver
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.activate_causes
prove_moves RustTime.scalar.TransitionState.host_parts_mut
prove_moves RustTime.scalar.TransitionState.host_state_mut
prove_moves RustTime.scalar.sack.TransitionState.sack_receive
prove_moves RustTime.scalar.sack.TransitionState.attach_sack
prove_moves RustTime.scalar.host.TransitionState.trim_blame
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_sack_ack

/-! ### What the two new receivers answer -/

/-- A receiver with SACK rows stores the new edge before it numbers its reply. The number is still the host's next one. -/
theorem NextNumber.received {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {got view index back count nodes p}
    (run : RustTime.scalar.sack.TransitionState.sack_receive x node packet header = ok (.Ok got, y))
    (at' : y.host_parts_mut node = ok (.Ok (view, index), back))
    (many : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok count)
    (is : lift (core.result.Result.unwrap_or count core.num.U64.MAX) = ok nodes)
    (number : RustTime.scalar.allocate_payload_id node.id nodes view.next_payload_seq = ok (some p)) : NextNumber x node p := by
  obtain ⟨state, back', at', cursor⟩ := parts_state at'
  unfold RustTime.scalar.sack.TransitionState.sack_receive at run
  obtain ⟨slot, found, run⟩ := Completion.bound run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue slot =>
  rw [Moved.passed went] at found
  dsimp only at run
  obtain ⟨⟨o, put⟩, lent, run⟩ := Completion.bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
  | some e =>
  obtain ⟨host, index⟩ := e
  obtain ⟨-, after⟩ := TcpSend.borrowed lent
  -- The call writes back the same host with other receiver tables.
  have wrote : ∃ receivers index', y = { x with hosts := put (some ({ host with tcp_receivers := receivers }, index')) } := by
    dsimp only [uncurry] at run
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, run⟩ := Completion.bound run
    obtain ⟨⟨o, _⟩, _, run⟩ := Completion.bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    | some i =>
    obtain ⟨⟨o, _⟩, _, run⟩ := Completion.bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    | some table =>
    obtain ⟨⟨o, _⟩, _, run⟩ := Completion.bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    | some held =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨cf, _, run⟩ := Completion.bound run
    cases cf with
    | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
    | Continue _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run
    exact ⟨_, _, rfl⟩
  obtain ⟨receivers, index', rfl⟩ := wrote
  have here : state.next_payload_seq = host.next_payload_seq := by
    unfold RustTime.scalar.TransitionState.host_state_mut at at'
    obtain ⟨slot', found', at'⟩ := Completion.bound at'
    cases Completion.same (found'.symm.trans (show RustTime.scalar.TransitionState.local_state_slot _ node = _ from found))
    obtain ⟨⟨o, put'⟩, lent', at'⟩ := Completion.bound at'
    cases o with
    | none => cases Completion.same at'
    | some e =>
    obtain ⟨state', _⟩ := e
    cases Completion.same at'
    cases Completion.same ((TcpSend.borrowed lent').1.symm.trans (after _ _))
    rfl
  have lends : ∃ back, x.host_state_mut node = ok (.Ok host, back) := by
    unfold RustTime.scalar.TransitionState.host_state_mut
    rw [found, bind_ok]
    dsimp only
    rw [lent, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨_, lends⟩ := lends
  exact .state lends many is (here ▸ cursor ▸ number)

/-- The SACK option keeps the number of the reply and leaves it an answer to the same packet. -/
theorem ReplyTo.attached {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {packet reply with' : image.PacketDescriptor}
    {blocks : sack.SackBlocks} {r} (run : RustTime.scalar.sack.TransitionState.attach_sack x node reply blocks = ok (r, y, with'))
    (answers : ReplyTo packet reply) : ReplyTo packet with' ∧ with'.id = reply.id := by
  unfold RustTime.scalar.sack.TransitionState.attach_sack at run
  split at run
  · cases Completion.same run; exact ⟨answers, rfl⟩
  split at run
  case h_4 =>
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨_, _, run⟩ := Completion.bound run
    obtain ⟨⟨_, _⟩, _, run⟩ := Completion.bound run
    cases Completion.same run
    obtain ⟨is, _⟩ := answers
    exact ⟨⟨by rw [is], rfl⟩, rfl⟩
  all_goals cases Completion.same run; exact ⟨answers, rfl⟩

theorem trimmed_answers {state : image.HostState} {node count packet header} :
    Yields (RustTime.scalar.selective.trimmed_reply state node count packet header) fun a => ∀ reply ready, a.1 = .Ok (some (reply, ready)) →
      ReplyTo packet reply ∧ RustTime.scalar.allocate_payload_id node count state.next_payload_seq = ok (some reply.id) := by
  unfold RustTime.scalar.selective.trimmed_reply
  cases state.roce_selective with
  | none => exact .ret fun _ _ is => by cases is
  | some rows =>
  refine .skip fun _ => .skip fun o => ?_
  cases o with
  | none => exact .ret fun _ _ is => by cases is
  | some position =>
  refine .skip fun _ => .skip fun answer => ?_
  cases answer with
  | Invalid => exact .ret fun _ _ is => by cases is
  | Silent => exact .ret fun _ _ is => by cases is
  | Nack nack =>
  refine .bindEq _ selective_numbers ?_
  rintro ⟨r, _, _⟩ _ number
  refine .skipEq fun cf went => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  have number := number v (Moved.passed went)
  refine .skip fun _ => .branch (.ret ?_) (.ret ?_) <;>
  · intro _ _ is; cases is; exact ⟨⟨rfl, rfl⟩, number⟩

namespace Moved.scalar.host.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
  (node : image.NodeDescriptor) (parent : event.Event)

/-- Both TCP receivers reply to a segment. `SACK` says whether the host has SACK rows for the flow. -/
theorem tcp_data_with (DCTCP SACK : Bool) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.tcp_data_with SPRAY DCTCP SACK self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.tcp_data_with
  walk x now asks
  all_goals
    rename_i spray v is
    subst spray is
    obtain ⟨answers, number⟩ := tcp_answers _ ‹RustTime.scalar.tcp.reply _ _ _ _ _ _ _ _ _ = _› _ (Moved.passed ‹_›)
    have drawn := show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›
  · obtain ⟨answers, same⟩ := answers.attached ‹RustTime.scalar.sack.TransitionState.attach_sack _ _ _ _ = _›
    exact asked rfl _ _ drawn answers (same ▸ .received (Moved.passed_run ‹RustTime.scalar.sack.TransitionState.sack_receive _ _ _ _ = _› ‹_›)
      ‹RustTime.scalar.TransitionState.host_parts_mut _ _ = _› ‹_› ‹_› number)
  · exact asked rfl _ _ drawn answers (.parts ‹self.host_parts_mut _ = _› ‹_› ‹_› number)

theorem host_tcp_data_arrival (DCTCP : Bool) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_tcp_data_arrival SPRAY DCTCP self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_tcp_data_arrival
  exact tcp_data_with x now asks SPRAY self node parent DCTCP false packet header children may before eq asked

theorem host_roce_selective_data_arrival (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_roce_selective_data_arrival SPRAY self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_roce_selective_data_arrival
  walk x now asks
  case _ =>
    rename_i spray v is
    subst spray is
    obtain ⟨number, back⟩ := selective_feedback _ ‹RustTime.scalar.selective.answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ _ _ (Moved.passed ‹_›)
    obtain ⟨answers, is⟩ := selective_answers back _ ‹RustTime.scalar.selective.reply _ _ = _›
    exact asked rfl _ _ (show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›) answers
      (.parts ‹self.host_parts_mut _ = _› ‹_› ‹_› (is ▸ number))

theorem host_parts_same {self : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} :
    Yields (self.host_parts_mut node) fun a => ∀ b, SprayRests self (a.2 b) := by
  unfold RustTime.scalar.TransitionState.host_parts_mut
  same_sprayer (fun _ => ⟨rfl, rfl⟩)

/-- The count of the nodes always fits into 64 bits. -/
theorem counts (n : Usize) : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from n = ok (.Ok (UScalar.cast .U64 n)) := by
  simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok]

/-- The receiver of a cut packet answers with a NACK, which gets the choice of that packet. -/
theorem host_trimmed (packet : image.PacketDescriptor) (header : image.RoceTrimmedHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_trimmed SPRAY self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_trimmed
  walk x now asks
  case _ =>
    rename_i spray v is
    subst spray is
    obtain ⟨answers, number⟩ := trimmed_answers _ ‹RustTime.scalar.selective.trimmed_reply _ _ _ _ _ = _› _ _ (Moved.passed ‹_›)
    exact asked rfl _ _ (show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›) answers
      (.state ‹self.host_state_mut _ = _› (counts _) ‹lift (UScalar.cast .U64 _) = _› number)

/-- A Swift receiver answers a data packet with an acknowledgment that takes the choice of the packet. -/
theorem host_swift_data_arrival (packet : image.PacketDescriptor) (header : image.SwiftDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_swift_data_arrival SPRAY self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_swift_data_arrival
  refine .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skip fun _ => .ret before
  | Continue =>
  refine .skip fun _ => .branch (.ret before) (.skipEq fun _ many => .skipEq fun _ is => .skip fun _ => .bindEq _ host_parts_same ?_)
  rintro ⟨r, back⟩ lent same
  -- The body reads the choice from the state with the new counters. Its sprayer is the old one.
  have old : ∀ b, (back b).spray_packet_choice packet.id = self.spray_packet_choice packet.id := fun b => by
    unfold RustTime.scalar.TransitionState.spray_packet_choice; rw [(same b).2]
  have moved : ∀ b, SprayMoves now asks x (back b) := fun b => before.still (same b).1 (same b).2
  clear same
  dsimp only
  walk x now asks
  case _ =>
    rename_i spray v is
    subst spray is
    obtain ⟨answers, number⟩ := swift_answers _ ‹RustTime.scalar.swift.receive_data _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ _ (Moved.passed ‹_›) ‹_ = some _›
    exact asked rfl _ _ ((old _).symm.trans (show RustTime.scalar.host.TransitionState.echoed_choice true (back _) _ = _ from ‹_›)) answers
      (.parts ‹self.host_parts_mut _ = _› ‹_› ‹_› number)

end Moved.scalar.host.TransitionState

/-- The switches of the run trim: the shipped lookup finds their configuration. -/
def Trims (x : RustTime.scalar.TransitionState) : Prop := ∃ config, x.image.trim_config = ok (some config)

/-- **The packet reports congestion on a path.** It carries `ce_echo` on a selective recovery reply or the CE mark
    on a TCP acknowledgment, with or without the SACK option, or on plain feedback. In a run whose switches trim, the host `node` that sent the
    data judges a NACK by the shipped `trim_blame` instead: `TrimProof.blames_refines` proves that this is the rule of the specification. -/
def Congested (x : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .RoceSelectiveAck header => header.ce_echo = true
  | .RoceNsccAck header => header.ce_echo = ok true
  | .RoceSelectiveNack header => Trims x ∧ (∃ y, RustTime.scalar.host.TransitionState.trim_blame x node packet.flow header = ok (.Ok true, y)) ∨
      ¬ Trims x ∧ header.ce_echo = true
  | .TcpAck _ => packet.ecn_marked = true
  | .TcpSackAck _ => packet.ecn_marked = true
  | .Feedback => packet.ecn_marked = true
  | _ => False

/-- Without trimming a NACK reports exactly its `ce_echo`. -/
theorem Congested.echo {x : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {header}
    (off : ¬ Trims x) (kind : packet.kind = .RoceSelectiveNack header) : Congested x node packet ↔ header.ce_echo = true := by
  unfold Congested; rw [kind]; simp [off]

/-- The packet is a Swift reply of the kind `kind`. -/
def SwiftReply : image.PacketKind → swift.SwiftFeedbackKind → image.SwiftAckHeader → Prop
  | .SwiftAck h, .Ack, header => header = h
  | .SwiftNack h, .Nack, header => header = h
  | .SwiftResourceNack h, .ResourceNack, header => header = h
  | _, _, _ => False

/-- `ack` is the acknowledgment event of the Swift reply `packet` with the header `header` at the host `node` in the state `x`. The shipped `plb_event` makes it
    from the sender of the packet's flow at this host: `before` is that sender in `x`, `after` is what the shipped `scalar.swift.feedback` makes of it, and `table`
    is its table. The state `y` has the hosts of `x`: only the record of the arrival and the packet differ. -/
def SwiftEvent (x : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) (kind : swift.SwiftFeedbackKind)
    (header : image.SwiftAckHeader) (ack : plb.AckEvent) : Prop :=
  ∃ (y : RustTime.scalar.TransitionState) (view : scalar.HostView) (index index' : stage_index.HostStageIndex)
    (back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → RustTime.scalar.TransitionState)
    (position : Usize) (generator : image.FlowGeneratorState) (before after : image.SwiftGenerator) (table : swift.SwiftScaleTable)
    (parent : event.Event) (stop : U64) (full : Bool) (kept other : image.FlowGeneratorState) (out : scalar.swift.FeedbackOut),
    y.hosts = x.hosts ∧ y.local_node = x.local_node ∧ y.host_parts_mut node = ok (.Ok (view, index), back) ∧
    stage_index.HostStageIndex.first_generator index packet.flow = ok (some position, index') ∧
    stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index view.generators position = ok generator ∧ generator.kind = .Swift before ∧
    (back (.Ok (view, index'))).swift_scale_table node position before = ok (.Ok table) ∧
    RustTime.scalar.swift.feedback node.id parent packet kind header stop full table kept before = ok (.Ok out, other, after) ∧
    RustTime.swift.plb_event before after table kind header = ok (some ack)

theorem record_hosts {SPRAY : Bool} {x y : RustTime.scalar.TransitionState} {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor} {r}
    (run : RustTime.scalar.host.TransitionState.deliver SPRAY x node parent packet .Feedback = ok (r, y)) : y.hosts = x.hosts ∧ y.local_node = x.local_node := by
  unfold RustTime.scalar.host.TransitionState.deliver at run
  obtain ⟨⟨_, z⟩, log, run⟩ := Completion.bound run
  have start : z.hosts = x.hosts ∧ z.local_node = x.local_node := by
    obtain ⟨_, _, _, _, _, rfl⟩ := HostReply.noted (.inr rfl) log; exact ⟨rfl, rfl⟩
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run; exact start
  | Continue _ =>
  dsimp only at run
  unfold RustTime.scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨_, w⟩, mark, run⟩ := Completion.bound run
  have mid : w.hosts = x.hosts ∧ w.local_node = x.local_node := by
    unfold RustTime.scalar.TransitionState.mark_terminal at mark
    obtain ⟨⟨_, _⟩, _, mark⟩ := Completion.bound mark
    cases Completion.same mark; exact start
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run; exact mid
  | Continue _ =>
  dsimp only at run
  split at run
  · obtain ⟨o, _, run⟩ := Completion.bound run
    split at run
    · obtain ⟨v, drop, run⟩ := Completion.bound run
      cases Completion.same run
      have eq : y.hosts = w.hosts ∧ y.local_node = w.local_node := by
        unfold RustTime.scalar.TransitionState.drop_spray_choice at drop
        obtain ⟨_, _, drop⟩ := Completion.bound drop
        split at drop
        · cases Completion.same drop; exact ⟨rfl, rfl⟩
        · obtain ⟨⟨_, _⟩, _, drop⟩ := Completion.bound drop
          dsimp only [uncurry] at drop
          split at drop
          · cases Completion.same drop; exact ⟨rfl, rfl⟩
          · split at drop
            · obtain ⟨_, _, drop⟩ := Completion.bound drop; cases Completion.same drop; exact ⟨rfl, rfl⟩
            · cases Completion.same drop; exact ⟨rfl, rfl⟩
      exact ⟨eq.1.trans mid.1, eq.2.trans mid.2⟩
    · cases Completion.same run; exact mid
  · cases Completion.same run; exact mid

/-- The calls that the shipped arrival of a Swift reply makes before its PLB step. -/
theorem SwiftEvent.of {SPRAY : Bool} {x y z : RustTime.scalar.TransitionState} {node : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {kind : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} {ack : plb.AckEvent} {parent : event.Event} {r view index index' back}
    {position : Usize} {generator : image.FlowGeneratorState} {before after : image.SwiftGenerator} {r' table stop full kept other r'' out}
    (recorded : RustTime.scalar.host.TransitionState.deliver SPRAY x node.id parent packet .Feedback = ok (r, y))
    (lent : y.host_parts_mut node = ok (.Ok (view, index), back))
    (first : stage_index.HostStageIndex.first_generator index packet.flow = ok (some position, index'))
    (read : stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index view.generators position = ok generator) (is : generator.kind = .Swift before)
    (gave : z = back (.Ok (view, index'))) (scaled : z.swift_scale_table node position before = ok r')
    (went : core.result.Result.Insts.CoreOpsTry.branch r' = ok (.Continue table))
    (fed : RustTime.scalar.swift.feedback node.id parent packet kind header stop full table kept before = ok (r'', other, after))
    (went' : core.result.Result.Insts.CoreOpsTry.branch r'' = ok (.Continue out))
    (made : RustTime.swift.plb_event before after table kind header = ok (some ack)) : SwiftEvent x node packet kind header ack := by
  rw [Moved.passed went, gave] at scaled
  rw [Moved.passed went'] at fed
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, (record_hosts recorded).1, (record_hosts recorded).2, lent, first, read, is, scaled, fed, made⟩

/-- What the arrival of the packet `a` at a host in the state `x` permits. The choice of a data packet goes to the reply that the host makes to it.
    The choice of a packet that tells of congestion goes to the sender of its flow. A Swift reply gives its flow the acknowledgment event
    that the shipped `plb_event` makes from its header and from the sender of the flow at this host (`SwiftEvent`). -/
def Echo (x : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) : Asks where
  copy reply value := ∃ packet, x.packet a = ok (.Ok packet) ∧ HostArm.forward packet.kind = true ∧ x.spray_packet_choice packet.id = ok (some value) ∧
    ReplyTo packet reply ∧ NextNumber x node reply.id
  note flow value := ∃ packet, x.packet a = ok (.Ok packet) ∧ Congested x node packet ∧ x.spray_packet_choice packet.id = ok (some value) ∧ flow = packet.flow
  label flow event := ∃ packet kind header, x.packet a = ok (.Ok packet) ∧ SwiftReply packet.kind kind header ∧ flow = packet.flow ∧
    SwiftEvent x node packet kind header event
  drop := True

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.selective_feedback
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.note_plain_packet
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_credit_return_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_notify_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_pfc_remote_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_roce_data_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_roce_feedback_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_hpcc_data_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_hpcc_feedback_arrival

namespace Moved.scalar.host.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
  (node : image.NodeDescriptor) (parent : event.Event)

theorem note_marked_choice (packet : image.PacketDescriptor) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (heard : SPRAY = true → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.note_marked_choice SPRAY self packet parent) fun a => SprayMoves now asks x a.2 := by
  unfold RustTime.scalar.host.TransitionState.note_marked_choice
  walk x now asks
  case heard => exact heard ‹_› _ ‹_›

theorem host_tcp_ack_arrival (DCTCP : Bool) (packet : image.PacketDescriptor) (header : image.TcpAckHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (heard : SPRAY = true → packet.ecn_marked = true → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.host_tcp_ack_arrival SPRAY DCTCP self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_tcp_ack_arrival
  walk x now asks
  case heard => exact heard ‹_› ‹_› _ ‹_›

theorem host_roce_selective_feedback_arrival (packet : image.PacketDescriptor) (ce_echo : Bool) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (heard : SPRAY = true → ce_echo = true → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY self node parent packet ce_echo children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_roce_selective_feedback_arrival
  walk x now asks
  case heard => exact heard ‹_› ‹_› _ ‹_›

theorem flow_source_same (flow : event.FlowId) :
    Yields (self.flow_source_mut node flow) fun a => ∀ b, SprayRests self (a.2 b) := by
  unfold RustTime.scalar.TransitionState.flow_source_mut
  same_sprayer (fun _ => ⟨rfl, rfl⟩)

theorem host_state_same : Yields (self.host_state_mut node) fun a => ∀ b, SprayRests self (a.2 b) := by
  unfold RustTime.scalar.TransitionState.host_state_mut
  same_sprayer (fun _ => ⟨rfl, rfl⟩)

theorem source_feedback_same (packet : image.PacketDescriptor) :
    Yields (RustTime.scalar.host.TransitionState.note_source_feedback self node packet) fun a => SprayRests self a.2 := by
  unfold RustTime.scalar.host.TransitionState.note_source_feedback
  refine .bind _ (flow_source_same self node packet.flow) ?_
  rintro ⟨r, back⟩ rest
  same_sprayer rest

theorem choice_same {y z : RustTime.scalar.TransitionState} (same : y.spray = z.spray) (p : event.PayloadId) :
    y.spray_packet_choice p = z.spray_packet_choice p := by unfold RustTime.scalar.TransitionState.spray_packet_choice; rw [same]

/-- The rule for a NACK of a cut packet reads the sender and changes nothing of the sprayer. -/
theorem trim_blame_same (flow : event.FlowId) (header : image.RoceSelectiveNackHeader) :
    Yields (RustTime.scalar.host.TransitionState.trim_blame self node flow header) fun a => SprayRests self a.2 := by
  unfold RustTime.scalar.host.TransitionState.trim_blame
  refine .bind _ (flow_source_same self node flow) ?_
  rintro ⟨r, back⟩ rest
  same_sprayer rest

theorem host_remote_arrival_maybe_selective (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → HostArm.forward packet.kind = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) →
      ReplyTo packet reply → NextNumber self node reply.id → asks reply v)
    (heard : SPRAY = true → Congested self node packet → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY self node parent packet children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective
  walk x now asks
  case asked | asked =>
    rename_i on reply v drawn answers number
    exact asked on (by rw [is]; rfl) reply v drawn answers number
  · exact heard ‹_› (by unfold Congested; rw [is]; assumption) _ ‹_›
  · rename_i on found some' r z judged b went spray yes v drawn
    subst yes
    obtain ⟨config, rfl⟩ := Option.isSome_iff_exists.mp some'
    refine heard on ?_ _ ((choice_same (trim_blame_same _ _ _ _ _ judged).2 _).symm.trans drawn)
    unfold Congested; rw [is]
    exact .inl ⟨⟨_, found⟩, _, Moved.passed_run judged went⟩
  · rename_i on found none' on' yes v drawn
    refine heard on ?_ _ drawn
    unfold Congested; rw [is]
    refine .inr ⟨?_, yes⟩
    rintro ⟨_, found'⟩
    cases Completion.same (found.symm.trans found')
    exact none' rfl
  · refine heard ‹_› ?_ _ ‹_›
    unfold Congested; rw [is]
    rename_i echo _ yes _ _
    subst yes
    exact echo

/-- To count a packet that no transport reads does not change the sprayer. -/
theorem note_plain_same (flow : image.FlowDescriptor) (packet : image.PacketDescriptor) :
    Yields (RustTime.scalar.host.TransitionState.note_plain_packet self node flow packet) fun a => SprayRests self a.2 := by
  unfold RustTime.scalar.host.TransitionState.note_plain_packet
  have counted : ∀ {β : Type} (z : RustTime.scalar.TransitionState), SprayRests self z → ∀ k : _ → Result (β × RustTime.scalar.TransitionState),
      (∀ a, (∀ b, SprayRests self (a.2 b)) → Yields (k a) fun a => SprayRests self a.2) →
      Yields (Std.bind (z.host_state_mut node) k) fun a => SprayRests self a.2 := fun z same k rest =>
    .bind _ (host_state_same z node) fun a h => rest a fun b => same.trans (h b)
  refine .skip fun b => ?_
  repeat' first
    | exact Yields.ret ⟨rfl, rfl⟩
    | exact Yields.ret ‹_›
    | (refine counted _ (by first | exact ⟨rfl, rfl⟩ | assumption) _ ?_
       rintro ⟨_, _⟩ rest
       repeat' first
         | exact Yields.ret (rest _)
         | (refine Yields.skip ?_; intro a)
         | split
         | dsimp only [uncurry])
    | (refine Yields.bind _ (source_feedback_same self node packet) ?_; rintro ⟨_, _⟩ _)
    | (refine Yields.skip ?_; intro a)
    | split
    | dsimp only [uncurry]

theorem is_feedback {kind : image.PacketKind} {b : Bool} (run : image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq kind .Feedback = ok b)
    (yes : b = true) : kind = .Feedback := by
  subst yes
  cases kind <;> first | rfl | (exfalso; revert run; unfold image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq; simp)

/-- If it does not take the packet, the state is the same. -/
theorem maybe_same (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event) :
    Yields (RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY self node parent packet children)
      fun a => a.1 = .Ok false → a.2.1 = self := by
  unfold RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective
  repeat' (first | (refine .skipEq ?_; intro a run) | refine .ret ?_ | split | dsimp only)
  all_goals first
    | exact fun _ => rfl
    | exact fun is => (Moved.failed run is).elim
    | (intro is; simp at is)

/-- **The two SACK entries of an arrival.** A segment for a receiver with SACK rows gets a reply, and an acknowledgment
    for such a sender notes its mark. -/
theorem try_sack_arrival (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → HostArm.forward packet.kind = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) →
      ReplyTo packet reply → NextNumber self node reply.id → asks reply v)
    (heard : SPRAY = true → Congested self node packet → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.try_sack_arrival SPRAY self node parent packet children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.try_sack_arrival
  walk x now asks
  case asked | asked =>
    rename_i on reply v drawn answers number
    exact asked on (by rw [is]; rfl) reply v drawn answers number
  all_goals exact heard ‹_› (by unfold Congested; rw [is]; assumption) _ ‹_›

/-- If no SACK row takes the packet, the state is the same. -/
theorem try_same (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event) :
    Yields (RustTime.scalar.host.TransitionState.try_sack_arrival SPRAY self node parent packet children)
      fun a => a.1 = .Ok false → a.2.1 = self := by
  unfold RustTime.scalar.host.TransitionState.try_sack_arrival
  repeat' (first | (refine .skipEq ?_; intro a run) | refine .ret ?_ | split | dsimp only)
  all_goals first
    | exact fun _ => rfl
    | exact fun is => (Moved.failed run is).elim
    | (intro is; simp at is)

theorem host_remote_arrival (HPCC : Bool) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.host.TransitionState.host_remote_arrival HPCC SPRAY self node parent children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_remote_arrival
  walk x now asks
  -- The state is still the first one behind each look that did not take the packet.
  all_goals try
    have same := maybe_same _ _ _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective _ _ _ _ _ _ = _› (Moved.refused ‹_› ‹_›)
    dsimp only at same
    subst same
  all_goals try
    have same := try_same _ _ _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.try_sack_arrival _ _ _ _ _ _ = _› (Moved.refused ‹_› ‹_›)
    dsimp only at same
    subst same
  all_goals first
    | (refine (weaker ‹_›).copy _ _ ⟨_, Moved.read ‹RustTime.scalar.TransitionState.packet _ _ = _› ‹_›, ?_,
        ‹RustTime.scalar.TransitionState.spray_packet_choice _ _ = _›, ‹ReplyTo _ _›, ‹NextNumber _ _ _›⟩
       first | assumption | (rw [‹image.PacketDescriptor.kind _ = _›]; rfl))
    | (refine (weaker ‹_›).note _ _ ⟨_, Moved.read ‹RustTime.scalar.TransitionState.packet _ _ = _› ‹_›, ?_, ?_, rfl⟩
       · first
           | assumption
           | (have kind := is_feedback ‹image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq _ _ = _› (by assumption)
              first | (cases kind; done) | (unfold Congested; rw [kind]; assumption))
           | (unfold Congested; rw [‹image.PacketDescriptor.kind _ = _›]; first | trivial | assumption)
       · first
           | exact ‹RustTime.scalar.TransitionState.spray_packet_choice _ _ = _›
           | exact (choice_same (note_plain_same _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.note_plain_packet _ _ _ _ = _›).2 _).symm.trans
               ‹RustTime.scalar.TransitionState.spray_packet_choice _ _ = _›)


end Moved.scalar.host.TransitionState
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_tx_ready
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_tx_complete
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.switch.TransitionState.switch_tx_ready_with
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.switch.TransitionState.switch_tx_complete
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.switch.TransitionState.switch_remote_arrival
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.dispatch_host_pacing_timer

/-- The dispatcher runs the handler of the event. Only the arrival of a packet at a host copies a choice. -/
theorem Moved.scalar.TransitionState.dispatch_selected (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (HPCC SPRAY TRIM_OR_DEPARTURE : Bool)
    (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (handler : model.TransitionHandler) (parent : event.Event)
    (children : alloc.vec.Vec event.Event) (outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt))
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.TransitionState.dispatch_selected HPCC SPRAY TRIM_OR_DEPARTURE self node handler parent children outbound)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.TransitionState.dispatch_selected
  walk x now asks

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.stamp_swift_service
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.timeout.TransitionState.host_swift_timeout
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.host_swift_drain_timer

/-- The reply to a Swift sender. In a run with labels its acknowledgment event goes to the PLB step of the flow. -/
theorem Moved.scalar.host.TransitionState.host_swift_feedback_arrival (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool)
    (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (kind : swift.SwiftFeedbackKind) (header : image.SwiftAckHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (_ : parent.key.time_ns = now)
    (labels : SPRAY = true → ∀ event, SwiftEvent self node packet kind header event → asks.label packet.flow event) :
    Yields (RustTime.scalar.host.TransitionState.host_swift_feedback_arrival SPRAY self node parent packet kind header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_swift_feedback_arrival
  walk x now asks
  case labels =>
    apply labels ‹_›
    apply SwiftEvent.of <;> assumption

/-- The dispatcher of a Swift run. A Swift data packet gets its reply here, and every other event goes to the common dispatcher. -/
theorem Moved.scalar.TransitionState.dispatch_swift_selected (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY TRIM_OR_DEPARTURE : Bool)
    (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (handler : model.TransitionHandler) (parent : event.Event)
    (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.TransitionState.dispatch_swift_selected SPRAY TRIM_OR_DEPARTURE self node handler parent children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.TransitionState.dispatch_swift_selected
  walk x now asks
  all_goals first
    | exact (weaker ‹_›).copy _ _ ⟨_, Moved.read ‹RustTime.scalar.TransitionState.packet _ _ = _› ‹_›, by rw [‹image.PacketDescriptor.kind _ = _›]; rfl,
        ‹RustTime.scalar.TransitionState.spray_packet_choice _ _ = _›, ‹ReplyTo _ _›, ‹NextNumber _ _ _›⟩
    | (have made := ‹SwiftEvent _ _ _ _ _ _›
       exact (weaker ‹_›).label _ _ ⟨_, _, _, Moved.read ‹RustTime.scalar.TransitionState.packet _ _ = _› ‹_›,
         by rw [‹image.PacketDescriptor.kind _ = _›]; rfl, rfl, made⟩)

/-- **A call of the dispatcher changes the sprayer only by the five shipped functions**. Each injection and each note has the time
    of the event. `Echo` says which reply gets which choice, which flow hears of congestion on which path, and which acknowledgment event
    reaches the PLB step of a labelled flow. -/
theorem dispatch_moves {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor}
    {handler : model.TransitionHandler} {a : event.Event} {old children : alloc.vec.Vec event.Event} {r}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler a old =
      ok (r, y, children)) : SprayMoves a.key.time_ns (Echo x node a.payload) x y := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler a old)
      fun a' => SprayMoves a.key.time_ns (Echo x node a.payload) x a'.2.1 := by
    change Yields (Std.bind _ _) _
    refine .skip fun _ => .branch ?_ ?_
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_swift_selected x _ (Echo x node a.payload) _ _ _ _ _ _ _ trivial .refl rfl fun _ => ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩) ?_
      rintro ⟨r, y, c⟩ h; exact .ret h
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_selected x _ _ _ _ _ _ _ _ _ _ _ trivial .refl rfl fun _ => ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩) ?_
      rintro ⟨r, y, c, _⟩ h; exact .ret h
  exact ends _ run

/-- To take the timers of a call changes neither the image nor the sprayer. -/
theorem taken_still {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {x y : RustTime.scalar.TransitionState} {old new : alloc.vec.Vec scalar.SupersededTimer}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).take_timers_into x old = ok (y, new)) :
    y.image = x.image ∧ y.spray = x.spray := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).take_timers_into x old)
      fun a => a.1.image = x.image ∧ a.1.spray = x.spray := by
    refine .skip fun _ => .bind _ (?_ : Yields (RustTime.scalar.TransitionState.take_superseded_timers x _) fun a =>
      a.1.image = x.image ∧ a.1.spray = x.spray) ?_
    · refine .skip ?_
      rintro ⟨_, _⟩; exact .ret ⟨rfl, rfl⟩
    · rintro ⟨_, _⟩ h; exact .ret h
  exact ends _ run

end DispatchProof.OnSpec
