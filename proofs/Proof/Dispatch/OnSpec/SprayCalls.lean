import Proof.Dispatch.OnSpec.SprayMoves
import Proof.Dispatch.Facts
import Aeneas

/-! # Each call of the dispatcher changes the sprayer only by `SprayMoves`

The four shipped functions that write the sprayer, the three loops over the activated stages and the segments, the three arrivals of a data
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

theorem selective_answers {packet feedback} : Yields (RustTime.scalar.selective.reply packet feedback) fun reply =>
    ReplyTo packet reply ∧ reply.id = feedback.payload :=
  .ret ⟨⟨rfl, rfl⟩, rfl⟩

theorem selective_feedback {node nodes key packet header receiver arrival received cursor sourced idle pending full} :
    Yields (RustTime.scalar.selective.answer node nodes key packet header receiver arrival received cursor sourced idle pending full)
      fun a => ∀ feedback ready record, a.1 = .Ok (some feedback, ready, record) →
        RustTime.scalar.allocate_payload_id node nodes cursor = ok (some feedback.payload) := by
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
  exact .branch (.skip fun _ => .ret fun _ _ _ is => by cases is; exact number) (.ret fun _ _ _ is => by cases is; exact number)

/-- The receiver replies whenever its step of the protocol asks for a reply. -/
theorem selective_silent {node nodes key packet header receiver arrival received cursor sourced idle pending full} :
    Yields (RustTime.scalar.selective.answer node nodes key packet header receiver arrival received cursor sourced idle pending full)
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
  exact .branch (.skip fun _ => .ret fun _ _ is => by cases is) (.ret fun _ _ is => by cases is)

theorem cnp_answers {node nodes parent packet receiver received cursor sourced serving pending} :
    Yields (RustTime.scalar.dcqcn.notify node nodes parent packet receiver received cursor sourced serving pending)
      fun a => ∀ reply ready, a.1 = .Ok (some (reply, ready)) →
        ReplyTo packet reply ∧ RustTime.scalar.allocate_payload_id node nodes cursor = ok (some reply.id) := by
  unfold RustTime.scalar.dcqcn.notify
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue =>
  refine .skip fun _ => .skip fun _ => .skip fun a => ?_
  obtain ⟨sends, receiver⟩ := a
  refine .branch (.skipEq fun o run => .skipEq fun r is => .skipEq fun cf went => ?_) (.ret nofun)
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue v =>
  refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue =>
  refine .skip fun _ => .skip fun cf => ?_
  cases cf with
  | Break => exact .skipEq fun _ failed => .ret fun _ _ is => (Moved.failed failed is).elim
  | Continue =>
    refine .ret fun _ _ eq => ?_
    cases eq
    exact ⟨⟨rfl, rfl⟩, by rw [run, Moved.held is went]⟩

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.deliver
set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.host.TransitionState.activate_causes
prove_moves RustTime.scalar.TransitionState.host_parts_mut
prove_moves RustTime.scalar.TransitionState.host_state_mut

namespace Moved.scalar.host.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool) (self : RustTime.scalar.TransitionState)
  (node : image.NodeDescriptor) (parent : event.Event)

theorem host_tcp_data_arrival (DCTCP : Bool) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_tcp_data_arrival SPRAY DCTCP self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_tcp_data_arrival
  walk x now asks
  case _ =>
    rename_i spray v is
    subst spray is
    obtain ⟨answers, number⟩ := tcp_answers _ ‹RustTime.scalar.tcp.reply _ _ _ _ _ _ _ _ _ = _› _ (Moved.passed ‹_›)
    exact asked rfl _ _ (show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›) answers
      (.parts ‹self.host_parts_mut _ = _› ‹_› ‹_› number)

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
    obtain ⟨answers, is⟩ := selective_answers _ ‹RustTime.scalar.selective.reply _ _ = _›
    have number := selective_feedback _ ‹RustTime.scalar.selective.answer _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ _ _ (Moved.passed ‹_›)
    exact asked rfl _ _ (show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›) answers
      (.parts ‹self.host_parts_mut _ = _› ‹_› ‹_› (is ▸ number))

theorem host_dcqcn_data_arrival (packet : image.PacketDescriptor) (position : Usize) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) → ReplyTo packet reply → NextNumber self node reply.id → asks reply v) :
    Yields (RustTime.scalar.host.TransitionState.host_dcqcn_data_arrival SPRAY self node parent packet position children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_dcqcn_data_arrival
  walk x now asks
  case _ =>
    rename_i spray v is
    subst spray is
    obtain ⟨answers, number⟩ := cnp_answers _ ‹RustTime.scalar.dcqcn.notify _ _ _ _ _ _ _ _ _ _ = _› _ _ (Moved.passed ‹_›)
    exact asked rfl _ _ (show RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _ from ‹_›) answers
      (.state ‹self.host_state_mut _ = _› ‹_› ‹_› number)

end Moved.scalar.host.TransitionState

/-- **The packet tells its source that a path is congested**: a notification of DCQCN, a reply of selective recovery with `ce_echo`, or a TCP
    acknowledgment or a plain feedback packet with the CE mark. -/
def Congested (packet : image.PacketDescriptor) : Prop := match packet.kind with
  | .DcqcnCnp _ => True
  | .RoceSelectiveAck header => header.ce_echo = true
  | .RoceSelectiveNack header => header.ce_echo = true
  | .TcpAck _ => packet.ecn_marked = true
  | .Feedback => packet.ecn_marked = true
  | _ => False

/-- What the arrival of the packet `a` at a host in the state `x` permits. The choice of a data packet goes to the reply that the host makes to it.
    The choice of a packet that tells of congestion goes to the sender of its flow. -/
def Echo (x : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) : Asks where
  copy reply value := ∃ packet, x.packet a = ok (.Ok packet) ∧ HostArm.forward packet.kind = true ∧ x.spray_packet_choice packet.id = ok (some value) ∧
    ReplyTo packet reply ∧ NextNumber x node reply.id
  note flow value := ∃ packet, x.packet a = ok (.Ok packet) ∧ Congested packet ∧ x.spray_packet_choice packet.id = ok (some value) ∧ flow = packet.flow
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

theorem host_dcqcn_cnp_arrival (packet : image.PacketDescriptor) (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (heard : SPRAY = true → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.host_dcqcn_cnp_arrival SPRAY self node parent packet) fun a => SprayMoves now asks x a.2 := by
  unfold RustTime.scalar.host.TransitionState.host_dcqcn_cnp_arrival
  walk x now asks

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

theorem host_remote_arrival_maybe_selective (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → HostArm.forward packet.kind = true → ∀ reply v, self.spray_packet_choice packet.id = ok (some v) →
      ReplyTo packet reply → NextNumber self node reply.id → asks reply v)
    (heard : SPRAY = true → Congested packet → ∀ v, self.spray_packet_choice packet.id = ok (some v) → asks.note packet.flow v) :
    Yields (RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY self node parent packet children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective
  walk x now asks
  case asked =>
    rename_i on reply v drawn answers number
    exact asked on (by rw [is]; rfl) reply v drawn answers number
  all_goals exact heard ‹_› (by unfold Congested; rw [is]; assumption) _ ‹_›

/-- Walk through a body that does not touch the sprayer. `rest` says it of the state that a call hands back. -/
local macro "same_sprayer" rest:term : tactic => `(tactic| repeat' first
  | exact Yields.ret ⟨rfl, rfl⟩
  | exact Yields.ret ($rest _)
  | exact Yields.ret fun _ => ⟨rfl, rfl⟩
  | (refine Yields.skip ?_; intro a)
  | split
  | dsimp only [uncurry])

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

theorem choice_same {y z : RustTime.scalar.TransitionState} (same : y.spray = z.spray) (p : event.PayloadId) :
    y.spray_packet_choice p = z.spray_packet_choice p := by unfold RustTime.scalar.TransitionState.spray_packet_choice; rw [same]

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

theorem host_remote_arrival (HPCC : Bool) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.host.TransitionState.host_remote_arrival HPCC SPRAY self node parent children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.TransitionState.host_remote_arrival
  walk x now asks
  all_goals try
    · rename_i reply v drawn answers number
      refine (weaker ‹_›).copy reply v ⟨_, Moved.read ‹self.packet _ = _› ‹_›, ?_, ?_, answers, ?_⟩
      · first | assumption | (rw [‹image.PacketDescriptor.kind _ = _›]; rfl)
      · first
          | exact drawn
          | exact maybe_same _ _ _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective _ _ _ _ _ _ = _›
              (Moved.refused ‹_› ‹_›) ▸ drawn
      · first
          | exact number
          | exact maybe_same _ _ _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective _ _ _ _ _ _ = _›
              (Moved.refused ‹_› ‹_›) ▸ number
  all_goals
    · rename_i v drawn
      refine (weaker ‹_›).note _ v ⟨_, Moved.read ‹self.packet _ = _› ‹_›, ?_, ?_, rfl⟩
      · first
          | assumption
          | (unfold Congested; rw [‹image.PacketDescriptor.kind _ = _›]; first | trivial | assumption)
          | (have kind := is_feedback ‹image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq _ _ = _› (by assumption)
             first | (cases kind; done) | (unfold Congested; rw [kind]; assumption))
      · first
          | exact drawn
          | exact (choice_same (note_plain_same _ _ _ _ _ ‹RustTime.scalar.host.TransitionState.note_plain_packet _ _ _ _ = _›).2 _).symm.trans drawn
          | exact (choice_same (congrArg _ (maybe_same _ _ _ _ _ _ _
              ‹RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective _ _ _ _ _ _ = _› (Moved.refused ‹_› ‹_›))) _).symm.trans drawn
          | (have same := maybe_same _ _ _ _ _ _ _
               ‹RustTime.scalar.host.TransitionState.host_remote_arrival_maybe_selective _ _ _ _ _ _ = _› (Moved.refused ‹_› ‹_›)
             have drawn := (choice_same (note_plain_same _ _ _ _ _
               ‹RustTime.scalar.host.TransitionState.note_plain_packet _ _ _ _ = _›).2 _).symm.trans drawn
             exact (choice_same (congrArg _ same) _).symm.trans drawn)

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
theorem Moved.scalar.TransitionState.dispatch_selected (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (HPCC SPRAY : Bool)
    (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (handler : model.TransitionHandler) (parent : event.Event)
    (children : alloc.vec.Vec event.Event) (outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt))
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.TransitionState.dispatch_selected HPCC SPRAY self node handler parent children outbound)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.TransitionState.dispatch_selected
  walk x now asks

set_option maxHeartbeats 4000000 in
prove_moves RustTime.scalar.TransitionState.dispatch_swift_selected

/-- **A call of the dispatcher changes the sprayer only by the four shipped functions**. Each injection and each note has the time
    of the event. `Echo` says which reply gets which choice, and which flow hears of congestion on which path. -/
theorem dispatch_moves {HPCC SPRAY SWIFT : Bool} {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor}
    {handler : model.TransitionHandler} {a : event.Event} {old children : alloc.vec.Vec event.Event} {r}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).dispatch_into x node handler a old =
      ok (r, y, children)) : SprayMoves a.key.time_ns (Echo x node a.payload) x y := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).dispatch_into x node handler a old)
      fun a' => SprayMoves a.key.time_ns (Echo x node a.payload) x a'.2.1 := by
    change Yields (Std.bind _ _) _
    refine .skip fun _ => .branch ?_ ?_
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_swift_selected x _ (Echo x node a.payload) _ _ _ _ _ trivial .refl rfl) ?_
      rintro ⟨r, y, c⟩ h; exact .ret h
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_selected x _ _ _ _ _ _ _ _ _ _ trivial .refl rfl fun _ => ⟨fun _ _ => id, fun _ _ => id, id⟩) ?_
      rintro ⟨r, y, c, _⟩ h; exact .ret h
  exact ends _ run

/-- To take the timers of a call changes neither the image nor the sprayer. -/
theorem taken_still {HPCC SPRAY SWIFT : Bool} {x y : RustTime.scalar.TransitionState} {old new : alloc.vec.Vec scalar.SupersededTimer}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).take_timers_into x old = ok (y, new)) :
    y.image = x.image ∧ y.spray = x.spray := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT).take_timers_into x old)
      fun a => a.1.image = x.image ∧ a.1.spray = x.spray := by
    refine .skip fun _ => .bind _ (?_ : Yields (RustTime.scalar.TransitionState.take_superseded_timers x _) fun a =>
      a.1.image = x.image ∧ a.1.spray = x.spray) ?_
    · refine .skip ?_
      rintro ⟨_, _⟩; exact .ret ⟨rfl, rfl⟩
    · rintro ⟨_, _⟩ h; exact .ret h
  exact ends _ run

end DispatchProof.OnSpec
