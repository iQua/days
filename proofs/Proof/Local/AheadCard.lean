import Proof.Local.AheadBase

/-! # The card of a host, with and without the telemetry records that are on their way

The card looks at the queue, at the senders that wait, at the pauses and at the credits. The table of telemetry records is no part of its choice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

/-! ## The choice -/

section choice
variable {A B : Type} {G : core.ops.function.Fn A event.PayloadId (core.result.Result Packet scalar.ExecutionError)} {H : core.ops.function.Fn B (event.FlowId × image.PacketKind) (core.result.Result Usize scalar.ExecutionError)}
  {link : image.HostPfcState} {p : A} {c : B} {node : event.NodeId} {s : image.HostState}

theorem first_from_thin {start best at'} : scalar.card.first_from_loop (thinPfc F link) start best at' = scalar.card.first_from_loop link start best at' := by
  rw [scalar.card.first_from_loop.eq_def, scalar.card.first_from_loop.eq_def link]
  split
  · rename_i more
    refine congrArg (Std.bind _) (funext fun _ => ?_)
    refine congrArg (Std.bind _) (funext fun _ => ?_)
    refine congrArg (Std.bind _) (funext fun best' => ?_)
    cases step : at' + 1#usize with
    | ret next =>
      have := DispatchProof.Route.next_step step
      exact ((bind_tc_ok _ _).trans first_from_thin).trans (bind_tc_ok _ _).symm
    | vis e _ => cases e; simp only [bind_vis]; exact congrArg (Result.vis _) (funext fun x => nomatch x)
    | div => simp
  · rfl
termination_by 8 - at'.val
decreasing_by scalar_tac

theorem choose_thin {q : Slice event.PayloadId × Slice event.PayloadId} :
    scalar.card.choose G H q (some (thinPfc F link)) p c = scalar.card.choose G H q (some link) p c := by
  unfold scalar.card.choose scalar.card.first_from
  simp only [first_from_thin]
  rfl

theorem sends_thin : scalar.card.sends G H node { s with pfc := some (thinPfc F link) } p c = scalar.card.sends G H node { s with pfc := some link } p c := by
  unfold scalar.card.sends
  simp only [choose_thin]
  obtain ⟨paused, waiting, _ | _ | _ | _, next⟩ := link <;> rfl

@[agree] theorem sends_follow : Follow (Tries Eq) (scalar.card.sends G H node { s with pfc := some link } p c) (scalar.card.sends G H node { s with pfc := some (thinPfc F link) } p c) := by
  rw [sends_thin]
  exact fun a run ⟨v, is⟩ => ⟨a, run, v, v, is, is, rfl⟩

/-- The host asks its card. Only the flag of the ready token changes. -/
@[agree] theorem ask_follow (f : Full F (records link.extra)) :
    Follow (Steps fun a b x y => a = b ∧ y = { x with pfc := thinLink F x.pfc } ∧ Full F (linkRecords x.pfc))
      (scalar.card.ask G H node { s with pfc := some link } p c) (scalar.card.ask G H node { s with pfc := some (thinPfc F link) } p c) := by
  unfold scalar.card.ask
  walk

/-- A host without pauses and credits has no telemetry record on its way, so both states are the same. -/
@[agree] theorem ask_follow_none : Follow (Steps fun a b x y => a = b ∧ ∃ v : image.HostState, x = { v with pfc := none } ∧ y = { v with pfc := none })
    (scalar.card.ask G H node { s with pfc := none } p c) (scalar.card.ask G H node { s with pfc := none } p c) := by
  intro a run good
  refine ⟨a, run, ?_⟩
  suffices a.2.pfc = none from have ⟨u, is⟩ := good; ⟨u, u, is, is, rfl, a.2, by rw [← this], by rw [← this]⟩
  have : Agree (fun x _ => x.2.pfc = none) (scalar.card.ask G H node { s with pfc := none } p c) (scalar.card.ask G H node { s with pfc := none } p c) := by
    unfold scalar.card.ask
    walk
  exact this _ _ run run

end choice

/-! ## The seats -/

@[agree] theorem card_seat_follow {node : event.NodeId} {class' : U8} {place : Usize} {waits : Bool} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ y = thinLink F x ∧ Full F (linkRecords x)) (scalar.card.seat node l class' place waits) (scalar.card.seat node (thinLink F l) class' place waits) := by
  unfold scalar.card.seat
  walk

@[agree] theorem card_served_follow {place : Usize} (f : Full F (linkRecords l)) :
    Follow (Calls fun x y => y = thinLink F x ∧ Full F (linkRecords x)) (scalar.card.served l place) (scalar.card.served (thinLink F l) place) := by
  unfold scalar.card.served
  walk

@[agree] theorem host_reseat_follow {node : event.NodeId} {class' : U8} {place : Usize} {waited : Bool} {generator : image.FlowGeneratorState} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ y = thinLink F x ∧ Full F (linkRecords x)) (scalar.host.reseat node l class' place waited generator) (scalar.host.reseat node (thinLink F l) class' place waited generator) := by
  unfold scalar.host.reseat
  walk

@[agree] theorem credit_spend_follow {A : Type} {G : core.ops.function.FnOnce A event.PayloadId (core.result.Result Packet scalar.ExecutionError)} {node : event.NodeId} {payload : event.PayloadId} {packet : A} (f : Full F (linkRecords l)) :
    Follow (Steps fun a b x y => a = b ∧ y = thinLink F x ∧ Full F (linkRecords x)) (scalar.credit.spend G node l payload packet) (scalar.credit.spend G node (thinLink F l) payload packet) := by
  unfold scalar.credit.spend
  walk

/-! ## The host -/

@[agree] theorem ask_card_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.ask_card g node parent children) (scalar.host.TransitionState.ask_card k node parent children) := by
  unfold scalar.host.TransitionState.ask_card
  walk

@[agree] theorem publish_rows_follow {rows : scalar.host.RoceRows} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls fun x y => Beside W net x y) (scalar.host.pair.TransitionState.publish_rows g rows) (scalar.host.pair.TransitionState.publish_rows k rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

@[agree] theorem pair_context_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Tries Eq) (scalar.host.pair.TransitionState.pair_context g node parent flow) (scalar.host.pair.TransitionState.pair_context k node parent flow) := by
  unfold scalar.host.pair.TransitionState.pair_context
  walk

@[agree] theorem host_pair_tick_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k')
      (scalar.host.pair.TransitionState.host_pair_tick g node parent flow children) (scalar.host.pair.TransitionState.host_pair_tick k node parent flow children) := by
  unfold scalar.host.pair.TransitionState.host_pair_tick
  walk

end LocalProof
