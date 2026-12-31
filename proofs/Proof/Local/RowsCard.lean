import Proof.Local.RowsFalconEnds

/-! # Card requests, pacing and the retransmission timer search -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {R : Owed} {g k : State}

section choice
variable {A B : Type} {G : core.ops.function.Fn A event.PayloadId (core.result.Result Packet scalar.ExecutionError)} {H : core.ops.function.Fn B (event.FlowId × image.PacketKind) (core.result.Result Usize scalar.ExecutionError)}
  {F D : Rows} {p : A} {c : B} {node : event.NodeId} {s : image.HostState}


@[agree] theorem sends :
    Follow (Tries Eq) (scalar.card.sends G H node s p c)
      (scalar.card.sends G H node { s with tcp_receivers := lessReceivers F s.tcp_receivers, swift_receivers := lessEnds D s.swift_receivers } p c) := by
  exact fun a run ⟨v, is⟩ => ⟨a, run, v, v, is, is, rfl⟩

@[agree] theorem ask (held : Holding F (HostArm.optionsOf s.tcp_receivers)) (bits : Holding D (HostArm.bitmapsOf s.swift_receivers)) :
    Follow (Steps fun a b x y => a = b ∧ y = { x with tcp_receivers := lessReceivers F x.tcp_receivers, swift_receivers := lessEnds D x.swift_receivers } ∧
      Holding F (HostArm.optionsOf x.tcp_receivers) ∧ Holding D (HostArm.bitmapsOf x.swift_receivers)) (scalar.card.ask G H node s p c)
      (scalar.card.ask G H node { s with tcp_receivers := lessReceivers F s.tcp_receivers, swift_receivers := lessEnds D s.swift_receivers } p c) := by
  unfold scalar.card.ask
  walk

end choice

@[agree] theorem ask_card {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.ask_card g node parent children) (scalar.host.TransitionState.ask_card k node parent children) := by
  unfold scalar.host.TransitionState.ask_card
  walk

@[agree] theorem publish_rows {rows : scalar.host.RoceRows} (O : Owing R g k) :
    Follow (Calls fun x y => Owing R x y) (scalar.host.pair.TransitionState.publish_rows g rows) (scalar.host.pair.TransitionState.publish_rows k rows) := by
  unfold scalar.host.pair.TransitionState.publish_rows
  walk

@[agree] theorem pair_context {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.host.pair.TransitionState.pair_context g node parent flow) (scalar.host.pair.TransitionState.pair_context k node parent flow) := by
  unfold scalar.host.pair.TransitionState.pair_context
  walk

@[agree] theorem host_pair_tick {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.pair.TransitionState.host_pair_tick g node parent flow children) (scalar.host.pair.TransitionState.host_pair_tick k node parent flow children) := by
  unfold scalar.host.pair.TransitionState.host_pair_tick
  walk

/-- The timeout loop only consults the sender scoreboard. -/
@[agree] theorem expired_loop {F : Rows} {v parent i} {table : image.SackHost} :
    Follow (Calls Eq) (scalar.sack.expired_loop v parent table i)
      (scalar.sack.expired_loop v parent { table with live := lessRows F table.live } i) := by
  refine scalar.sack.expired_loop.fixpoint_induct v parent table (fun f => ∀ i, Follow (Calls Eq) (f i)
    (scalar.sack.expired_loop v parent { table with live := lessRows F table.live } i))
    Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.sack.expired_loop]
  walk

@[agree] theorem expired {F D : Rows} {s : image.HostState} {parent} :
    Follow (Calls Eq) (scalar.sack.expired s parent)
      (scalar.sack.expired { s with tcp_receivers := lessReceivers F s.tcp_receivers, swift_receivers := lessEnds D s.swift_receivers } parent) := by
  cases s with
  | mk _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ =>
    cases t <;> simp only [scalar.sack.expired, lessReceivers, image.TcpReceivers.sack, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch] <;> walk

end LocalProof.Rows
