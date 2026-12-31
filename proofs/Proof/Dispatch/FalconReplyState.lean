import Proof.Dispatch.FalconLoss

/-! # The fixed stream and a finished generator on receipt

This argument uses only the checks and branches executed by the sender.
In particular the short path for an already completed sender precedes
the changes to the controller, the window and the loss state. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Sizes

variable {s s' : falcon.FalconSender} {table : swift.SwiftScaleTable} {event : falcon_cc.FalconReplyEvent}
  {reply : falcon.FalconReply} {now : U64} {spray : Bool} {outcome : falcon.FalconReplyOutcome}

private theorem after_extended_stream {bitmap : Array U64 2#usize} {own : Bool} {rtt : U64} :
    Holds (falcon.after_extended_ack s bitmap own rtt now) (fun s' => streamOf s'.control = streamOf s.control) := by
  unfold falcon.after_extended_ack
  cases s.config.recovery with
  | Distance =>
    refine Holds.bind fun v _ => Holds.pair (Holds.bind fun _ _ => ?_)
    intro u run
    exact (Prod.mk.inj (lose_keeps u run)).1
  | RackTlp =>
    refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ late => ?_
    exact Holds.pure (Prod.mk.inj (overdue_keeps _ late)).1

private theorem sampled {q : image.SwiftGenerator} :
    Holds (falcon_cc.on_reply_event q table event) fun q' => streamOf q' = streamOf q := by
  unfold falcon_cc.on_reply_event
  unwind
  all_goals rfl

private theorem reply_control :
    Holds (falcon.control_reply s table reply event) fun s' => streamOf s'.control = streamOf s.control := by
  unfold falcon.control_reply
  refine Holds.bind fun sg changed => Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  rw [← sampled sg changed]
  cases reply.kind with
  | Ack | Nack => exact Holds.pure rfl
  | ExtendedAck => exact Holds.bind fun _ _ => after_extended_stream

private theorem reply_ack {base : U64} :
    Holds (falcon.acknowledge_reply s reply base) fun x => streamOf x.2.control = streamOf s.control := by
  unfold falcon.acknowledge_reply
  unwind
  all_goals rfl

theorem reply_keeps (run : falcon.on_reply s table reply now spray = ok (.Ok outcome, s')) :
    streamOf s'.control = streamOf s.control ∧ (FalconCovered s → s' = s) := by
  have all : Holds (falcon.on_reply s table reply now spray) fun x =>
      streamOf x.2.control = streamOf s.control ∧ (FalconCovered s → x.2 = s) := by
    unfold falcon.on_reply
    unfold FalconCovered
    follow
    all_goals first
      | exact ⟨rfl, fun _ => rfl⟩
      | exact ⟨rfl, fun h => absurd h ‹¬_›⟩
      | (have ack := reply_ack _ ‹falcon.acknowledge_reply _ _ _ = ok _›
         exact ⟨ack, fun h => absurd h ‹¬s.packets ≤ s.window.base›⟩)
      | (have ack := reply_ack _ ‹falcon.acknowledge_reply _ _ _ = ok _›
         have ctrl := reply_control _ ‹falcon.control_reply _ _ _ _ = ok _›
         exact ⟨ctrl.trans ack, fun h => absurd h ‹¬s.packets ≤ s.window.base›⟩)
  exact all _ run

end DispatchProof.HostArm
