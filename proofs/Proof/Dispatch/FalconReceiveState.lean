import Proof.Dispatch.FalconPut
import Proof.Dispatch.SwiftData
import Proof.Falcon.Receive

/-! # The receiver's pacing token is fixed

Even a saved state with no specification history has this property.
It follows from the actual writes to the receiver. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Sizes

variable {r r' : falcon.FalconReceiver} {now bytes psn : U64} {one ext : Bool}
  {v : falcon.FalconVerdict} {h : falcon.FalconDataHeader} {label : U32}

private theorem drained_token :
    Holds (falcon.drain_before r now) fun t => t.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.drain_before
  unwind
  all_goals rfl

private theorem pooled_token :
    Holds (falcon.add_to_pool r now bytes) fun t => t.2.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.add_to_pool
  unwind
  all_goals rfl

private theorem marked_token :
    Holds (falcon.mark_arrived r psn) fun t => t.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.mark_arrived
  follow
  all_goals rfl

private theorem acknowledged_token :
    Holds (falcon.acknowledge r ext) fun t => t.2.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.acknowledge
  refine Holds.bind fun x ran => ?_
  have fixed : x.1 = r := by
    split at ran
    · cases Completion.same ran; rfl
    · obtain ⟨_, _, eq⟩ := Completion.bound ran
      cases Completion.same eq; rfl
  refine Holds.pair ?_
  rw [fixed]
  follow
  all_goals rfl

private theorem answer_token :
    Holds (falcon.answer r v now one ext) fun t => t.2.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.answer
  follow
  all_goals first | rfl | exact acknowledged_token _ ‹falcon.acknowledge _ _ = ok _›

theorem held_token :
    Holds (falcon.on_ack_timer r now) fun t => t.2.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.on_ack_timer
  follow
  all_goals first
    | rfl
    | (have drained := drained_token _ ‹falcon.drain_before _ _ = ok _›
       exact (acknowledged_token _ ‹falcon.acknowledge _ _ = ok _›).trans drained)

theorem arrival_token :
    Holds (falcon.on_data r now bytes h label) fun t => t.2.ack_timer_payload = r.ack_timer_payload := by
  unfold falcon.on_data
  follow
  all_goals first
    | rfl
    | (have drained := drained_token _ ‹falcon.drain_before _ _ = ok _›
       first
       | exact drained
       | (have answered := answer_token _ ‹falcon.answer _ _ _ _ _ = ok _›
          exact answered.trans drained)
       | (have pool := pooled_token _ ‹falcon.add_to_pool _ _ _ = ok _›
          first
          | exact pool.trans drained
          | exact (answer_token _ ‹falcon.answer _ _ _ _ _ = ok _›).trans
              ((marked_token _ ‹falcon.mark_arrived _ _ = ok _›).trans (pool.trans drained))))

end DispatchProof.HostArm
