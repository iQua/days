import Proof.Accept.Validated

/-! # Data and replies of a Falcon sender at the initial cut

The ordinary data and TCP packets go through `carries`. The checks of
the other transports read their sender or selective receiver. For the
untyped Feedback case, the validator checks the actual sender kind. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf receiversOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

namespace Accepted

theorem separate_packets (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    HostArm.SeparatePackets im := by
  intro q mq carries s ms g mg flow h tag
  have active : OnSpec.Falcon.Active im := ⟨s, ms, g, mg, h, tag⟩
  have on : image.PacketKind.is_timer_token q.kind = ok false := by
    cases k : q.kind <;> simp [k, HostArm.forward, kindOf] at carries <;> rfl
  obtain ⟨_, admitted, senders, _⟩ := a.typed q mq on
  obtain ⟨stage, t, read, rfl⟩ := senders s ms g mg flow
  rw [tag] at read
  cases Start.same read
  have fit := a.fit q mq s ms g mg flow
  have other : ∀ u ∈ im.host_states.val, ∀ p, ReceiverAt u q.flow p → False := by
    rintro u mu p ⟨table, has, mem, id⟩
    obtain ⟨host, mh, gen, mgen, _, _, key, type, _⟩ := a.received u mu table has p mem
    cases a.single host mh gen mgen s ms g mg ((key.trans id).trans flow.symm)
    cases tag.symm.trans type
  have swift : dated q.kind ≠ true := by
    intro is
    obtain ⟨host, mh, gen, mgen, key, _, _, _, run⟩ := a.swifts q mq is
    cases a.single host mh gen mgen s ms g mg (key.trans flow.symm)
    unfold validate.swift.validate_packet at run
    rw [tag] at run
    cases Start.same run
  cases k : q.kind <;> simp [k, HostArm.forward, kindOf] at carries <;>
    simp [k, dated] at swift <;> simp [k, validate.senders.carries] at admitted <;> try rfl
  case Feedback =>
    have refused := a.falcons.feedback q mq k s ms g mg flow
    simp [tag, validate.senders.generic_feedback] at refused
  case RoceSelectiveAck | RoceSelectiveNack =>
    obtain ⟨u, mu, p, found, _⟩ := a.selectiveReplies active q mq (by simp [k])
    exact (other u mu p found).elim
  case RoceNsccAck =>
    obtain ⟨u, mu, p, _, found, _⟩ := a.acknowledgments q mq (by rw [k]; rfl)
    exact (other u mu p found).elim
  case HpccData | HpccAck | HpccNack =>
    rw [k] at fit
    obtain ⟨_, is, _⟩ := fit
    cases tag.symm.trans is
  all_goals
    rw [k] at fit
    rcases fit with ⟨_, fn, arg, peer, call, run⟩ | ⟨_, _, _, _, _, run⟩
    · obtain ⟨_, is, _⟩ := (RoceProof.packet_refines fn q g arg peer call).mp run
      cases tag.symm.trans is
    · unfold validate.selective.packet at run
      rw [tag] at run
      cases Start.same run

end Accepted

end DispatchProof.Accept
