import Proof.Time.Sequence

namespace ServiceProof

open Aeneas.Std Result EventProof TimeProof DaysExecutor

variable {s : Service} {before out : Children} {d a next last : U64} {S : StateFamily}
         {minimum : U64} {c : RustTime.image.RemoteChannel}

theorem service_channel_iff (sent : Sent s before d a next last out)
    (create : RustTime.image.RemoteChannel.for_packet_link_to s.link s.target minimum = ok (.Ok c))
    (image : SimulationImage S) (mark : Bool) (declared : link s.link ∈ image.links)
    (source : s.link.source = s.parent.target) (bytes : image.wireBytes (s.arrival a next).wire = s.bytes.val)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service) :
    ChannelCarries image s.parent.target.val (s.arrival a next).wire (serviceChannel c) ∧
    (ChannelAdvance image (wire s.parent mark) (s.arrival a next).wire (serviceChannel c) ↔
      8 * minimum.val * 1000000000 ≤
        serializationTimeNs s.bytes.val s.link.rate_bps.val * s.link.rate_bps.val) := by
  obtain ⟨_, channel, _⟩ := channel_valid _ _ _ _ create
  constructor
  · rw [channel]
    exact ⟨congrArg UScalar.val source, rfl, rfl, lane.symm⟩
  · rw [← channel_bound_iff _ _ _ _ _ _ _ create sent.1]
    have delay := congrArg RemoteChannel.minDelayNs channel
    change c.min_delay_ns.val = linkDelayNs (link s.link) minimum.val at delay
    rw [channel, delay]
    constructor
    · intro valid
      obtain ⟨_, _, _, _, _, advance⟩ := valid
      exact advance
    · intro bound
      have arrival := ((arrival_iff _ _ _ _).mp sent.1).2
      refine ⟨link s.link, declared, rfl, rfl, ?_, bound⟩
      change linkDelayNs (link s.link) minimum.val ≤ linkDelayNs (link s.link) (image.wireBytes (s.arrival a next).wire)
      rw [bytes]
      exact Nat.le_of_add_le_add_left (arrival ▸ bound)

/-- The earlier control child, if any, must have its own certificate.
    The completion is local. One actual channel certifies both the route
    and the time of the remaining service child. -/
theorem remote_children (sent : Sent s before d a next last out)
    (create : RustTime.image.RemoteChannel.for_packet_link_to s.link s.target minimum = ok (.Ok c))
    (image : SimulationImage S) (mark : Bool) (declared : link s.link ∈ image.links)
    (source : s.link.source = s.parent.target) (bytes : image.wireBytes (s.arrival a next).wire = s.bytes.val)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service)
    (present : serviceChannel c ∈ image.channels) (size : minimum.val ≤ s.bytes.val)
    (node : NodeDescriptor) (owner : node.id = s.parent.target.val)
    (result : TransitionResult S node.kind) (frame : Option Recorded)
    (children : result.children = (frame.toList ++ s.pair d a next).map Recorded.wire)
    (prior : ∀ r ∈ frame, r.wire.target ≠ node.id →
      ∃ k ∈ image.channels, ChannelCarries image node.id r.wire k ∧
        ChannelAdvance image (wire s.parent mark) r.wire k) :
    RemoteChildrenCertified image node (wire s.parent mark) result := by
  intro child mem remote
  rw [children] at mem
  obtain ⟨r, hit, rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp hit with earlier | here
  · exact prior r (by simpa using earlier) remote
  simp only [Service.pair, List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · exact (remote owner.symm).elim
  · obtain ⟨carries, advance⟩ := service_channel_iff sent create image mark declared source bytes lane
    rw [owner]
    exact ⟨_, present, carries, advance.mpr ((channel_bound_iff _ _ _ _ _ _ _ create sent.1).mp
      (channel_bound _ _ _ _ _ _ _ create sent.1 size))⟩

theorem resume_pair (s : Service) (d a next : U64) :
    resumeServicePair s.parent.target.val s.payload.val
      ((s.pair d a next).map Recorded.wire) = true := by
  simp [resumeServicePair, Service.pair, Service.done, Service.arrival, Recorded.wire,
    wire, kind]

theorem decision_iff (s : Service) (d a next : U64) (image : SimulationImage S)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service)
    {role : NodeKind} (result : TransitionResult S role) (frame : Option Recorded)
    (children : result.children = (frame.toList ++ s.pair d a next).map Recorded.wire)
    (prior : ∀ r ∈ frame, r.wire.kind = .remoteArrival ∧
      (image.packetIdentity r.wire.payload).kind.deliveryLane ≠ some .service) :
    ServiceDecisionChildrenMatch image result ↔
      result.decisions.map ServiceDecision.packet = [s.payload.val] := by
  have h1 : (s.done d).wire.kind = .txComplete := rfl
  have h2 : (s.arrival a next).wire.kind = .remoteArrival := rfl
  have p1 : (s.done d).wire.payload = s.payload.val := rfl
  have p2 : (s.arrival a next).wire.payload = s.payload.val := rfl
  rw [show result.decisions.map ServiceDecision.packet = [s.payload.val] ↔
    [s.payload.val] = result.decisions.map ServiceDecision.packet from eq_comm]
  cases frame with
  | none => simp [ServiceDecisionChildrenMatch, children, Service.pair, h1, h2, p1, p2, lane]
  | some r =>
    obtain ⟨control, other⟩ := prior r rfl
    simp [ServiceDecisionChildrenMatch, children, Service.pair, h1, h2, p1, p2, lane,
      control, other]

end ServiceProof
