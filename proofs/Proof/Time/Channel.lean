import Proof.Time.Link

namespace TimeProof

open Aeneas Aeneas.Std Result RustTime.time DaysExecutor

def ChannelResult
    (run : Result (core.result.Result RustTime.image.RemoteChannel TimeError))
    (l : RustTime.image.LinkDescriptor) (target bytes : U64) : Prop :=
  if l.rate_bps.val = 0 then run = ok (.Err .ZeroRate)
  else if U64.max < serializationTimeNs bytes.val l.rate_bps.val then
    run = ok (.Err .SerializationOverflow)
  else if U64.max < linkDelayNs (link l) bytes.val then run = ok (.Err .ArrivalOverflow)
  else ∃ t, run = ok (.Ok ⟨l.source, target, l.id, .RemoteArrival, t⟩) ∧
    t.val = linkDelayNs (link l) bytes.val

theorem channel_to_refines (l : RustTime.image.LinkDescriptor) (target bytes : U64) :
    ChannelResult (RustTime.image.RemoteChannel.for_packet_link_to l target bytes) l target bytes := by
  have delay := delay_ns_refines l bytes
  change Refines _ l.rate_bps.val (serializationTimeNs bytes.val l.rate_bps.val)
    (linkDelayNs (link l) bytes.val) at delay
  unfold Refines at delay
  unfold ChannelResult RustTime.image.RemoteChannel.for_packet_link_to
  split_ifs at delay ⊢
  all_goals try
    rw [delay]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  obtain ⟨t, h, eq⟩ := delay
  simp only [h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨t, rfl, eq⟩

theorem channel_refines (l : RustTime.image.LinkDescriptor) (bytes : U64) :
    ChannelResult (RustTime.image.RemoteChannel.for_packet_link l bytes) l l.target bytes :=
  channel_to_refines l l.target bytes

def serviceChannel (c : RustTime.image.RemoteChannel) : DaysExecutor.RemoteChannel :=
  let kind : DaysExecutor.EventKind := match c.event_kind with
    | .PacketArrival => .packetArrival
    | .TxReady => .txReady
    | .TxComplete => .txComplete
    | .RemoteArrival => .remoteArrival
    | .RetransmissionTimeout => .retransmissionTimeout
    | .PacingTimer => .pacingTimer
  ⟨c.source.val, c.target.val, c.link.val, kind, c.min_delay_ns.val, .service⟩

theorem channel_valid (l : RustTime.image.LinkDescriptor) (target bytes : U64)
    (c : RustTime.image.RemoteChannel)
    (run : RustTime.image.RemoteChannel.for_packet_link_to l target bytes = ok (.Ok c)) :
    0 < l.rate_bps.val ∧
    serviceChannel c = ⟨l.source.val, target.val, l.id.val, .remoteArrival,
      linkDelayNs (link l) bytes.val, .service⟩ ∧
    ∀ {State : StateFamily} (image : SimulationImage State),
      ChannelLinkValid image (serviceChannel c) (link l) := by
  have h := channel_to_refines l target bytes
  unfold ChannelResult at h
  split_ifs at h <;> simp [run] at h
  obtain ⟨time, eq, ht⟩ := h
  cases eq
  refine ⟨by omega, ?_, ?_⟩
  · rw [← ht]; rfl
  · intro State image
    rfl

theorem ceil_le (n d t : Nat) (positive : 0 < d) :
    ceilDiv n d ≤ t ↔ n ≤ t * d := by
  unfold ceilDiv
  by_cases exactDiv : n % d = 0
  · have mul := Nat.mod_add_div n d
    rw [exactDiv, Nat.zero_add, Nat.mul_comm] at mul
    rw [ite_eq_left exactDiv, Nat.add_zero]
    rw [← Nat.mul_le_mul_right_iff positive, mul]
  · rw [ite_eq_right exactDiv, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul positive]
    exact ⟨Nat.le_of_lt, fun h => Nat.lt_of_le_of_ne h fun eq => by
      rw [eq, Nat.mul_mod_left] at exactDiv; contradiction⟩

theorem channel_positive_iff (l : RustTime.image.LinkDescriptor) (target bytes : U64)
    (c : RustTime.image.RemoteChannel)
    (run : RustTime.image.RemoteChannel.for_packet_link_to l target bytes = ok (.Ok c)) :
    0 < c.min_delay_ns.val ↔ 0 < bytes.val ∨ 0 < l.propagation_ns.val := by
  obtain ⟨rate, eq, _⟩ := channel_valid l target bytes c run
  have delay := congrArg DaysExecutor.RemoteChannel.minDelayNs eq
  change c.min_delay_ns.val = serializationTimeNs bytes.val l.rate_bps.val + l.propagation_ns.val at delay
  have zero := ceil_le (8 * bytes.val * 1000000000) l.rate_bps.val 0 rate
  rw [delay, serializationTimeNs]
  rw [Nat.zero_mul] at zero
  omega

/-- Sharp minimum-delay test. An undersized packet may still lie in
    the same rounding interval as the configured minimum. -/
theorem channel_bound_iff (l : RustTime.image.LinkDescriptor) (target minimum bytes start : U64)
    (c : RustTime.image.RemoteChannel) (arrival : U64)
    (create : RustTime.image.RemoteChannel.for_packet_link_to l target minimum = ok (.Ok c))
    (deliver : l.arrival_time_ns start bytes = ok (.Ok arrival)) :
    start.val + c.min_delay_ns.val ≤ arrival.val ↔
      8 * minimum.val * 1000000000 ≤ serializationTimeNs bytes.val l.rate_bps.val * l.rate_bps.val := by
  obtain ⟨rate, eq, _⟩ := channel_valid l target minimum c create
  have delay := congrArg DaysExecutor.RemoteChannel.minDelayNs eq
  change c.min_delay_ns.val =
    serializationTimeNs minimum.val l.rate_bps.val + l.propagation_ns.val at delay
  obtain ⟨d, _, due, time⟩ := departure_refines l start bytes arrival deliver
  rw [delay, time, due, Nat.add_assoc, Nat.add_le_add_iff_left, Nat.add_le_add_iff_right]
  exact ceil_le _ _ _ rate

theorem channel_bound (l : RustTime.image.LinkDescriptor) (target minimum bytes start : U64)
    (c : RustTime.image.RemoteChannel) (arrival : U64)
    (create : RustTime.image.RemoteChannel.for_packet_link_to l target minimum = ok (.Ok c))
    (deliver : l.arrival_time_ns start bytes = ok (.Ok arrival))
    (size : minimum.val ≤ bytes.val) :
    start.val + c.min_delay_ns.val ≤ arrival.val := by
  apply (channel_bound_iff _ _ _ _ _ _ _ create deliver).mpr
  have rate := (channel_valid _ _ _ _ create).1
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 size)).trans
    ((ceil_le _ _ _ rate).mp (Nat.le_refl _))

/-- Service-only images. No assumption on endpoint declarations or
    uniqueness is needed for these two fields of StaticImageWellFormed. -/
theorem channel_image {State : StateFamily} (image : SimulationImage State)
    (built : ∀ c ∈ image.channels,
      ∃ (l : RustTime.image.LinkDescriptor) (target minimum : U64)
        (channel : RustTime.image.RemoteChannel),
        link l ∈ image.links ∧ serviceChannel channel = c ∧
        RustTime.image.RemoteChannel.for_packet_link_to l target minimum = ok (.Ok channel) ∧
        (0 < minimum.val ∨ 0 < l.propagation_ns.val)) :
    ChannelsReferenceDirectedLinks image ∧ PositiveChannelBounds image := by
  constructor
  · intro c member
    obtain ⟨l, target, minimum, channel, hit, rfl, run, _⟩ := built c member
    obtain ⟨_, eq, valid⟩ := channel_valid l target minimum channel run
    exact ⟨link l, hit, by rw [eq]; rfl, valid image, by rw [eq]⟩
  · intro c member
    obtain ⟨l, target, minimum, channel, _, rfl, run, pos⟩ := built c member
    exact (channel_positive_iff _ _ _ _ run).mpr pos

end TimeProof
