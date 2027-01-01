import Proof.Dispatch.Loaded
import Proof.Dispatch.HeaderArrival
import Proof.Dispatch.HostReplies
import Proof.Dispatch.Paces
import Proof.Dispatch.SackAckArrival
import Proof.Dispatch.StageCourse

/-! # The remote arrival at a host in the assembly

`remote_arrival` gives `Open.remoteArrival` from the packet kinds (`Kind`). `Remote` lists what
the arm still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Neither the source nor the initial table can introduce Falcon packets
    into a run that uses the common dispatcher alone. -/
theorem OrdinaryImage.ordinary {net : RustTime.image.SimulationImage} (plain : OrdinaryImage net)
    {t : SwitchArm.Facts} (known : Given net t ∨ Edges.Fits net t) (wire : t.kind = .data ∨ t.kind = .feedback) :
    t.falcon = false := by
  have sender : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, (fixedOf g).2.isFalcon = false := by
    intro s host g mem
    have other := plain.senders s host g mem
    unfold fixedOf
    cases k : g.kind <;> first | rfl | exact (other _ k).elim
  rcases known with ⟨⟨q, mem, rfl⟩, _⟩ | fits
  · unfold Facts.original
    split <;> exact plain.initial q mem
  · have own := fits.2.2
    rcases wire with kind | kind <;> simp only [kind] at own
    · obtain ⟨s, host, g, mem, _, _, _, _, _, tag⟩ := own
      exact tag.symm.trans (sender s host g mem)
    · rcases own.1 with ⟨s, host, g, mem, _, _, tag⟩ | ⟨q, mem, _, _, tag⟩
      · exact tag.symm.trans (sender s host g mem)
      · exact tag.symm.trans (plain.initial q mem)

/-- The step of the arm in this run. -/
noncomputable def Setting.replies (r : Setting HeapT M A Y) : Replies (Role HostArm.Kept) :=
  hostReplies r.HPCC r.values.content r.values.carried

/-- **What `host_remote_arrival` still needs.** `alone` and `selecting` are the limits of the arm: an image has no
    HPCC with spraying, and a sprayed image has no Go-back-N pair. -/
structure Remote (r : Setting HeapT M A Y) : Prop where
  /-- Without port options no host in the image has a SACK table. -/
  plain : r.TRIM = false → ∀ h ∈ r.net.host_states.val, (scores h.tcp_receivers).isSome = false
  finite : r.image.stopTimeNs < U64.max
  alone : r.HPCC = true → r.SPRAY = false
  selecting : r.SPRAY = true → Selecting r.net
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  sprayer : Sprayer r.SPRAY r.net
  armed : r.image.armedTimers = armedTimers
  ordinary : TimerOwners r.image r.net
  /-- A TCP sender runs the congestion control that its flow asks for. -/
  controlled : Controlled r.net
  /-- A TCP receiver is at the target of its flow. -/
  aimed : Aimed r.image r.net
  segments : NonemptySegments r.net r.fits
  /-- A TCP flow has bytes to send. -/
  positive : Positive r.net
  /-- An image whose ports trim has a pair with selective recovery. -/
  pairs : r.image.trimming ≠ none → r.net.host_states.val.any (·.roce_selective.isSome) = true
  /-- No new packet has the id of a timer token. -/
  pinned : Pinned r.image r.net
  /-- A selective pair has no Go-back-N feedback and no Go-back-N receiver in the image. -/
  separate : Edges.Separate r.net
  /-- The sender of a compute stage has packets of 0 bytes. -/
  timers : EmptyTimers r.net
  /-- The size condition of the run is what the validator's channel check covers. -/
  sized : ∀ t, r.fits t ↔ Edges.Fits r.net t

/-- The senders of one host have different flows. -/
theorem _root_.DispatchProof.HostArm.OneSender.lone {net : RustTime.image.SimulationImage} (one : OneSender net) :
    ∀ h ∈ net.host_states.val, (h.generators.val.map (·.flow)).Nodup := by
  intro h mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  refine List.pairwise_iff_getElem.mpr fun p q inside inside' less eq => ?_
  simp only [List.length_map] at inside inside'
  simp only [List.getElem_map] at eq
  exact Nat.ne_of_lt less (one at' at' (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') eq).2

/-- What the start of a stage needs, in this run. -/
theorem Remote.starting (o : Remote r) (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) {d : Driver A Rust Y} {arm : model.TransitionHandler} {body : Body Rows}
    (run : InRun d r.image r.facts r.course r.values arm body r.During) :
    Starting r.SPRAY r.image r.net r.course r.values.identity r.During :=
  { nodes := given.count, small := given.small, tokens := given.steady, ordinary := o.ordinary, lone := given.one, sprayer := o.sprayer, timers := o.timers
    starts := fun there => mapped.opener listed (run.still there), pinned := o.pinned
    opening := run.opening }

/-- **The arm of a remote arrival at a host**, for `Open.remoteArrival`. -/
theorem remote_arrival (m : Machine r) {choice : Choice Rows}
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Remote r) :
    Shares r choice .HostRemoteArrival (Answers r.image (r.replies)) := by
  have once : ∀ {k input a plan plan' timer timer'}, r.replies k input a plan timer →
      r.replies k input a plan' timer' → plan = plan' ∧ timer = timer' := hostReplies_once
  refine ⟨Answers.protocol m.ids m.oracle, Answers.lawful once, fun w run => ?_⟩
  have returns := mapped.returns given listed
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have routed : ArrivalRoutes w.d r.HPCC r.SPRAY r.During :=
    arrival_routes (w.routed Into.host_arrival) still o.plain
  have fits : Fits r.image r.net r.During := ⟨given.arenas,
    fun h host g sender q kind => given.steady.pairs h host g sender _ (by simp only [tokenIn, fixedOf, kind]),
    fun h host g sender q kind => given.steady.pairs h host g sender _ (by simp only [tokenIn, fixedOf, kind]),
    OneSender.lone given.one⟩
  have begin' := o.starting given listed mapped run
  have includes : ∀ (i : Kind) {input a plan timer}, i.replies r.HPCC r.values.content r.values.carried .host input a plan timer →
      r.replies .host input a plan timer := fun i _ _ _ _ does => ⟨i, does⟩
  have each : ∀ i : Kind, HandlesCase w.buffer r.image (Answers r.image (r.replies)) r.values.marks .HostRemoteArrival
      (i.case r.HPCC) := by
    intro i x shown before n h a old children slot
    cases i with
    | plain => exact plain_data m.owned m.ids m.distinct routed listed (includes .plain) run fits w.buffer w.held w.rest
    | tcpData => exact tcp_data m.owned m.ids m.distinct routed listed returns begin' o.aimed o.segments o.sized (includes .tcpData) run fits w.buffer w.held w.rest
    | tcpAck =>
      exact tcp_ack m.owned m.ids m.distinct routed listed o.armed o.controlled (fun t => (o.sized t).2)
        (includes .tcpAck) once run fits begin' w.buffer w.held w.rest
    | sackAck =>
      exact sack_ack_arrival m.owned m.ids m.distinct routed listed o.armed o.positive (fun t => (o.sized t).2)
        (includes .sackAck) once run fits begin' w.buffer w.held w.rest
    | header => exact header_arrival m.owned m.ids m.distinct routed listed returns begin' o.pairs o.sized (includes .header) run fits w.buffer w.held w.rest
    | roceData =>
      exact roce_data m.owned m.ids m.distinct routed o.separate o.selecting listed returns begin' o.sized (includes .roceData) run fits
        w.buffer w.held w.rest
    | plainFeedback => exact tallied_feedback m.owned m.ids m.distinct routed (includes .plainFeedback) run fits once listed o.armed o.ordinary o.sized w.buffer w.held w.rest
    | roceFeedback =>
      exact roce_feedback m.owned m.ids m.distinct routed (includes .roceFeedback) once listed o.armed run fits o.separate
        o.selecting begin' o.sized
        w.buffer w.held w.rest
    | selectiveData =>
      exact selective_data m.owned m.ids m.distinct routed listed returns begin' o.sized (includes .selectiveData) run fits w.buffer w.held w.rest
    | selectiveFeedback =>
      exact selective_feedback m.owned m.ids m.distinct o.finite routed (includes .selectiveFeedback) once listed o.armed run fits begin' o.sized
        w.buffer w.held w.rest
    | hpccData =>
      intro this ⟨on, case⟩
      have calls : ArrivalRoutes w.d r.HPCC r.SPRAY r.During := routed
      rw [on] at calls
      exact hpcc_data m.owned m.ids m.distinct calls (o.alone on) o.separate listed returns begin' o.sized
        (fun does => includes .hpccData ⟨on, does⟩) run fits w.buffer w.held w.rest this case
    | hpccFeedback =>
      intro this ⟨on, case⟩
      have calls : ArrivalRoutes w.d r.HPCC r.SPRAY r.During := routed
      rw [on] at calls
      exact hpcc_feedback m.owned m.ids m.distinct calls (o.alone on) (fun does => includes .hpccFeedback ⟨on, does⟩) once listed o.armed
        run fits begin' o.sized w.buffer w.held w.rest this case
    | pause => exact pause_frame m.owned m.ids m.distinct routed listed (includes .pause) run fits given.steady w.buffer w.held w.rest
    | credit => exact credit_return m.owned m.ids m.distinct routed listed (includes .credit) run fits given.steady w.buffer w.held w.rest
    | notice =>
      exact stage_notice m.owned m.ids m.distinct routed given.count given.small listed given.steady given.one
        o.sprayer (fun there => mapped.opener listed (still there)) o.timers (fun t => (o.sized t).2)
        (includes .notice) run
        (fun there => given.filled (still there)) w.buffer w.held w.rest
  intro x shown before n h a old children slot
  refine arrivals routed w.buffer each ?_ (fun there stored => mapped.still listed run there stored)
  intro x s n a old y out e there role ran stored
  rcases w.common with plain | common
  · by_cases ordinary : falconPacket e.descriptor.kind = false
    · exact .inl ordinary
    by_cases timer : kindOf e.descriptor.kind = .rocePacingTimer
    · exact .inr timer
    have wire : (factsOf e.descriptor).kind = .data ∨ (factsOf e.descriptor).kind = .feedback := by
      cases k : e.descriptor.kind <;> simp [k, falconPacket, kindOf, factsOf] at ordinary timer ⊢
    have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by
      change (factsOf e.descriptor).kind ≠ _
      rcases wire with h | h <;> rw [h] <;> decide
    exact .inl (plain.ordinary ((run.fits there _ _ (identity_whole stored whole)).imp_right (o.sized _).mp) wire)
  · exact common role ran stored

end DispatchProof.Assembly
