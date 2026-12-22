import Proof.Dispatch.Mapped
import Proof.Dispatch.HostReplies

/-! # The remote arrival at a host in the assembly

`remote_arrival` gives `Open.remoteArrival` from the proved packet kinds (`Kind`). `rest`
is the step of the packet kinds that have no case yet, and `Remote` lists what the arm
still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {selected : Into.Selected}

/-- The step of the arm in this run. -/
noncomputable def Setting.replies (r : Setting HeapT M A Y) (rest : Replies (Role HostArm.Kept)) : Replies (Role HostArm.Kept) :=
  hostReplies r.HPCC r.values.content r.values.carried rest

/-- **What `host_remote_arrival` still needs.** `plain` says for which runs the arm is proved. -/
structure Remote (m : Machine r selected) (rest : Replies (Role HostArm.Kept)) : Prop where
  plain : First r
  calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY)
  armed : r.image.armedTimers = armedTimers
  /-- A TCP sender runs the congestion control that its flow asks for. -/
  controlled : Controlled r.net
  /-- The token of a queue pair is no packet for later, for RoCE and for HPCC. -/
  tokens : ∀ h ∈ r.net.host_states.val, ∀ g ∈ h.generators.val, ∀ q, g.kind = .Roce q →
    ¬Deferred (r.image.packetIdentity q.pacing_timer_payload.val).kind
  hpcc_tokens : ∀ h ∈ r.net.host_states.val, ∀ g ∈ h.generators.val, ∀ q, g.kind = .Hpcc q →
    ¬Deferred (r.image.packetIdentity q.pacing_timer_payload.val).kind
  /-- No flow of the run is a stage of a collective. -/
  unstaged : ∀ {x s}, r.During x s → ∀ h ∈ states x.hosts, ∀ o ∈ h.stages.val, o = none
  bounded : Bounded r.net r.fits
  /-- Go-back-N feedback reaches a pair without a selective record. -/
  bare : ∀ {x s}, r.During x s → ∀ b ∈ s.pending, Arrives b → ∀ {e header nack}, packets x b.payload = some e →
    Says e.descriptor.kind header nack → ∀ n ∈ r.image.nodes, n.id = b.target →
      ∀ {h}, (states x.hosts)[n.stateSlot]? = some h → Bare h.roce_selective e.descriptor.flow
  /-- The timer of a selective pair runs while data is in flight. -/
  timed : ∀ {x s}, r.During x s → ∀ h ∈ states x.hosts, ∀ g ∈ h.generators.val, ∀ q w back, g.kind = .Roce q →
    scalar.selective.find_sender_mut h.roce_selective g.flow = ok (some w, back) → Timed q w
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostRemoteArrival a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t
  others : Remaining r.HPCC r.values.content rest
  /-- The packets of a kind without a case. -/
  left : InRun r.d r.image r.facts r.course r.values .HostRemoteArrival (Answers r.image (r.replies rest)) r.During →
    HandlesCase m.buffer r.image (Answers r.image (r.replies rest)) r.values.marks .HostRemoteArrival (Leftover r.HPCC)

/-- The senders of one host have different flows. -/
theorem _root_.DispatchProof.HostArm.OneSender.lone {net : RustTime.image.SimulationImage} (one : OneSender net) :
    ∀ h ∈ net.host_states.val, (h.generators.val.map (·.flow)).Nodup := by
  intro h mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  refine List.pairwise_iff_getElem.mpr fun p q inside inside' less eq => ?_
  simp only [List.length_map] at inside inside'
  simp only [List.getElem_map] at eq
  exact Nat.ne_of_lt less (one at' at' (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') eq).2

/-- **The arm of a remote arrival at a host**, for `Open.remoteArrival`. -/
theorem remote_arrival {m : Machine r selected} {choice : Choice Rows} {rest : Replies (Role HostArm.Kept)}
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Remote m rest) :
    Proves m choice .HostRemoteArrival (Answers r.image (r.replies rest)) := by
  have once : ∀ {k input a plan plan' timer timer'}, r.replies rest k input a plan timer →
      r.replies rest k input a plan' timer' → plan = plan' ∧ timer = timer' := hostReplies_once o.others
  refine ⟨Answers.protocol m.ids m.oracle, Answers.lawful once, fun run => ?_⟩
  have returns := mapped.returns given listed
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have fits : Fits r.image r.net r.During := ⟨given.arenas, o.tokens, o.hpcc_tokens, OneSender.lone given.one, o.unstaged⟩
  have includes : ∀ (i : Kind) {input a plan timer}, i.replies r.HPCC r.values.content r.values.carried .host input a plan timer →
      r.replies rest .host input a plan timer := fun i _ _ _ _ does => .inl ⟨i, does⟩
  have each : ∀ i : Kind, HandlesCase m.buffer r.image (Answers r.image (r.replies rest)) r.values.marks .HostRemoteArrival
      (i.case r.HPCC) := by
    intro i x shown before n h a old children slot
    cases i with
    | plain => exact plain_data m.owned m.ids m.distinct o.calls listed (includes .plain) run fits m.buffer rfl rfl
    | dcqcn => exact dcqcn_data m.owned m.ids m.distinct o.calls listed returns o.sized (includes .dcqcn) run fits m.buffer rfl rfl
    | tcpData => exact tcp_data m.owned m.ids m.distinct o.calls listed returns o.sized (includes .tcpData) run fits m.buffer rfl rfl
    | tcpAck =>
      have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := o.calls
      have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
      rw [o.plain.spray] at calls
      rw [facts] at run sized
      exact tcp_ack m.owned m.ids m.distinct calls listed returns o.armed given.one o.controlled
        (fun there => mapped.sender listed (still there)) sized
        (includes .tcpAck) once run fits m.buffer rfl rfl
    | roceData =>
      exact roce_data m.owned m.ids m.distinct o.calls o.bounded listed returns o.sized (includes .roceData) run fits
        m.buffer rfl rfl
    | plainFeedback => exact tallied_feedback m.owned m.ids m.distinct o.calls (includes .plainFeedback) run fits once listed o.armed m.buffer rfl rfl
    | cnp => exact cnp_arrival m.owned m.ids m.distinct o.calls (includes .cnp) run fits once listed o.armed m.buffer rfl rfl
    | roceFeedback =>
      exact roce_feedback m.owned m.ids m.distinct o.calls (includes .roceFeedback) once listed o.armed run fits o.bounded o.bare
        m.buffer rfl rfl
    | selectiveData =>
      exact selective_data m.owned m.ids m.distinct o.calls listed returns o.sized (includes .selectiveData) run fits m.buffer rfl rfl
    | selectiveFeedback =>
      exact selective_feedback m.owned m.ids m.distinct o.calls (includes .selectiveFeedback) once listed o.armed o.timed run fits
        m.buffer rfl rfl
    | hpccData =>
      intro this ⟨on, case⟩
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := o.calls
      rw [on] at calls
      exact hpcc_data m.owned m.ids m.distinct calls o.bounded listed returns o.sized
        (fun does => includes .hpccData ⟨on, does⟩) run fits m.buffer rfl rfl this case
    | hpccFeedback =>
      intro this ⟨on, case⟩
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := o.calls
      rw [on] at calls
      exact hpcc_feedback m.owned m.ids m.distinct calls (fun does => includes .hpccFeedback ⟨on, does⟩) once listed o.armed
        run fits o.bounded m.buffer rfl rfl this case
  intro x shown before n h a old children slot
  exact arrivals o.calls m.buffer each (o.left run)

end DispatchProof.Assembly
