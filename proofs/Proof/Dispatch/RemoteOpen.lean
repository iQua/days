import Proof.Dispatch.Mapped
import Proof.Dispatch.HostReplies
import Proof.Dispatch.Paces
import Proof.Dispatch.StageCourse

/-! # The remote arrival at a host in the assembly

`remote_arrival` gives `Open.remoteArrival` from the packet kinds (`Kind`). `Remote` lists what
the arm still needs. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- The step of the arm in this run. -/
noncomputable def Setting.replies (r : Setting HeapT M A Y) : Replies (Role HostArm.Kept) :=
  hostReplies r.HPCC r.values.content r.values.carried

/-- **What `host_remote_arrival` still needs.** `plain` says for which runs the arm is proved. -/
structure Remote (r : Setting HeapT M A Y) : Prop where
  plain : First r
  armed : r.image.armedTimers = armedTimers
  /-- A TCP sender runs the congestion control that its flow asks for. -/
  controlled : Controlled r.net
  /-- No stage is at a host that a TCP packet reaches, and TCP data reaches its receiver. -/
  unstaged : TcpUnstaged r.image r.During
  heard : TcpHeard r.During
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

/-- **The arm of a remote arrival at a host**, for `Open.remoteArrival`. -/
theorem remote_arrival {m : Machine r} {choice : Choice Rows}
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (staffed : Staffed r.net) (o : Remote r) :
    Proves m choice .HostRemoteArrival (Answers r.image (r.replies)) := by
  have once : ∀ {k input a plan plan' timer timer'}, r.replies k input a plan timer →
      r.replies k input a plan' timer' → plan = plan' ∧ timer = timer' := hostReplies_once
  refine ⟨Answers.protocol m.ids m.oracle, Answers.lawful once, fun run => ?_⟩
  have routed : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := Into.host_arrival m.enters
  have returns := mapped.returns given listed
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have fits : Fits r.image r.net r.During := ⟨given.arenas,
    fun h host g sender q kind => given.steady h host g sender _ (by simp only [tokenOf, fixedOf, kind]),
    fun h host g sender q kind => given.steady h host g sender _ (by simp only [tokenOf, fixedOf, kind]),
    OneSender.lone given.one⟩
  have begin' : Starting r.image r.net r.course r.values.identity r.During :=
    { nodes := given.count, small := given.small, tokens := given.steady, lone := given.one, plain := staffed.plain, timers := o.timers
      starts := fun there => mapped.opener listed (still there) }
  have includes : ∀ (i : Kind) {input a plan timer}, i.replies r.HPCC r.values.content r.values.carried .host input a plan timer →
      r.replies .host input a plan timer := fun i _ _ _ _ does => ⟨i, does⟩
  have each : ∀ i : Kind, HandlesCase m.buffer r.image (Answers r.image (r.replies)) r.values.marks .HostRemoteArrival
      (i.case r.HPCC) := by
    intro i x shown before n h a old children slot
    cases i with
    | plain => exact plain_data m.owned m.ids m.distinct routed listed (includes .plain) run fits m.buffer rfl rfl
    | dcqcn => exact dcqcn_data m.owned m.ids m.distinct routed listed returns o.sized (includes .dcqcn) run fits m.buffer rfl rfl
    | tcpData => exact tcp_data m.owned m.ids m.distinct routed listed returns o.sized (includes .tcpData) run fits o.unstaged o.heard m.buffer rfl rfl
    | tcpAck =>
      have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := routed
      rw [o.plain.spray] at calls
      rw [facts] at run
      exact tcp_ack m.owned m.ids m.distinct calls listed returns o.armed given.one o.controlled
        (fun there => mapped.sender listed (still there)) (fun t => (o.sized t).2)
        (includes .tcpAck) once run fits o.unstaged m.buffer rfl rfl
    | roceData =>
      exact roce_data m.owned m.ids m.distinct routed o.separate listed returns begin' o.sized (includes .roceData) run fits
        m.buffer rfl rfl
    | plainFeedback => exact tallied_feedback m.owned m.ids m.distinct routed (includes .plainFeedback) run fits once listed o.armed m.buffer rfl rfl
    | cnp => exact cnp_arrival m.owned m.ids m.distinct routed (includes .cnp) run fits once listed o.armed m.buffer rfl rfl
    | roceFeedback =>
      exact roce_feedback m.owned m.ids m.distinct routed (includes .roceFeedback) once listed o.armed run fits o.separate begin' o.sized
        m.buffer rfl rfl
    | selectiveData =>
      exact selective_data m.owned m.ids m.distinct routed listed returns begin' o.sized (includes .selectiveData) run fits m.buffer rfl rfl
    | selectiveFeedback =>
      exact selective_feedback m.owned m.ids m.distinct routed (includes .selectiveFeedback) once listed o.armed run fits begin' o.sized
        m.buffer rfl rfl
    | hpccData =>
      intro this ⟨on, case⟩
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := routed
      rw [on] at calls
      exact hpcc_data m.owned m.ids m.distinct calls o.separate listed returns begin' o.sized
        (fun does => includes .hpccData ⟨on, does⟩) run fits m.buffer rfl rfl this case
    | hpccFeedback =>
      intro this ⟨on, case⟩
      have calls : Routes r.d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival r.HPCC r.SPRAY) := routed
      rw [on] at calls
      exact hpcc_feedback m.owned m.ids m.distinct calls (fun does => includes .hpccFeedback ⟨on, does⟩) once listed o.armed
        run fits begin' o.sized m.buffer rfl rfl this case
    | pause => exact pause_frame m.owned m.ids m.distinct routed listed (includes .pause) run fits given.steady m.buffer rfl rfl
    | credit => exact credit_return m.owned m.ids m.distinct routed listed (includes .credit) run fits given.steady m.buffer rfl rfl
    | notice =>
      exact stage_notice m.owned m.ids m.distinct routed given.count given.small listed given.steady given.one
        (fun there => mapped.opener listed (still there)) o.timers (fun t => (o.sized t).2) (includes .notice) run
        (fun there => given.filled (still there)) m.buffer rfl rfl
  intro x shown before n h a old children slot
  exact arrivals routed m.buffer each (fun there stored => mapped.still listed run there stored) fun there mem => by
    intro _ _ _ _ sender stage
    exact staffed.plain_here (still there) mem sender stage

end DispatchProof.Assembly
