import Proof.Dispatch.ArrivalLaws
import Proof.Bisect
import Proof.Dispatch.CreditLaws
import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.HpccLaws
import Proof.Dispatch.PauseLaws
import Proof.Dispatch.ReceiverLaws
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.SelectiveFeedback
import Proof.Dispatch.SelectiveLaws
import Proof.Dispatch.StageLaws
import Proof.Dispatch.TcpAckArrival
import Proof.Dispatch.TcpArrival

/-! # The packet kinds of `host_remote_arrival` together

Each packet kind has its own step (`…Replies`) and its own theorem (`HandlesCase`). The
arm needs one step for all of them. `hostReplies` is that step. The packet that the run
brings and the state of the host choose the kind (`Kind.takes`), so the step stays a
function (`hostReplies_once`). Every packet has a kind (`Kind.every`), except the token of a
timer. No token arrives, because it has no course. `arrivals` makes the arm from its cases. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits} {HPCC : Bool}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The packet kinds of `host_remote_arrival`. -/
inductive Kind
  | plain | dcqcn | tcpData | tcpAck | roceData | plainFeedback | cnp | roceFeedback | selectiveData | selectiveFeedback
  | hpccData | hpccFeedback | pause | credit | notice

/-- The step of each kind. HPCC packets have their own step only in a run with HPCC. -/
def Kind.replies (HPCC : Bool) (sent : Sent) (carried : Carried) : Kind → Replies (Role Kept)
  | .plain => plainReplies HPCC sent
  | .dcqcn => dcqcnReplies sent
  | .tcpData => tcpDataReplies sent
  | .tcpAck => tcpAckReplies sent
  | .roceData => roceDataReplies sent
  | .plainFeedback => feedbackReplies HPCC sent
  | .cnp => cnpReplies sent
  | .roceFeedback => pairReplies sent carried roceHears
  | .selectiveData => selectiveDataReplies sent
  | .selectiveFeedback => pairReplies sent carried selectiveHears
  | .hpccData => fun k input a plan timer => HPCC = true ∧ hpccDataReplies sent carried k input a plan timer
  | .hpccFeedback => fun k input a plan timer => HPCC = true ∧ pairReplies sent carried hpccHears k input a plan timer
  | .pause => pauseReplies sent
  | .credit => creditReplies sent
  | .notice => noticeReplies sent

/-- **Which packet is of this kind**, at a host in this state. -/
def Kind.takes (HPCC : Bool) : Kind → RustTime.image.PacketDescriptor → RustTime.image.HostState → Prop
  | .plain, p, s => PlainKind HPCC p.kind ∧ (p.kind = .Data → Unwatched s.dcqcn_receivers p.flow)
  | .dcqcn, p, s => p.kind = .Data ∧ ∃ rs position, s.dcqcn_receivers = some rs ∧
      scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs p.flow = ok (some position)
  | .tcpData, p, _ => ∃ header, p.kind = .TcpData header
  | .tcpAck, p, _ => ∃ header, p.kind = .TcpAck header
  | .roceData, p, s => (∃ header, p.kind = .RoceData header) ∧ Unselective s.roce_selective p.flow
  | .plainFeedback, p, s => Tallied HPCC s.roce_selective.isSome p.kind
  | .cnp, p, _ => ∃ header, p.kind = .DcqcnCnp header
  | .roceFeedback, p, _ => ∃ header nack, Says p.kind header nack
  | .selectiveData, p, s => (∃ header, p.kind = .RoceData header) ∧
      ∃ sel position r, s.roce_selective = some sel ∧ Selects sel p.flow position r
  | .selectiveFeedback, p, s => (∃ said : SelectiveSaid, p.kind = said.kind) ∧ s.roce_selective ≠ none
  | .hpccData, p, _ => HPCC = true ∧ ∃ header, p.kind = .HpccData header
  | .hpccFeedback, p, _ => HPCC = true ∧ ∃ header nack, HpccSays p.kind header nack
  | .pause, p, _ => ∃ header, p.kind = .Pfc header
  | .credit, p, _ => ∃ header, p.kind = .CreditReturn header
  | .notice, p, _ => p.kind = .StageNotify

/-- A packet is of one kind only. -/
theorem Kind.takes_once {i j : Kind} {p : RustTime.image.PacketDescriptor} {s : RustTime.image.HostState}
    (one : i.takes HPCC p s) (two : j.takes HPCC p s) : i = j := by
  cases i <;> cases j <;> first
    | rfl
    | exact absurd ((PlainKind.data (And.left one)).symm.trans (Tallied.feedback two).1) (by simp)
    | exact absurd ((PlainKind.data (And.left two)).symm.trans (Tallied.feedback one).1) (by simp)
    | (obtain ⟨⟨said, kind⟩, has⟩ := one
       change Tallied HPCC _ p.kind at two
       rw [kind] at two
       have none' : s.roce_selective.isSome = false := by cases said <;> exact two
       exact absurd (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp none')) has)
    | (obtain ⟨⟨said, kind⟩, has⟩ := two
       change Tallied HPCC _ p.kind at one
       rw [kind] at one
       have none' : s.roce_selective.isSome = false := by cases said <;> exact one
       exact absurd (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp none')) has)
    | (obtain ⟨_, free⟩ := one
       obtain ⟨data, rs, position, has, first⟩ := two
       have := (free data rs has).symm.trans first
       simp at this)
    | (obtain ⟨_, free⟩ := two
       obtain ⟨data, rs, position, has, first⟩ := one
       have := (free data rs has).symm.trans first
       simp at this)
    | (obtain ⟨_, free⟩ := one
       obtain ⟨_, sel, position, r, has, chosen⟩ := two
       have := (free sel has).symm.trans chosen.1
       simp at this)
    | (obtain ⟨_, free⟩ := two
       obtain ⟨_, sel, position, r, has, chosen⟩ := one
       have := (free sel has).symm.trans chosen.1
       simp at this)
    | (exfalso
       obtain ⟨⟨said, one⟩, has⟩ := one
       cases said <;> simp only [Kind.takes, Says, HpccSays, SelectiveSaid.kind] at one two <;> grind [PlainKind, Tallied])
    | (exfalso
       obtain ⟨⟨said, two⟩, has⟩ := two
       cases said <;> simp only [Kind.takes, Says, HpccSays, SelectiveSaid.kind] at one two <;> grind [PlainKind, Tallied])
    | (exfalso
       simp only [Kind.takes, Says, HpccSays] at one two
       grind [PlainKind, Tallied])

/-- The step of a kind is about a packet of this kind. -/
theorem Kind.brings {sent : Sent} {carried : Carried} {i : Kind} {input : RoleState (family (Role Kept)) .host} {a : Raw} {plan : Plan Kept}
    {timer : Option ArmedTimer} (does : i.replies HPCC sent carried .host input a plan timer) :
    ∃ p, Brings sent a p ∧ i.takes HPCC p input.privateState.rest.state := by
  cases i with
  | plain => obtain ⟨p, _, came, kind, free, _⟩ := does; exact ⟨p, came, kind, free⟩
  | dcqcn =>
    obtain ⟨p, rs, position, _, _, _, _, _, _, _, _, _, came, kind, has, first, _⟩ := does
    exact ⟨p, came, kind, rs, position, has, first⟩
  | tcpData =>
    obtain ⟨p, header, _, _, _, _, _, takes, _⟩ := does
    cases takes with
    | takes came kind => exact ⟨p, came, header, kind⟩
  | tcpAck =>
    obtain ⟨_, _, _, _, _, _, _, _, _, credits, _⟩ := does
    cases credits with
    | rests hears | sends hears => exact ⟨_, hears.brought, _, hears.kind⟩
  | roceData =>
    obtain ⟨p, header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, free, _⟩ := does
    exact ⟨p, came, ⟨header, kind⟩, free⟩
  | plainFeedback => obtain ⟨p, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, kind⟩
  | cnp => obtain ⟨header, p, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, header, kind⟩
  | roceFeedback =>
    obtain ⟨p, _, _, _, _, _, _, _, _, _, came, _, _, _, ⟨header, nack, _, _, _, _, _, _, kind, _⟩, _⟩ := does
    exact ⟨p, came, header, nack, kind⟩
  | selectiveData =>
    obtain ⟨p, header, sel, position, r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, has, chosen, _⟩ := does
    exact ⟨p, came, ⟨header, kind⟩, sel, position, r, has, chosen⟩
  | selectiveFeedback =>
    obtain ⟨p, _, _, _, _, _, _, _, _, _, came, _, _, _, hears, _⟩ := does
    have has := selectiveHears_has hears
    obtain ⟨said, _, _, _, _, _, _, _, _, kind, _⟩ := hears
    exact ⟨p, came, ⟨said, kind⟩, has⟩
  | hpccData => obtain ⟨on, p, header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, on, header, kind⟩
  | hpccFeedback =>
    obtain ⟨on, p, _, _, _, _, _, _, _, _, _, came, _, _, _, ⟨header, nack, _, _, _, _, _, _, _, _, _, _, _, kind, _⟩, _⟩ := does
    exact ⟨p, came, on, header, nack, kind⟩
  | pause => obtain ⟨p, _, _, _, _, _, came, _, ⟨header, _, _, kind, _⟩, _⟩ := does; exact ⟨p, came, header, kind⟩
  | credit => obtain ⟨p, _, _, _, _, _, came, _, ⟨header, _, _, kind, _⟩, _⟩ := does; exact ⟨p, came, header, kind⟩
  | notice => obtain ⟨p, _, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, kind⟩

/-- The state and the event fix the step of each kind. -/
theorem Kind.once {sent : Sent} {carried : Carried} (i : Kind) {k input a plan plan' timer timer'}
    (one : i.replies HPCC sent carried k input a plan timer) (two : i.replies HPCC sent carried k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases i with
  | plain => exact plain_once one two
  | dcqcn => exact dcqcn_data_once one two
  | tcpData => exact tcp_data_once one two
  | tcpAck => exact tcp_ack_once one two
  | roceData => exact roce_data_once one two
  | plainFeedback => exact feedback_once one two
  | cnp => exact cnp_once one two
  | roceFeedback => exact pairReplies_once (hears := roceHears) roceHears_once one two
  | selectiveData => exact selective_data_once one two
  | selectiveFeedback => exact pairReplies_once (hears := selectiveHears) selectiveHears_once one two
  | hpccData => exact hpcc_data_once one.2 two.2
  | hpccFeedback => exact pairReplies_once (hears := hpccHears) hpccHears_once one.2 two.2
  | pause => exact pause_once one two
  | credit => exact credit_once one two
  | notice => exact notice_once two one

theorem Kind.host {sent : Sent} {carried : Carried} {i : Kind} {input a plan timer} :
    ¬i.replies HPCC sent carried .switch input a plan timer := by
  cases i <;> first | exact id | exact And.right

/-- **What an arriving packet does to a host**: the step of its kind. -/
def hostReplies (HPCC : Bool) (sent : Sent) (carried : Carried) : Replies (Role Kept) :=
    fun k input a plan timer => ∃ i : Kind, i.replies HPCC sent carried k input a plan timer

/-- **The state and the event fix the step of the arm.** -/
theorem hostReplies_once {sent : Sent} {carried : Carried} {k input a plan plan' timer timer'}
    (one : hostReplies HPCC sent carried k input a plan timer) (two : hostReplies HPCC sent carried k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  obtain ⟨i, one⟩ := one
  obtain ⟨j, two⟩ := two
  cases k with
  | switch => exact absurd one Kind.host
  | host =>
    obtain ⟨p, came, takes⟩ := Kind.brings one
    obtain ⟨q, came2, takes2⟩ := Kind.brings two
    obtain rfl := came.once came2
    obtain rfl := Kind.takes_once takes takes2
    exact i.once one two

/-- The event brings a packet of this kind. The cases of the arm use these predicates. -/
def Kind.case (HPCC : Bool) : Kind → Rust → RustTime.image.NodeDescriptor → Raw → Prop
  | .plain => PlainData HPCC
  | .dcqcn => DcqcnData
  | .tcpData => TcpData
  | .tcpAck => TcpAck
  | .roceData => RoceData
  | .plainFeedback => TalliedFeedback HPCC
  | .cnp => Cnp
  | .roceFeedback => Feedback
  | .selectiveData => SelectiveData
  | .selectiveFeedback => SelectiveFeedback
  | .hpccData => fun x n a => HPCC = true ∧ HpccData x n a
  | .hpccFeedback => fun x n a => HPCC = true ∧ HpccFeedback x n a
  | .pause => Pauses
  | .credit => Repays
  | .notice => Notifies

/-- **The search of a flow in a table returns.** -/
theorem position_total {T : Type} {inst : scalar.OfFlow T} (reads : ∀ t, ∃ f, inst.flow t = ok f) (items : Slice T)
    (flow : event.FlowId) : ∃ found, scalar.flow_position inst items flow = ok found ∧
      ∀ p, found = some p → p.val < items.val.length := by
  have loop : ∀ n : Nat, ∀ low high : Usize, high.val - low.val = n → low.val ≤ high.val → high.val ≤ items.val.length →
      ∃ l : Usize, scalar.flow_position_loop inst items flow low high = ok (flow, l) ∧ l.val ≤ items.val.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro low high size order inside
    rw [scalar.flow_position_loop]
    by_cases more : low < high
    · obtain ⟨d, half, mid, next, sub, div, add, inc, least, most, after⟩ := Protocols.midpoint (lo := low) (hi := high) more
      obtain ⟨t, at', _⟩ := Protocols.success (Slice.index_usize_spec items mid (by scalar_tac))
      obtain ⟨f, is⟩ := reads t
      simp only [more, ite_true, sub, div, add, at', is, bind_ok, bind_tc_ok]
      split
      · simp only [inc, bind_ok, bind_tc_ok]
        exact ih _ (by omega) next high rfl (by omega) inside
      · exact ih _ (by omega) low mid rfl least (by omega)
    · simp only [more, ite_false]
      exact ⟨low, rfl, by omega⟩
  obtain ⟨l, run, bounded⟩ := loop _ 0#usize (Slice.len items) rfl (by simp) (by simp)
  unfold scalar.flow_position
  simp only [run, bind_ok, bind_tc_ok, uncurry]
  by_cases more : l < Slice.len items
  · obtain ⟨t, at', _⟩ := Protocols.success (Slice.index_usize_spec items l (by simpa using more))
    obtain ⟨f, is⟩ := reads t
    simp only [more, ite_true, at', is, bind_ok, bind_tc_ok, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
    by_cases same : f = flow
    · refine ⟨some l, by simp [same], fun p is => ?_⟩
      cases is; simpa using more
    · exact ⟨none, by simp [same], by simp⟩
  · exact ⟨none, by simp only [more, ite_false], by simp⟩

/-- **Every packet has a kind**, except the token of a timer. -/
theorem Kind.every (HPCC : Bool) (p : RustTime.image.PacketDescriptor) (s : RustTime.image.HostState) :
    (∃ i : Kind, i.takes HPCC p s) ∨ kindOf p.kind = .rocePacingTimer := by
  cases kind : p.kind with
  | RocePacingTimer | SwiftPacingTimer | SwiftDrainTimer | HpccPacingTimer => exact .inr rfl
  | StageNotify =>
    exact .inl ⟨.notice, kind⟩
  | Data =>
    refine .inl ?_
    cases has : s.dcqcn_receivers with
    | none => exact ⟨.plain, by rw [kind]; trivial, fun _ rs is => by rw [has] at is; cases is⟩
    | some rs =>
      obtain ⟨found, run, _⟩ := position_total (inst := image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow)
        (fun t => ⟨t.flow, rfl⟩) rs p.flow
      cases found with
      | none => exact ⟨.plain, by rw [kind]; trivial, fun _ rs' is => by rw [has] at is; cases is; exact run⟩
      | some position => exact ⟨.dcqcn, kind, rs, position, has, run⟩
  | RoceData header =>
    refine .inl ?_
    cases has : s.roce_selective with
    | none => exact ⟨.roceData, ⟨header, kind⟩, fun sel is => by rw [has] at is; cases is⟩
    | some sel =>
      obtain ⟨found, run, inside⟩ := position_total
        (inst := roce_selective.RoceSelectiveReceiverState.Insts.Days_executorScalarOfFlow)
        (fun t => ⟨t.flow, rfl⟩) sel.receivers p.flow
      cases found with
      | none => exact ⟨.roceData, ⟨header, kind⟩, fun sel' is => by rw [has] at is; cases is; exact run⟩
      | some position =>
        exact ⟨.selectiveData, ⟨header, kind⟩, sel, position, _, has, run, List.getElem?_eq_getElem (inside _ rfl)⟩
  | TcpData header => exact .inl ⟨.tcpData, header, kind⟩
  | TcpAck header => exact .inl ⟨.tcpAck, header, kind⟩
  | DcqcnCnp header => exact .inl ⟨.cnp, header, kind⟩
  | Pfc header => exact .inl ⟨.pause, header, kind⟩
  | CreditReturn header => exact .inl ⟨.credit, header, kind⟩
  | RoceAck header => exact .inl ⟨.roceFeedback, header, false, kind⟩
  | RoceNack header => exact .inl ⟨.roceFeedback, header, true, kind⟩
  | SwiftData header | RoceTrimmed header => exact .inl ⟨.plain, by rw [kind]; trivial, fun data => by rw [kind] at data; cases data⟩
  | Feedback | SwiftAck header | SwiftNack header | SwiftResourceNack header | RoceNsccAck header | TcpSackAck header =>
    exact .inl ⟨.plainFeedback, by change Tallied HPCC _ p.kind; rw [kind]; trivial⟩
  | RoceSelectiveAck header =>
    cases has : s.roce_selective with
    | none => exact .inl ⟨.plainFeedback, by change Tallied HPCC _ p.kind; rw [kind, has]; rfl⟩
    | some sel => exact .inl ⟨.selectiveFeedback, ⟨.ack header, kind⟩, by simp [has]⟩
  | RoceSelectiveNack header =>
    cases has : s.roce_selective with
    | none => exact .inl ⟨.plainFeedback, by change Tallied HPCC _ p.kind; rw [kind, has]; rfl⟩
    | some sel => exact .inl ⟨.selectiveFeedback, ⟨.nack header, kind⟩, by simp [has]⟩
  | HpccData header =>
    cases HPCC with
    | false => exact .inl ⟨.plain, by rw [kind]; rfl, fun data => by rw [kind] at data; cases data⟩
    | true => exact .inl ⟨.hpccData, rfl, header, kind⟩
  | HpccAck header =>
    cases HPCC with
    | false => exact .inl ⟨.plainFeedback, by change Tallied false _ p.kind; rw [kind]; rfl⟩
    | true => exact .inl ⟨.hpccFeedback, rfl, header, false, kind⟩
  | HpccNack header =>
    cases HPCC with
    | false => exact .inl ⟨.plainFeedback, by change Tallied false _ p.kind; rw [kind]; rfl⟩
    | true => exact .inl ⟨.hpccFeedback, rfl, header, true, kind⟩

theorem Kind.case_of {i : Kind} {x : Rust} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {s : RustTime.image.HostState}
    (stored : packets x a.payload.val = some e) (host : (states x.hosts)[n.state_slot.val]? = some s)
    (takes : i.takes HPCC e.descriptor s) : i.case HPCC x n a := by
  cases i with
  | plain => exact ⟨e, s, stored, takes.1, host, takes.2⟩
  | dcqcn => obtain ⟨kind, rs, position, has, first⟩ := takes; exact ⟨e, s, rs, position, stored, kind, host, has, first⟩
  | tcpData => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | tcpAck => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | roceData => obtain ⟨⟨header, kind⟩, free⟩ := takes; exact ⟨e, header, s, stored, kind, host, free⟩
  | plainFeedback => exact ⟨e, s, stored, host, takes⟩
  | cnp => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | roceFeedback => obtain ⟨header, nack, kind⟩ := takes; exact ⟨e, header, nack, stored, kind⟩
  | selectiveData =>
    obtain ⟨⟨header, kind⟩, sel, position, r, has, chosen⟩ := takes
    exact ⟨e, header, s, sel, position, r, stored, kind, host, has, chosen⟩
  | selectiveFeedback => obtain ⟨⟨said, kind⟩, has⟩ := takes; exact ⟨e, said, s, stored, kind, host, has⟩
  | hpccData => obtain ⟨on, header, kind⟩ := takes; exact ⟨on, e, header, stored, kind⟩
  | hpccFeedback => obtain ⟨on, header, nack, kind⟩ := takes; exact ⟨on, e, header, nack, stored, kind⟩
  | pause => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | credit => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | notice => exact ⟨e, s, stored, host, takes⟩

/-- A successful arrival finds its packet. -/
theorem arrival_stored {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ e, packets x a.payload.val = some e := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok p => obtain ⟨e, stored, _⟩ := packet_read store read; exact ⟨e, stored⟩

/-- **The arm from its cases.** `tokens` says that the token of a timer goes nowhere. -/
theorem arrivals {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {marks : Mark} {body : Body (family (Role Kept))}
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (each : ∀ i : Kind, HandlesCase buf image body marks .HostRemoteArrival (i.case HPCC))
    (tokens : ∀ {x s} {p : Nat} {e}, reached x s → packets x p = some e → kindOf e.descriptor.kind = .rocePacingTimer →
      course p = []) :
    HandlesAt buf image body marks .HostRemoteArrival := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, _, run⟩ := routes ran
  obtain ⟨e, stored⟩ := arrival_stored sync.valid.2.2.1.store run
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have row := sync.arena _ mem
  have some' : (((hostStorage sentBits).rows x (descriptor n).kind).map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)))[n.state_slot.val]? ≠ none := fun none' => by
    rw [show (((hostStorage sentBits).rows x (descriptor n).kind).map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)))[n.state_slot.val]? = some _ from row] at none'
    cases none'
  rw [kindN] at some'
  change ((hosts sentBits x).map _)[n.state_slot.val]? ≠ none at some'
  obtain ⟨s, host⟩ : ∃ s, (states x.hosts)[n.state_slot.val]? = some s := by
    cases here : (states x.hosts)[n.state_slot.val]? with
    | some s => exact ⟨s, rfl⟩
    | none =>
      have gone : (hosts sentBits x)[n.state_slot.val]? = none := by rw [hosts, List.getElem?_mapIdx, here]; rfl
      exact absurd ((List.getElem?_map ..).trans (congrArg (Option.map _) gone)) some'
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  rcases Kind.every HPCC e.descriptor s with ⟨i, takes⟩ | token
  · exact each i rfl (Kind.case_of stored host takes) sync wf live mem owner role call read ran
  · have on := (sync.valid.2.2.2.2.2.1.flying _ live.1 (.inl (congrArg EventProof.kind (arrives role)))).1
    rw [show course (project marks a).payload = [] from tokens there stored token] at on
    cases on

end DispatchProof.HostArm
