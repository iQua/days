import Proof.Dispatch.ArrivalLaws
import Proof.Dispatch.HpccLaws
import Proof.Dispatch.ReceiverLaws
import Proof.Dispatch.SelectiveLaws
import Proof.Dispatch.TcpAckArrival

/-! # The packet kinds of `host_remote_arrival` together

Each packet kind has its own step (`…Replies`) and its own theorem (`HandlesCase`). The
arm needs one step for all of them. `hostReplies` is that step. The packet that the run
brings and the state of the host choose the kind (`Kind.takes`), so the step stays a
function (`hostReplies_once`). `arrivals` makes the arm from its cases.

`rest` is the step of the packet kinds that have no case yet. It goes away with the last
of them. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits} {HPCC : Bool}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The packet kinds of `host_remote_arrival` that have a case. -/
inductive Kind
  | plain | dcqcn | tcpData | tcpAck | roceData | plainFeedback | cnp | roceFeedback | selectiveData | selectiveFeedback
  | hpccData | hpccFeedback

/-- The step of each kind. HPCC packets have their own step only in a run with HPCC. -/
def Kind.replies (HPCC : Bool) (sent : Sent) (carried : Carried) : Kind → Replies (Role Kept)
  | .plain => plainReplies HPCC sent
  | .dcqcn => dcqcnReplies sent
  | .tcpData => tcpDataReplies sent
  | .tcpAck => tcpAckReplies sent
  | .roceData => roceDataReplies sent
  | .plainFeedback => feedbackReplies HPCC sent
  | .cnp => cnpReplies sent
  | .roceFeedback => roceReplies sent
  | .selectiveData => selectiveDataReplies sent
  | .selectiveFeedback => selectiveReplies sent
  | .hpccData => fun k input a plan timer => HPCC = true ∧ hpccDataReplies sent carried k input a plan timer
  | .hpccFeedback => fun k input a plan timer => HPCC = true ∧ hpccReplies sent carried k input a plan timer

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
  | tcpData => obtain ⟨came, kind, _⟩ := does; exact ⟨_, came, _, kind⟩
  | tcpAck => cases does with
    | rests hears => exact ⟨_, hears.brought, _, hears.kind⟩
    | sends hears => exact ⟨_, hears.brought, _, hears.kind⟩
  | roceData =>
    obtain ⟨p, header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, free, _⟩ := does
    exact ⟨p, came, ⟨header, kind⟩, free⟩
  | plainFeedback => obtain ⟨p, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, kind⟩
  | cnp => obtain ⟨header, p, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, header, kind⟩
  | roceFeedback => obtain ⟨p, header, nack, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, header, nack, kind⟩
  | selectiveData =>
    obtain ⟨p, header, sel, position, r, _, _, _, _, _, _, _, _, _, _, _, came, kind, has, chosen, _⟩ := does
    exact ⟨p, came, ⟨header, kind⟩, sel, position, r, has, chosen⟩
  | selectiveFeedback =>
    obtain ⟨p, said, position, i, g, out, came, kind, _, _, _, reacts, _⟩ := does
    exact ⟨p, came, ⟨said, kind⟩, reacts.has⟩
  | hpccData => obtain ⟨on, p, header, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, on, header, kind⟩
  | hpccFeedback => obtain ⟨on, p, header, nack, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, on, header, nack, kind⟩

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
  | roceFeedback => exact HostArm.once one two
  | selectiveData => exact selective_data_once one two
  | selectiveFeedback => exact selective_feedback_once one two
  | hpccData => exact hpcc_data_once one.2 two.2
  | hpccFeedback => exact hpcc_feedback_once one.2 two.2

theorem Kind.host {sent : Sent} {carried : Carried} {i : Kind} {input a plan timer} :
    ¬i.replies HPCC sent carried .switch input a plan timer := by
  cases i <;> first | exact id | exact And.right

/-- **What an arriving packet does to a host**: the step of its kind. `rest` is the step of
    the kinds that have no case yet. -/
def hostReplies (HPCC : Bool) (sent : Sent) (carried : Carried) (rest : Replies (Role Kept)) : Replies (Role Kept) :=
    fun k input a plan timer => (∃ i : Kind, i.replies HPCC sent carried k input a plan timer) ∨ rest k input a plan timer

/-- What the step of the other kinds owes: it is a function, and it takes no packet of a kind
    that has a case. -/
structure Remaining (HPCC : Bool) (sent : Sent) (rest : Replies (Role Kept)) : Prop where
  once : ∀ {k input a plan plan' timer timer'}, rest k input a plan timer → rest k input a plan' timer' →
    plan = plan' ∧ timer = timer'
  apart : ∀ {input a plan timer}, rest .host input a plan timer →
    ∃ p, Brings sent a p ∧ ∀ i : Kind, ¬i.takes HPCC p input.privateState.rest.state

/-- **The state and the event fix the step of the arm.** -/
theorem hostReplies_once {sent : Sent} {carried : Carried} {rest : Replies (Role Kept)} (others : Remaining HPCC sent rest)
    {k input a plan plan' timer timer'} (one : hostReplies HPCC sent carried rest k input a plan timer)
    (two : hostReplies HPCC sent carried rest k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch =>
    rcases one with ⟨i, one⟩ | one
    · exact absurd one Kind.host
    · rcases two with ⟨i, two⟩ | two
      · exact absurd two Kind.host
      · exact others.once one two
  | host =>
  rcases one with ⟨i, one⟩ | one <;> rcases two with ⟨j, two⟩ | two
  · obtain ⟨p, came, takes⟩ := Kind.brings one
    obtain ⟨q, came2, takes2⟩ := Kind.brings two
    obtain rfl := came.once came2
    obtain rfl := Kind.takes_once takes takes2
    exact i.once one two
  · obtain ⟨p, came, takes⟩ := Kind.brings one
    obtain ⟨q, came2, none'⟩ := others.apart two
    obtain rfl := came.once came2
    exact absurd takes (none' i)
  · obtain ⟨p, came, takes⟩ := Kind.brings two
    obtain ⟨q, came2, none'⟩ := others.apart one
    obtain rfl := came.once came2
    exact absurd takes (none' j)
  · exact others.once one two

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

/-- The event brings a packet of a kind that has no case yet. -/
def Leftover (HPCC : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    ∀ i : Kind, ¬i.takes HPCC e.descriptor s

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

/-- **The arm from its cases.** -/
theorem arrivals {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {marks : Mark} {body : Body (family (Role Kept))}
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (each : ∀ i : Kind, HandlesCase buf image body marks .HostRemoteArrival (i.case HPCC))
    (left : HandlesCase buf image body marks .HostRemoteArrival (Leftover HPCC)) :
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
  by_cases takes : ∃ i : Kind, i.takes HPCC e.descriptor s
  · obtain ⟨i, takes⟩ := takes
    exact each i rfl (Kind.case_of stored host takes) sync wf live mem owner role call read ran
  · exact left rfl ⟨e, s, stored, host, not_exists.mp takes⟩ sync wf live mem owner role call read ran

end DispatchProof.HostArm
