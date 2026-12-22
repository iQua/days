import Proof.Dispatch.ArrivalLaws
import Proof.Dispatch.DcqcnData
import Proof.Dispatch.RoceData
import Proof.Dispatch.TcpArrival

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

private theorem busy_once {a b : Option event.PayloadId} {l : List Nat} (one : (a.map UScalar.val).toList = l)
    (two : (b.map UScalar.val).toList = l) : a = b := by
  subst one
  cases a <;> cases b <;> simp_all [UScalar.eq_equiv]

private theorem count_once {a b : U64} {n : Nat} (one : a.val = n) (two : b.val = n) : a = b :=
  UScalar.eq_of_val_eq (one.trans two.symm)

/-- **The state and the event fix the step of DCQCN data.** -/
theorem dcqcn_once {sent : Sent} {k input a plan plan' timer timer'} (one : dcqcnReplies sent k input a plan timer)
    (two : dcqcnReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, rs, position, r, r', count, busy, total, next, sourced, wake, out, came, _, has, first, at', many, serves,
    run, rfl, rfl⟩ := one
  obtain ⟨p2, rs2, position2, r2, r2', count2, busy2, total2, next2, sourced2, wake2, out2, came2, _, has2, first2,
    at2, many2, serves2, run2, rfl, rfl⟩ := two
  obtain rfl := came.once came2
  obtain rfl := Option.some.inj (has.symm.trans has2)
  obtain rfl : position = position2 := by simpa using first.symm.trans first2
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  obtain rfl := count_once many many2
  obtain rfl := busy_once serves serves2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : out = out2 ∧ r' = r2' ∧ total = total2 ∧ next = next2 ∧ sourced = sourced2 ∧
      wake = wake2 := by simpa using run.symm.trans run2
  exact ⟨rfl, rfl⟩

private theorem carries_once {p : RustTime.image.PacketDescriptor} {header : RustTime.image.RoceDataHeader} {ready : Bool}
    {answer : Option scalar.qp.Feedback} {out out' : Option (RustTime.image.PacketDescriptor × Bool)}
    (one : Carries p header ready answer out) (two : Carries p header ready answer out') : out = out' := by
  cases answer with
  | none => exact one.trans two.symm
  | some answer =>
    obtain ⟨r, made, rfl⟩ := one
    obtain ⟨r2, made2, rfl⟩ := two
    obtain rfl : r = r2 := by simpa using made.symm.trans made2
    rfl

/-- **The state and the event fix the step of RoCE data.** -/
theorem roce_data_once {sent : Sent} {k input a plan plan' timer timer'}
    (one : roceDataReplies sent k input a plan timer) (two : roceDataReplies sent k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, header, rs, position, r, r', count, busy, arrival, answer, ready, record, total, next, sourced, wake, out,
    came, kind, _, has, first, at', many, serves, takes, run, carries, rfl, rfl⟩ := one
  obtain ⟨p2, header2, rs2, position2, r2, r2', count2, busy2, arrival2, answer2, ready2, record2, total2, next2,
    sourced2, wake2, out2, came2, kind2, _, has2, first2, at2, many2, serves2, takes2, run2, carries2, rfl, rfl⟩ := two
  obtain rfl := came.once came2
  obtain rfl : header = header2 := by simpa using kind.symm.trans kind2
  obtain rfl := Option.some.inj (has.symm.trans has2)
  obtain rfl : position = position2 := by simpa using first.symm.trans first2
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  obtain rfl := count_once many many2
  obtain rfl := busy_once serves serves2
  obtain ⟨rfl, rfl⟩ : arrival = arrival2 ∧ r' = r2' := by simpa using takes.symm.trans takes2
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ : (answer = answer2 ∧ ready = ready2 ∧ record = record2) ∧
      total = total2 ∧ next = next2 ∧ sourced = sourced2 ∧ wake = wake2 := by simpa using run.symm.trans run2
  obtain rfl := carries_once carries carries2
  exact ⟨rfl, rfl⟩

/-- **The state and the event fix the step of a TCP segment.** -/
theorem tcp_data_once {sent : Sent} {k input a plan plan' timer timer'} (one : tcpDataReplies sent k input a plan timer)
    (two : tcpDataReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  change Acknowledges _ _ _ _ _ at one two
  obtain ⟨came, kind, route, index, first, at', takes, many, minted, counts⟩ := one
  obtain ⟨came2, kind2, route2, index2, first2, at2, takes2, many2, minted2, counts2⟩ := two
  obtain rfl := came.once came2
  have := kind.symm.trans kind2
  simp only [image.PacketKind.TcpData.injEq] at this
  subst this
  have := route.symm.trans route2
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at this
  subst this
  have := Option.some.inj (index.symm.trans index2)
  subst this
  have := first.symm.trans first2
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq, and_true] at this
  subst this
  have := Option.some.inj (at'.symm.trans at2)
  subst this
  have := takes.symm.trans takes2
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have := count_once many many2
  subst this
  have := minted.symm.trans minted2
  simp only [Result.ok.injEq, Option.some.injEq] at this
  subst this
  have := count_once counts.1 counts2.1
  subst this
  have := count_once counts.2.1 counts2.2.1
  subst this
  have := count_once counts.2.2 counts2.2.2
  subst this
  exact ⟨rfl, rfl⟩

/-- The packet kinds of `host_remote_arrival` that have a case. -/
inductive Kind
  | plain | dcqcn | tcpData | roceData | plainFeedback | cnp | roceFeedback

/-- The step of each kind. -/
def Kind.replies (HPCC : Bool) (sent : Sent) : Kind → Replies (Role Kept)
  | .plain => plainReplies HPCC sent
  | .dcqcn => dcqcnReplies sent
  | .tcpData => tcpDataReplies sent
  | .roceData => roceDataReplies sent
  | .plainFeedback => feedbackReplies sent
  | .cnp => cnpReplies sent
  | .roceFeedback => roceReplies sent

/-- **Which packet is of this kind**, at a host in this state. -/
def Kind.takes (HPCC : Bool) : Kind → RustTime.image.PacketDescriptor → RustTime.image.HostState → Prop
  | .plain, p, s => PlainKind HPCC p.kind ∧ (p.kind = .Data → Unwatched s.dcqcn_receivers p.flow)
  | .dcqcn, p, s => p.kind = .Data ∧ ∃ rs position, s.dcqcn_receivers = some rs ∧
      scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs p.flow = ok (some position)
  | .tcpData, p, _ => ∃ header, p.kind = .TcpData header
  | .roceData, p, s => (∃ header, p.kind = .RoceData header) ∧ Unselective s.roce_selective p.flow
  | .plainFeedback, p, _ => p.kind = .Feedback
  | .cnp, p, _ => ∃ header, p.kind = .DcqcnCnp header
  | .roceFeedback, p, _ => ∃ header nack, Says p.kind header nack

/-- A packet is of one kind only. -/
theorem Kind.takes_once {i j : Kind} {p : RustTime.image.PacketDescriptor} {s : RustTime.image.HostState}
    (one : i.takes HPCC p s) (two : j.takes HPCC p s) : i = j := by
  cases i <;> cases j <;> first
    | rfl
    | (obtain ⟨_, free⟩ := one
       obtain ⟨data, rs, position, has, first⟩ := two
       have := (free data rs has).symm.trans first
       simp at this)
    | (obtain ⟨_, free⟩ := two
       obtain ⟨data, rs, position, has, first⟩ := one
       have := (free data rs has).symm.trans first
       simp at this)
    | (exfalso
       simp only [Kind.takes, Says] at one two
       grind [PlainKind])

/-- The step of a kind is about a packet of this kind. -/
theorem Kind.brings {sent : Sent} {i : Kind} {input : RoleState (family (Role Kept)) .host} {a : Raw} {plan : Plan Kept}
    {timer : Option ArmedTimer} (does : i.replies HPCC sent .host input a plan timer) :
    ∃ p, Brings sent a p ∧ i.takes HPCC p input.privateState.rest.state := by
  cases i with
  | plain => obtain ⟨p, _, came, kind, free, _⟩ := does; exact ⟨p, came, kind, free⟩
  | dcqcn =>
    obtain ⟨p, rs, position, _, _, _, _, _, _, _, _, _, came, kind, has, first, _⟩ := does
    exact ⟨p, came, kind, rs, position, has, first⟩
  | tcpData => obtain ⟨came, kind, _⟩ := does; exact ⟨_, came, _, kind⟩
  | roceData =>
    obtain ⟨p, header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, free, _⟩ := does
    exact ⟨p, came, ⟨header, kind⟩, free⟩
  | plainFeedback => obtain ⟨p, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, kind⟩
  | cnp => obtain ⟨header, p, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, header, kind⟩
  | roceFeedback => obtain ⟨p, header, nack, _, _, _, _, _, came, kind, _⟩ := does; exact ⟨p, came, header, nack, kind⟩

/-- The state and the event fix the step of each kind. -/
theorem Kind.once {sent : Sent} (i : Kind) {k input a plan plan' timer timer'} (one : i.replies HPCC sent k input a plan timer)
    (two : i.replies HPCC sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases i with
  | plain => exact plain_once one two
  | dcqcn => exact dcqcn_once one two
  | tcpData => exact tcp_data_once one two
  | roceData => exact roce_data_once one two
  | plainFeedback => exact feedback_once one two
  | cnp => exact cnp_once one two
  | roceFeedback => exact HostArm.once one two

theorem Kind.host {sent : Sent} {i : Kind} {input a plan timer} : ¬i.replies HPCC sent .switch input a plan timer := by
  cases i <;> exact id

/-- **What an arriving packet does to a host**: the step of its kind. `rest` is the step of
    the kinds that have no case yet. -/
def hostReplies (HPCC : Bool) (sent : Sent) (rest : Replies (Role Kept)) : Replies (Role Kept) := fun k input a plan timer =>
  (∃ i : Kind, i.replies HPCC sent k input a plan timer) ∨ rest k input a plan timer

/-- What the step of the other kinds owes: it is a function, and it takes no packet of a kind
    that has a case. -/
structure Remaining (HPCC : Bool) (sent : Sent) (rest : Replies (Role Kept)) : Prop where
  once : ∀ {k input a plan plan' timer timer'}, rest k input a plan timer → rest k input a plan' timer' →
    plan = plan' ∧ timer = timer'
  apart : ∀ {input a plan timer}, rest .host input a plan timer →
    ∃ p, Brings sent a p ∧ ∀ i : Kind, ¬i.takes HPCC p input.privateState.rest.state

/-- **The state and the event fix the step of the arm.** -/
theorem hostReplies_once {sent : Sent} {rest : Replies (Role Kept)} (others : Remaining HPCC sent rest)
    {k input a plan plan' timer timer'} (one : hostReplies HPCC sent rest k input a plan timer)
    (two : hostReplies HPCC sent rest k input a plan' timer') : plan = plan' ∧ timer = timer' := by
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
  | .roceData => RoceData
  | .plainFeedback => PlainFeedback
  | .cnp => Cnp
  | .roceFeedback => Feedback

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
  | roceData => obtain ⟨⟨header, kind⟩, free⟩ := takes; exact ⟨e, header, s, stored, kind, host, free⟩
  | plainFeedback => exact ⟨e, stored, takes⟩
  | cnp => obtain ⟨header, kind⟩ := takes; exact ⟨e, header, stored, kind⟩
  | roceFeedback => obtain ⟨header, nack, kind⟩ := takes; exact ⟨e, header, nack, stored, kind⟩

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
