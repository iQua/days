import Proof.Dispatch.SwiftData
import Proof.Dispatch.SwiftFeedback
import Proof.Dispatch.SwiftReopen

/-! # The remote arrival at a host in a run with Swift

The kind of the packet says who handles it. Swift takes its own data and feedback. A pause frame
and a credit return go through the common handler first, and then Swift starts its waiting senders
again (`reopening`). Every other packet goes to the common handler alone. `swiftReplies` is the
protocol of the arm, and `swift_arrivals` makes the arm from its five cases. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The step for a packet of this kind. -/
def replyOf (sent : Sent) (carried : Carried) : RustTime.image.PacketKind → Replies (Role Kept)
  | .SwiftData _ => swiftDataReplies sent
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => swiftFeedback sent
  | .Pfc _ | .CreditReturn _ => reopening sent (hostReplies false sent carried)
  | _ => hostReplies false sent carried

/-- **What an arriving packet does to a host in a run with Swift.** -/
def swiftReplies (sent : Sent) (carried : Carried) : Replies (Role Kept) := fun k input a plan timer =>
  ∃ packet, Brings sent a packet ∧ replyOf sent carried packet.kind k input a plan timer

/-- **The state and the event fix the step.** -/
theorem swiftReplies_once {sent : Sent} {carried : Carried} {k input a plan plan' timer timer'}
    (one : swiftReplies sent carried k input a plan timer) (two : swiftReplies sent carried k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  obtain ⟨p, came, one⟩ := one
  obtain ⟨q, came', two⟩ := two
  obtain rfl := came.once came'
  cases kind : p.kind <;> rw [kind] at one two <;> first
    | exact swiftDataReplies_once one two
    | exact swiftFeedback_once one two
    | exact reopening_once hostReplies_once one two
    | exact hostReplies_once one two

/-- A packet that Swift leaves alone has the step of a run without Swift. -/
theorem replyOf_foreign {sent : Sent} {carried : Carried} {k : RustTime.image.PacketKind} (free : Into.Foreign k) :
    replyOf sent carried k = hostReplies false sent carried := by
  cases k <;> first | exact free.elim | rfl

theorem swiftReplies.data {sent : Sent} {carried : Carried} {k input a plan timer}
    (does : swiftDataReplies sent k input a plan timer) : swiftReplies sent carried k input a plan timer := by
  cases k with
  | switch => exact does.elim
  | host =>
    have step := does
    obtain ⟨packet, header, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := does
    exact ⟨packet, came, by rw [kind]; exact step⟩

theorem swiftReplies.feedback {sent : Sent} {carried : Carried} {k input a plan timer}
    (does : swiftFeedback sent k input a plan timer) : swiftReplies sent carried k input a plan timer := by
  cases k with
  | switch => exact does.elim
  | host =>
    have step := does
    obtain ⟨packet, said, header, _, _, _, _, came, speaks, _⟩ := does
    refine ⟨packet, came, ?_⟩
    cases kind : packet.kind <;> rw [kind] at speaks <;> first | exact step | exact speaks.elim

theorem swiftReplies.reopened {sent : Sent} {carried : Carried} {k input a plan timer}
    (does : reopening sent (hostReplies false sent carried) k input a plan timer) : swiftReplies sent carried k input a plan timer := by
  cases k with
  | switch => exact does.elim
  | host =>
    have step := does
    obtain ⟨packet, _, _, _, came, _, opens, _⟩ := does
    refine ⟨packet, came, ?_⟩
    cases kind : packet.kind <;> rw [kind] at opens <;> first | exact step | exact opens.elim

variable {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
  {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {SPRAY : Bool}
  {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
  {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {body : Body (family (Role Kept))}

/-- The packet of an arrival is stored, and it is the one that was sent. -/
theorem arriving (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival body reached)
    {x : Rust} {s : MachineState (family (Role Kept))} {a : Raw} (there : reached x s) (pending : project fix.marks a ∈ s.pending)
    (due : a.kind = .RemoteArrival) : ∃ e, packets x a.payload.val = some e ∧ Brings fix.content a e.descriptor := by
  obtain ⟨c, now, _⟩ := run.comes there _ pending (.inl (congrArg EventProof.kind due))
  have now : content x a.payload.val = some c := now
  obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp now
  exact ⟨e, stored, (brought run there pending due stored).1⟩

/-- **A common call has the same step in a run with Swift.** -/
theorem foreign_answers (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival body reached)
    {x : Rust} {s : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw} (there : reached x s)
    (pending : project fix.marks a ∈ s.pending) (role : handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind))
    (is : Into.Common x n a) {h m mark input seq rows req r}
    (call : Answers image (hostReplies false fix.content fix.carried) h m a mark input seq rows req r) :
    Answers image (swiftReplies fix.content fix.carried) h m a mark input seq rows req r := by
  have due := arrives role
  obtain ⟨e, stored, came⟩ := arriving run there pending due
  have free : Into.Foreign e.descriptor.kind := by
    cases is with
    | switch here => have := hosted_by (Prod.mk.inj role).1; rw [here] at this; cases this
    | arrival _ carries =>
      obtain ⟨_, e', stored', free⟩ := carries
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      exact free
    | source due' | done due' | timer due' | timeout due' => rw [due] at due'; cases due'
  exact call.widen fun does => ⟨_, came, by rw [replyOf_foreign free]; exact does⟩

/-- **The arm from its five cases.** `common` is the arm of a run without Swift, for the common calls. -/
theorem swift_arrivals
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image (swiftReplies fix.content fix.carried)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (common : HandlesAt (buf.only Into.Common) image (Answers image (hostReplies false fix.content fix.carried)) fix.marks .HostRemoteArrival)
    (data : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival SwiftData)
    (feedback : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival SwiftAnswers)
    (pause : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival Pauses)
    (credit : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival Repays) :
    HandlesAt buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival := by
  have others : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried)) fix.marks .HostRemoteArrival Into.Common :=
    common.part fun {x before n a h m mark input seq rows req r} sync pending role is call =>
    foreign_answers (x := x) (s := before) run sync.valid.2.2.2.2.2.2.2.2.2 pending role is call
  intro x shown before n h a old children slot
  refine HandlesCase.all (HandlesCase.or (HandlesCase.or (HandlesCase.or (HandlesCase.or others data) feedback) pause) credit) fun {x before n a} sync pending mem role => ?_
  have due := arrives role
  obtain ⟨e, stored, _⟩ := arriving run sync.valid.2.2.2.2.2.2.2.2.2 pending due
  have foreign : Into.Foreign e.descriptor.kind → Into.Common x n a := fun free => .arrival due ⟨sync.valid.2.2.1.store, e, stored, free⟩
  cases kind : e.descriptor.kind <;> rw [kind] at foreign <;> first
    | exact .inl (.inl (.inl (.inl (foreign trivial))))
    | exact .inl (.inl (.inl (.inr ⟨e, _, stored, kind⟩)))
    | exact .inl (.inl (.inr ⟨e, .Ack, _, stored, by rw [kind]; exact rfl⟩))
    | exact .inl (.inl (.inr ⟨e, .Nack, _, stored, by rw [kind]; exact rfl⟩))
    | exact .inl (.inl (.inr ⟨e, .ResourceNack, _, stored, by rw [kind]; exact rfl⟩))
    | exact .inl (.inr ⟨e, _, stored, kind⟩)
    | exact .inr ⟨e, _, stored, kind⟩

end DispatchProof.HostArm
