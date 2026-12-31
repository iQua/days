import Proof.Dispatch.HostReplies
import Proof.Dispatch.Scope
import Proof.Dispatch.SwiftData
import Proof.Dispatch.SwiftFeedback

/-! # The remote arrival at a host in a run with Swift

The kind of the packet says who handles it. Swift and Falcon each take their own data and feedback.
Every other packet goes to the common handler. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The step for a packet of this kind. -/
def replyOf (sent : Sent) (carried : Carried) (falcon : Replies (Role Kept)) : RustTime.image.PacketKind → Replies (Role Kept)
  | .SwiftData _ => swiftDataReplies sent
  | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => pairReplies sent carried swiftHears
  | .FalconData _ | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ => falcon
  | _ => hostReplies false sent carried

/-- **What an arriving packet does to a host in a run with Swift.** -/
def swiftReplies (sent : Sent) (carried : Carried) (falcon : Replies (Role Kept)) : Replies (Role Kept) := fun k input a plan timer =>
  ∃ packet, Brings sent a packet ∧ replyOf sent carried falcon packet.kind k input a plan timer

variable {falcon : Replies (Role Kept)}

/-- **The state and the event fix the step.** -/
theorem swiftReplies_once {sent : Sent} {carried : Carried} {k input a plan plan' timer timer'}
    (once : ∀ {k input a plan plan' timer timer'}, falcon k input a plan timer → falcon k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (one : swiftReplies sent carried falcon k input a plan timer) (two : swiftReplies sent carried falcon k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  obtain ⟨p, came, one⟩ := one
  obtain ⟨q, came', two⟩ := two
  obtain rfl := came.once came'
  cases kind : p.kind <;> rw [kind] at one two <;> first
    | exact swiftDataReplies_once one two
    | exact pairReplies_once (hears := swiftHears) swiftHears_once one two
    | exact hostReplies_once one two
    | exact once one two

/-- A packet that Swift leaves alone has the step of a run without Swift. -/
theorem replyOf_foreign {sent : Sent} {carried : Carried} {k : RustTime.image.PacketKind} (free : Into.Foreign k) :
    replyOf sent carried falcon k = hostReplies false sent carried := by
  cases k <;> first | exact free.elim | rfl

theorem swiftReplies.data {sent : Sent} {carried : Carried} {k input a plan timer}
    (does : swiftDataReplies sent k input a plan timer) : swiftReplies sent carried falcon k input a plan timer := by
  cases k with
  | switch => exact does.elim
  | host =>
    have step := does
    obtain ⟨packet, header, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := does
    exact ⟨packet, came, by rw [kind]; exact step⟩

theorem swiftReplies.feedback {sent : Sent} {carried : Carried} {k input a plan timer}
    (does : pairReplies sent carried swiftHears k input a plan timer) : swiftReplies sent carried falcon k input a plan timer := by
  cases k with
  | switch => exact does.elim
  | host =>
    have step := does
    obtain ⟨packet, _, _, _, _, _, _, _, _, _, came, _, _, _, ⟨_, _, _, _, _, _, _, speaks, _⟩, _⟩ := does
    refine ⟨packet, came, ?_⟩
    cases kind : packet.kind <;> rw [kind] at speaks <;> first | exact step | exact speaks.elim

variable {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
  {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {SPRAY : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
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
    Answers image (swiftReplies fix.content fix.carried falcon) h m a mark input seq rows req r := by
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

def FalconArrival (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧
    ((∃ h, e.descriptor.kind = .FalconData h) ∨ ∃ said h, Into.FalconSays e.descriptor.kind said h)

/-- **The arm from its cases.** `common` is the arm of a run without Swift, for the common calls. -/
theorem swift_arrivals {scope : MachineState (family (Role Kept)) → Prop}
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image (swiftReplies fix.content fix.carried falcon)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (common : HandlesAt (buf.only Into.Common) image (Answers image (hostReplies false fix.content fix.carried)) fix.marks .HostRemoteArrival)
    (data : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried falcon)) fix.marks .HostRemoteArrival SwiftData)
    (feedback : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried falcon)) fix.marks .HostRemoteArrival SwiftFeedback)
    (special : HandlesFrom buf image (Answers image (swiftReplies fix.content fix.carried falcon))
      fix.marks .HostRemoteArrival scope FalconArrival) :
    HandlesFrom buf image (Answers image (swiftReplies fix.content fix.carried falcon)) fix.marks .HostRemoteArrival scope := by
  have others : HandlesCase buf image (Answers image (swiftReplies fix.content fix.carried falcon)) fix.marks .HostRemoteArrival Into.Common :=
    common.part fun {x before n a h m mark input seq rows req r} sync pending role is call =>
    foreign_answers (x := x) (s := before) run sync.valid.2.2.2.2.2.2.2.2.2 pending role is call
  intro x shown before n h a old children slot prior eq _ sync wf live mem owner role call read ran
  subst eq
  by_cases is : FalconArrival x n a
  · exact special prior rfl is sync wf live mem owner role call read ran
  refine HandlesCase.or (HandlesCase.or others data) feedback rfl ?_ sync wf live mem owner role call read ran
  have due := arrives role
  obtain ⟨e, stored, _⟩ := arriving run sync.valid.2.2.2.2.2.2.2.2.2 live.1 due
  have foreign : Into.Foreign e.descriptor.kind → Into.Common x n a := fun free => .arrival due ⟨sync.valid.2.2.1.store, e, stored, free⟩
  cases kind : e.descriptor.kind <;> rw [kind] at foreign <;> first
    | exact .inl (.inl (foreign trivial))
    | exact .inl (.inr ⟨e, _, stored, kind⟩)
    | exact .inr ⟨e, .Ack, _, stored, by rw [kind]; exact rfl⟩
    | exact .inr ⟨e, .Nack, _, stored, by rw [kind]; exact rfl⟩
    | exact .inr ⟨e, .ResourceNack, _, stored, by rw [kind]; exact rfl⟩
    | exact (is ⟨e, stored, .inl ⟨_, kind⟩⟩).elim
    | exact (is ⟨e, stored, .inr ⟨.Ack, _, by rw [kind]; exact rfl⟩⟩).elim
    | exact (is ⟨e, stored, .inr ⟨.Nack, _, by rw [kind]; exact rfl⟩⟩).elim
    | exact (is ⟨e, stored, .inr ⟨.ExtendedAck, _, by rw [kind]; exact rfl⟩⟩).elim

end DispatchProof.HostArm
