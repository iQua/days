import Proof.Dispatch.OnSpec.SwitchCredits
import Proof.Dispatch.OnSpec.HostStands

/-! # Pause frames and credit returns at a host

A pause or resume frame changes the set of controllers of its class, and a credit return adds its credits to the balance of the
link. No sender changes. If the frame releases its class, or if the packet returns credits, then the host asks its card. If the card would
take a sender or a queued packet now, the host sends itself a token. The turn itself is the step of this token. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open PfcControl

/-- **The host has the link control `link` after the step, and asks its card if `asks`.** The token names the packet that the
    card would take now (`tokenAt`). It names none if a packet is in service, or if a token is on its way. The queue, the senders and
    the stages stay. -/
def Rouses (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host) (link : image.HostPfcState) (asks : Bool)
    (res : TransitionResult Rows .host) : Prop :=
  let kept := input.privateState.rest
  let after : HostArm.Kept := { kept with state := { kept.state with pfc := some link } }
  ∃ token : Option event.PayloadId, token.map UScalar.val = (if asks then tokenAt input after else none) ∧
    Follows input a mark seq
      { rest := after, wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
        join := ⟨false, [], [], [], input.serviceQueue⟩
        ops := token.toList.map fun p => ⟨a.target, .TxReady, p, a.key.time_ns⟩ } res

/-- **What a pause or resume frame does at a host.** The sets of controllers are the ones of the PFC specification for every mask that
    reads as the sets, and the host asks its card if the frame releases its class (`PfcControl.released`). -/
def HostCommanded (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ packet header link asks, ∃ sets : SwitchArm.Paused,
    Brings content a packet ∧ packet.kind = .Pfc header ∧ input.privateState.rest.state.pfc = some link ∧
    (∀ mask : LeanGuard.Days.Semantics.Pfc.PauseMask, Reception.Holds holders link.paused_by_controller mask →
      Reception.Holds holders sets ((frameAt a header).maskAfter mask) ∧
        asks = PfcControl.released ⟨mask, [], none, false, 0⟩ (frameAt a header)) ∧
    Rouses a mark seq input { link with paused_by_controller := sets } asks res

/-- **What a credit return does at a host.** The credits of the packet are added if they fit in the grant. Of the link, only the
    balance changes. Then the host asks its card, which reads the new balance. -/
def HostRefunded (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let kept := input.privateState.rest
  ∃ packet header link old, ∃ free : U64,
    Brings content a packet ∧ packet.kind = .CreditReturn header ∧ kept.state.pfc = some link ∧ counterOf link = some old ∧
    CreditSpec.refund (CreditProof.grant old) kept.state.egress_link.val header.controlled_link.val old.available_credits.val
      header.credits.val = some free.val ∧
    Rouses a mark seq input (withBalance link { old with available_credits := free }) true res

variable {input : RoleState Rows .host} {a : Raw} {mark : Bool} {seq : U64} {res : TransitionResult Rows .host} {plan : Plan HostArm.Kept}
  {timer : Option ArmedTimer} {content : Nat → Nat → Option Content}

/-- After a pause or resume frame the controllers of each class are in order. -/
theorem pause_gates (gates : Gates input.privateState.rest.state.pfc) (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : pauseReplies content .host input a plan timer) : Gates plan.rest.state.pfc := by
  obtain ⟨packet, link, link', asks, after, token, came, port, ⟨header, change, sets, kind, _, commands, rfl, rfl⟩, rfl, named, rfl, rfl⟩ := does
  rintro _ ⟨⟩
  exact ascending_after (f := frameAt a header) (gates link port) fun mask before _ => (commanded_sound arrives phase (gates link port) commands mask before).2.2

/-- A credit return changes no controller. -/
theorem credit_gates (does : creditReplies content .host input a plan timer) :
    plan.rest.state.pfc.map (·.paused_by_controller) = input.privateState.rest.state.pfc.map (·.paused_by_controller) := by
  obtain ⟨_, link, _, _, _, _, _, port, ⟨_, _, _, _, _, _, rfl, rfl⟩, rfl, _, rfl, rfl⟩ := does
  rw [port]; rfl

/-- **Each pause or resume frame at a host is a step of the PFC specification.** -/
theorem host_commanded (gates : Gates input.privateState.rest.state.pfc) (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : pauseReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    HostCommanded content a mark seq input res := by
  obtain ⟨packet, link, link', asks, after, token, came, port, ⟨header, change, sets, kind, _, commands, rfl, rfl⟩, rfl, named, rfl, rfl⟩ := does
  have spec := commanded_sound arrives phase (gates link port) commands
  exact ⟨packet, header, link, change.released, sets, came, kind, port, fun mask before => ⟨(spec mask before).2.2, (spec mask before).1⟩,
    token, named, follows⟩

/-- **Each credit return at a host is a refund of the credit specification.** -/
theorem host_refunded (does : creditReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    HostRefunded content a mark seq input res := by
  obtain ⟨packet, link, link', asks, after, token, came, port, ⟨header, old, credit, kind, counter, refund, rfl, rfl⟩, rfl, named, rfl, rfl⟩ := does
  obtain ⟨_, value, same'⟩ := refund_spec refund
  exact ⟨packet, header, link, old, credit.available_credits, came, kind, port, counter, value, token, same' ▸ named, same' ▸ follows⟩

end DispatchProof.OnSpec
