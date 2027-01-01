import Proof.Dispatch.OnSpec.AdaptiveEffects
import Proof.Dispatch.OnSpec.AdaptiveChoices

/-! # A single route for the links already used

The link at the source, each prefix through a delivery and the
outgoing link of each queued packet all agree with the route of
the run. The suffix at a future switch is still free to change.
An ordinary route remains equal. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {body : Body Rows} {x : Rust} {s : MachineState Rows} {mode : scalar.ObservationMode}

structure OnPath (r : Setting H M A Y) (x : Rust) (s : MachineState Rows) : Prop where
  sent : ∀ p way, chosenPath true x p = some way →
    ∃ u, r.values.chosen p = some u ∧ Trip.Matches (Trip.Shares r.net) .origin way u
  inFlight : ∀ b ∈ s.pending, b.kind = .remoteArrival →
    (r.image.packetIdentity b.payload).kind.deliveryLane = some .service →
    Trip.Follows (Trip.Shares r.net) (.incoming b.target) (chosenPath true x b.payload) (r.values.chosen b.payload)
  waiting : ∀ m ∈ r.image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
    Trip.Follows (Trip.Shares r.net) (Trip.waiting m) (chosenPath true x p) (r.values.chosen p)

theorem Network.onPath (net : Network r plan) (sync : Synced r.image r.shape x s) : OnPath r x s := by
  have stage : r.During x s := during_of_sync sync
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, waits⟩ := stage.here
  constructor <;> rw [← net.sprayed]
  · exact stage.chosen
  · exact stage.arrived
  · exact waits

/-- The choice of every live entry, from the very first to the final
    state. Each chain starts at a draw, a reply or an initial entry. -/
def Origins (r : Setting H M A Y) (plan : spray.SprayImage) : Prop :=
  ∀ i z, StartsAt r.d r.x₀ r.log i z → ∀ p k, choiceNow z p = some k →
    ChoiceOf r.d r.net plan r.x₀ r.log i p k

theorem Network.origins (net : Network r plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (made : scalar.TransitionState.new r.net mode = ok (.Ok r.x₀))
    (afterwards : ∀ i v, r.log[i]? = some v → ∀ p k, drawnFor v.shown p = some k →
      ChoiceOf r.d r.net plan r.x₀ r.log (i+1) p k) : Origins r plan := by
  intro i z start p k live
  cases i with
  | zero =>
    have same : z = r.x₀ := start
    subst z
    exact .image (first_held net.checked.present few made (.inl live))
  | succ i =>
    have ⟨v, _, _, row, _⟩ := start
    apply afterwards i v row p k
    have prev := choiceNow_drawn live
    unfold drawnFor at prev ⊢
    rw [net.drained row start] at prev
    exact prev

def Paths (r : Setting H M A Y) : Prop :=
  ∀ i z, i ≤ r.log.length → StartsAt r.d r.x₀ r.log i z →
    ∃ s, Synced r.image r.shape z s ∧ OnPath r z s

theorem Trail.paths (tr : Trail r plan swift frames)
    (exec : Execution r.c r.d r.image body r.shape q before r.x₀ y last final r.log frames after) :
    Paths r := by
  intro i z le start
  rcases le.eq_or_lt with rfl | lt
  · cases same_start tr.network.machine.takes start (at_end exec.calls)
    exact ⟨after, exec.synced, tr.network.onPath exec.synced⟩
  obtain ⟨_, _, _, f, logged, _⟩ := tr.calls i _ (List.getElem?_eq_getElem lt)
  obtain ⟨_, _, s, here, _, sync, _⟩ := exec.told _ f logged
  cases same_start tr.network.machine.takes start here
  exact ⟨s, sync, tr.network.onPath sync⟩

end DispatchProof.OnSpec.Adaptive
