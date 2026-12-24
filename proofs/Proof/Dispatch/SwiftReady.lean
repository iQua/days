import Proof.Dispatch.SwiftStamp
import Proof.Dispatch.HostArm
import Proof.Dispatch.PlainArrival
import Proof.Dispatch.Wired

/-! # A Swift host sends its next packet

In a run with Swift, a wake of the transmitter goes to the common handler `host_tx_ready`, and
the dispatcher then writes the time into the packet that leaves. `swift_ready_handles` shows that
this pair is one step of the model: the packet that waited leaves, and in service it has its
departure time. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- The time stamp changes nothing that a run fixes for a packet. -/
theorem stamped_writes : HeaderWrites stamped :=
  ⟨stamped_alike, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The dispatcher of a Swift run** on a wake of a host's transmitter. -/
theorem swift_ready_routes {A Y : Type} {d : Driver A Rust Y} (enters : Into.Enters d Into.swiftly) :
    ReadyRoutes d (step false false) stamped := by
  intro x n a old y out host due ran
  obtain ⟨x1, arm, stamp⟩ := Into.swift_ready enters host due ran
  refine ⟨_, x1, rfl, arm, fun whole store => ?_⟩
  unfold scalar.host.TransitionState.stamp_swift_service at stamp
  obtain ⟨r, look, stamp⟩ := bound stamp
  cases r with
  | Err e => cases same stamp
  | Ok s =>
  have at' := state_read whole look
  dsimp only at stamp
  have one : serviced x1 n = s.in_service.map (·.val) := by simp only [serviced, at', Option.bind_some]
  rw [one]
  cases busy : s.in_service with
  | none =>
    rw [busy] at stamp
    cases same stamp
    exact ⟨⟨_, _, rfl⟩, store, by funext q; simp, .inl rfl⟩
  | some first =>
    rw [busy] at stamp
    obtain ⟨alone, kept, e, stored, table, noted⟩ := stamp_left store stamp
    refine ⟨alone, kept, ?_, .inr ⟨_, e, rfl, stored, noted⟩⟩
    rw [table]
    funext q
    by_cases here : q = first.val
    · subst here; simp [stored]
    · simp [here, Ne.symm here]

variable {image : SimulationImage (family (Role Kept))}

/-- **The arm `host_tx_ready` in a run with Swift**, when the card takes the queue or nobody. -/
theorem swift_ready_handles {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d Into.swiftly)
    (queue : ∀ {x n a old y out}, d.ops.dispatch_into x n .HostTxReady a old = ok (.Ok (), y, out) → ¬SenderNext fix.sent x n)
    (lone : Lone image course fix.sent reached)
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads false net fits payloads) course fix .HostTxReady
      (Serves image (writing stamped (portOf false fix other))) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)) :
    HandlesAt buf image (Serves image (writing stamped (portOf false fix other))) fix.marks .HostTxReady := by
  intro x shown before n h a old children slot
  exact ready_writes owned ids distinct stamped_writes (fun _ => lone) (swift_ready_routes enters) queue wired listed run buf held rest'

/-- **Only switches relay packets**: on the route and on the reverse route of each flow, each link
    after the first starts at a switch. -/
def Relayed {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ f ∈ net.flows.deref.val, ∀ path ∈ [f.route.val, f.reverse_route.val], ∀ l ∈ path.tail,
    ∀ n ∈ image.nodes, n.id = (Route.sourceOf net.links.deref l).val → n.kind = .switch

private theorem next_first {l front back : List Nat} {a b : Nat} (short : l.length ≤ 2)
    (is : l = front ++ a :: b :: back) : l.head? = some a := by
  subst is
  cases front with
  | nil => rfl
  | cons x xs => simp at short; omega

/-- **A host is the first LP of each packet that it sends** (`Lone.first`), in a run without spraying. -/
theorem Relayed.first {S : StateFamily} {image : SimulationImage S} {net : RustTime.image.SimulationImage}
    (relayed : Relayed image net) {via : Wiring.Choices} (off : ∀ p, Wiring.chosen via p = none) {p t : Nat}
    {m : NodeDescriptor} (declared : m ∈ image.nodes) (host : m.kind = .host)
    (next : Next (Wiring.courseOf image net via) p m.id t) :
    (Wiring.courseOf image net via p).head? = some m.id := by
  obtain ⟨front, back, is⟩ := next
  have pair : ∀ {x y : Nat}, Wiring.courseOf image net via p = [x, y].dedup →
      (Wiring.courseOf image net via p).head? = some m.id := fun eq =>
    next_first (by rw [eq]; exact (List.dedup_sublist _).length_le) is
  have travels : ∀ (f : RustTime.image.FlowDescriptor) (data : Bool) (one : Nat), f ∈ net.flows.deref.val →
      Wiring.courseOf image net via p = (if (Wiring.trip none f data).1 = [] then [one] else
        (Route.lps net.links.deref (Wiring.trip none f data).1 (Wiring.trip none f data).2).map (·.val)) →
      (Wiring.courseOf image net via p).head? = some m.id := by
    intro f data one mem eq
    split at eq
    · exact next_first (by rw [eq]; simp) is
    · have listed : (Wiring.trip none f data).1 ∈ [f.route.val, f.reverse_route.val] := by
        cases data <;> simp [Wiring.trip]
      generalize (Wiring.trip none f data).1 = path at *
      generalize (Wiring.trip none f data).2 = last at *
      cases path with
      | nil => contradiction
      | cons l rest =>
      rw [is] at eq ⊢
      cases front with
      | nil => rfl
      | cons x xs =>
        simp only [Route.lps, List.map_append, List.map_cons, List.map_nil, List.cons_append] at eq
        obtain ⟨_, eq⟩ := List.cons.inj eq
        have inside : m.id ∈ (rest.map (Route.sourceOf net.links.deref)).map (·.val) := by
          have eq := congrArg List.dropLast eq
          rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp)] at eq
          rw [← eq]; simp
        obtain ⟨_, there, at'⟩ := List.mem_map.mp inside
        obtain ⟨l', later, rfl⟩ := List.mem_map.mp there
        have := relayed f mem _ listed l' later m declared at'.symm
        rw [host] at this; cases this
  have ahead : front ++ m.id :: t :: back ≠ [] := by simp
  cases kind : (image.packetIdentity p).kind with
  | rocePacingTimer =>
    exact absurd (is.symm.trans (by unfold Wiring.courseOf; rw [kind])) ahead
  | pfc h => exact pair (by unfold Wiring.courseOf; rw [kind])
  | stageNotify =>
    cases found : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) with
    | none => exact absurd (is.symm.trans (by unfold Wiring.courseOf; rw [kind, found])) ahead
    | some f => exact pair (by unfold Wiring.courseOf; rw [kind, found])
  | data =>
    cases found : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) with
    | none => exact absurd (is.symm.trans (by unfold Wiring.courseOf; rw [kind, found])) ahead
    | some f =>
      exact travels f true _ (List.mem_of_find?_eq_some found) (by unfold Wiring.courseOf; rw [kind, found, off]; rfl)
  | feedback =>
    cases found : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) with
    | none => exact absurd (is.symm.trans (by unfold Wiring.courseOf; rw [kind, found])) ahead
    | some f =>
      exact travels f false _ (List.mem_of_find?_eq_some found) (by unfold Wiring.courseOf; rw [kind, found, off]; rfl)

end DispatchProof.HostArm
