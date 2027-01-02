import Proof.Dispatch.OnSpec.PfcFinish

/-! # A completion is a PFC step

The clock update touches neither the monitors nor the waiting order.
When the busy slot becomes free, the first open waiter gets the wake
unless the port already has a reservation. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open AdaptivePfcSpec (Site State)
open RailSpec (Node)
open PfcControl.SwitchRole (Traffic children)

variable {st : State} {n : Node} {via : HostArm.Paths} {q : image.SwitchQueueState}
    {a : Raw} {seq : U64} {events : List DaysExecutor.Event} {v w : View}
    {next : Option U64} {raise : Bool}

def releasedPort (p : QueueSpec.Port) (raise : Bool) : QueueSpec.Port :=
  { p with busy := none, departed := p.departed + 1, ready := p.ready || raise }

def release (st : State) (n : Node) (raise : Bool) (spent : Nat) : State :=
  { st with base := st.base.setPort n (releasedPort (st.base.port n) raise)
            cursor := st.cursor + spent }

theorem Finished.spec (f : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (site : Site) (mark : Bool) (done : Finished v w a seq events next raise)
    (read : Reads st via n q v) (cursor : seq.val = st.cursor)
    (token : next.map UScalar.val = (st.contenders n).head?.map Traffic.payload) :
    st.step f seed policy site (.complete (wire a mark) n) =
      some (release st n raise events.length, ⟨n, some (.completed n raise), none, events⟩) := by
  have held : (st.base.port n).busy.map (·.payload) = some a.payload.val := by
    rw [read.port, Pause.busy, done.busy]; rfl
  have ready : (st.base.port n).ready = v.privateState.wake := by rw [read.port]; rfl
  have reserve : ((st.contenders n).head?.isSome && !(st.base.port n).ready) = raise := by
    have present := congrArg Option.isSome token
    simp only [Option.isSome_map] at present
    rw [← present, ready, done.raise, Bool.and_comm]
  have base : (st.base.port n).complete
      (fun x => (st.contenders n).any fun t => t.payload == x.payload) (wire a mark).payload =
      some (releasedPort (st.base.port n) raise, raise) := by
    obtain ⟨x, at', payload⟩ := Option.map_eq_some_iff.mp held
    change x.payload = (wire a mark).payload at payload
    rw [QueueSpec.Port.complete, at']
    simp only [payload, ↓reduceIte, read.eligible, reserve, releasedPort]
  have wake : PfcControl.SwitchRole.children (wire a mark) st.cursor none
      (.wake (if raise then (st.contenders n).head?.map Traffic.payload else none)) = events := by
    rw [← token, ← cursor, done.children]
    cases raised : raise with
    | false => rfl
    | true =>
      cases hit : next with
      | none => have := done.raise; rw [raised, hit] at this; simp at this
      | some => rfl
  simp only [AdaptivePfcSpec.State.step, AdaptiveSpec.Switch.step, base, Option.bind_eq_bind,
    Option.bind_some]
  cases raise <;> rw [← wake] <;> rfl

theorem Finished.matches (done : Finished v w a seq events next raise)
    (read : Reads st via n q v) (cursor : seq.val = st.cursor)
    (one : v.privateState.rest.queues = [q]) :
    Matches (release st n raise events.length) via n w := by
  have fields : ∃ u, w.privateState.rest.queues = [u] ∧ u.egress_link = q.egress_link ∧
      u.pfc = q.pfc ∧ w.privateState.rest.net = v.privateState.rest.net ∧
      w.privateState.rest.dropped = v.privateState.rest.dropped := by
    rw [done.stepped]
    rcases stepped_eq v.privateState.rest v.privateState.serving a with eq | ⟨z, _, _, hit, _, eq⟩
    · rw [eq]; exact ⟨_, one, rfl, rfl, rfl, rfl⟩
    · cases List.singleton_inj.mp (hit.symm.trans one)
      rw [eq]; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨u, at', egress, control, net, drop⟩ := fields
  refine ⟨?_, ⟨u, at', ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [release, AdaptiveSpec.Switch.setPort, ↓reduceIte, releasedPort, read.port, read.traffic,
      sizes, lengthsOf, same_packets, List.Perm.refl]
  · rw [release]; simp only [read.traffic, Pause.waiting, net, traffic_egress egress, copies, done.ids, done.waiting]
  · simp only [release, read.controllers, held, control]
  · funext l i
    simp only [release, read.cells, monitor, control]
  · simp only [release, AdaptiveSpec.Switch.setPort, ↓reduceIte, releasedPort, done.free]; rfl
  · simp only [release, AdaptiveSpec.Switch.setPort, ↓reduceIte, releasedPort, done.ready, read.port]; rfl
  · simp only [release, AdaptiveSpec.Switch.setPort, ↓reduceIte, releasedPort, drop, read.port]; rfl
  · simp only [release, AdaptiveSpec.Switch.setPort, ↓reduceIte, releasedPort, done.departures, read.port]; rfl
  · rw [done.cursor, cursor]; rfl

theorem completed_step (f : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (site : Site) (mark : Bool) (done : Finished v w a seq events next raise)
    (read : Reads st via n q v) (cursor : seq.val = st.cursor) (one : v.privateState.rest.queues = [q])
    (names : Identified v) (credit : onCredit v.privateState.rest = false) :
    ∃ after, st.step f seed policy site (.complete (wire a mark) n) =
        some (after, ⟨n, some (.completed n raise), none, events⟩) ∧
      Matches after via n w ∧ DifferentPort st after n ∧
      after.base.memory = st.base.memory ∧ after.base.decisions = st.base.decisions := by
  have token := done.token.trans (read.token one names credit)
  refine ⟨_, done.spec f seed policy site mark read cursor token, done.matches read cursor one,
    fun m apart => ?_, rfl, rfl⟩
  simp [release, AdaptiveSpec.Switch.setPort, apart]

end DispatchProof.OnSpec.Adaptive.Pause
