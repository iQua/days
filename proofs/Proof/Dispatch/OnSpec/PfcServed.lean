import Proof.Dispatch.OnSpec.PfcServing
import Proof.Dispatch.OnSpec.PfcLaunchMany

/-! # Service at an adaptive switch with PFC

The discipline supplies a contender. The optional delivery is the
one requested by the shared scan, followed by completion and arrival
on the selected physical link. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}
    {s : View}

theorem Launched.debited (go : Launched r s.privateState.rest.queues j (localAt s j) w a seq events b)
    (along : Along (HostArm.pathsOf r.values.chosen) (localAt s j).privateState.rest.net q b.descriptor)
    (quiet : r.HPCC = false) (on : Routing.adaptive s.privateState.rest.net = true)
    (facts : PortFacts r s a site j q)
    (read : Reads st (HostArm.pathsOf r.values.chosen) n q (localAt s j))
    (cursor : seq.val = st.cursor) (scan : Scan st site s.privateState.rest.queues)
    (port : site.ports[j]? = some n) :
    ∃ u, Drained st site n (HostArm.pathsOf r.values.chosen) (localAt s j) w a seq b q u := by
  cases control : pfcOf q.pfc with
  | none => exact ⟨_, drained_plain site go read facts.one facts.credit quiet facts.low control⟩
  | some p =>
    have pc : SwitchReady.paused (localAt s j).privateState.rest = true := by
      simp only [SwitchReady.paused, facts.one, control]; rfl
    exact drained_monitored go read facts.one facts.credit along quiet (facts.port.lined.controls _ facts.one)
      facts.sound facts.classes pc (by rw [local_net, on]) scan port facts.channels cursor

theorem served_step (f : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (go : Launched r qs j v w a seq events b)
    (read : Reads st via n q v) (cursor : seq.val = st.cursor)
    (one : v.privateState.rest.queues = [q]) (len : v.privateState.waiting.length = v.serviceQueue.length)
    (names : Identified v) (order : InOrder v.privateState.rest v.privateState.waiting)
    (answer : RoundAnswer q v.privateState.rest v.privateState.waiting)
    (debit : Drained st site n via v w a seq b q u)
    (cable : site.out n = TimeProof.link b.service.link) (peer : site.peer n = b.service.target.val) :
    ∃ next sent es, st.step f seed policy site (.ready (wire a false) n (some (b.item via v q))) =
        some (next, ⟨n, some (.started n (some (b.base v q))), sent, es⟩) ∧
      Matches next via n w ∧ DifferentPort st next n ∧
      next.base.memory = st.base.memory ∧ next.base.decisions = st.base.decisions ∧
      carry b.service.marked sent es = events ∧ Emitted v.privateState.rest.net a seq events sent := by
  obtain ⟨after, choice⟩ := debit.chose
  have allowed := go.chosen read len (read.chosen_id one names order answer choice)
  obtain ⟨plan, control, agreement⟩ := debit.send
  obtain ⟨pair, spent⟩ := go.pair cable peer via q control agreement
  rw [cursor] at pair spent
  refine ⟨_, _, _, go.spec f seed policy read len debit allowed, go.matches read len debit spent,
    fun m apart => ?_, rfl, rfl, pair, ?_⟩
  · simp [serving, AdaptivePfcSpec.State.update, AdaptiveSpec.Switch.setPort, apart]
  · apply emitted agreement
    rw [go.children, List.map_append, control]
    cases frameOf v.privateState.rest.net plan a seq <;> rfl

end DispatchProof.OnSpec.Adaptive.Pause
