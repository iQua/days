import Proof.Dispatch.OnSpec.PfcGauge

/-! # The monitored arrival, from port selection to the emitted batch -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive PfcControl ControlFrame
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {st : State} {site : Site} {n : Node} {via : HostArm.Paths}
    {a : Raw} {v : View} {b : Landing Kept} {q : image.SwitchQueueState} {qs : AdaptiveProof.Publication.Queues}
    {d : image.PacketDescriptor} {j : Nat} {seq : U64} {time : Option Nat}
    {flow : image.FlowDescriptor} {link : event.LinkId} {p : image.PfcQueueState}
    {im : SimulationImage (family (Role SwitchReady.H))}

theorem monitored (mark : Bool)
    (reads : Reads st via n q v) (cursor : seq.val = st.cursor)
    (one : v.privateState.rest.queues = [q]) (empty : high q.pfc = [])
    (which : pfcOf q.pfc = some p) (good : PauseSound p) (classes : Classed v.privateState.rest.net)
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (totals : Totals v.privateState.rest v.privateState.waiting)
    (input : Ingress via v a q d flow link)
    (scan : Scan st site qs) (port : site.ports[j]? = some n)
    (channels : Channels im v.privateState.rest.net a site p)
    (run : meteredArrivalAt j qs via v.privateState.rest (firstPort v).wake (firstPort v).busy.isNone
      v.privateState.waiting (some (time, d)) a seq = some b) :
    ∃ act wake u, Decision st site n v q j a mark seq d flow link b act wake u := by
  obtain ⟨bytes, read, _⟩ := totals.low one empty
  obtain ⟨vs, table, first⟩ := Option.bind_eq_some_iff.mp read
  simp only [meteredArrivalAt, one, table, which, first, input.known] at run
  cases count : U64.checked_add v.privateState.rest.arrived 1#u64 with
  | none => rw [count] at run; cases run
  | some next =>
    simp only [count] at run
    split at run
    · cases run
    rename_i lane priority
    have value := lane_value priority
    have bound : lane.val < 8 := by rw [value]; exact class_small classes input.known
    split at run
    · cases run
    rename_i choice signals control gauge
    rw [input.entered] at gauge
    obtain ⟨act, u, change, edges, rule, kept, marked⟩ :=
      gauged_entry mark one empty length totals which good value bound read gauge
    have wake := decision_wake (d := d) reads input.attached (Admission.packetClass flow d.kind) act
    split at run
    · rename_i stays
      have admitted := kept.symm.trans stays
      let active := q.egress_link.isSome && (firstPort v).busy.isNone && !(firstPort v).wake &&
        openAt p.paused_by_controller lane.val
      let plan := meteredPlan qs j q control signals.1
      let frame := frameOf v.privateState.rest.net plan a seq
      split at run
      rotate_left
      · cases run
      rename_i pos after charged word joins _ beyond'
      obtain rfl := Option.some.inj run
      obtain ⟨same, _⟩ := joined_fields joins
      obtain ⟨sent, count'⟩ := beyond_ok beyond'
      have matches' : Option.Rel (MatchesDelivery a.key.time_ns.val seq.val)
          frame (st.send site n a.key.time_ns.val u) := by
        rw [cursor]
        exact scan.send port channels cursor (signals := tagged 0#u64 signals)
          (q := {q with pfc := withPfc q.pfc control})
          (pfcOf_with _ _) change edges sent
      refine ⟨act, active, u, rule, ?_, ?_, ?_, ?_⟩
      · rw [wake, admitted, Bool.true_and, held, which, Option.map_some, Option.getD_some, opens, ← value]
      · refine ⟨admitted.symm, fun _ => ⟨_, rfl⟩, marked, rfl, ?_, _, rfl, same, gauged_cells which value change after⟩
        cases act <;> first | rfl | cases admitted
      · rw [← cursor]
        exact wakes active matches' count'
      · exact wake_prefix active matches'
    · rename_i gone
      obtain ⟨lost, charged, rfl⟩ := Option.map_eq_some_iff.mp run
      have drop : act = .drop := by cases act <;> first | rfl | exact (gone kept).elim
      subst act
      have silent := (dropped rule).1
      refine ⟨.drop, false, u, rule, ?_, ?_, ?_, ?_⟩
      · rw [wake]; rfl
      · exact ⟨rfl, nofun, rfl, (Bool.or_false _).symm, sum_of charged, _, rfl, rfl,
          gauged_cells which value change q⟩
      · exact decision_events a mark seq false cursor site n silent
      · intro delivery sent
        rw [AdaptivePfcSpec.State.send, silent] at sent
        cases sent

end DispatchProof.OnSpec.Adaptive.Pause
