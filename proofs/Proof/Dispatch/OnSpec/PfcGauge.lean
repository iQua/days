import Proof.Dispatch.OnSpec.PfcDecision

/-! # The actual monitored admission and its single addressed write -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive PfcControl
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {a : Raw} {v : View} {q : image.SwitchQueueState}
    {p p' : image.PfcQueueState} {d : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {link : event.LinkId} {i : Usize} {small : i.val < 8}
    {signals : Threshold.Signals} {choice : Option scalar.QueueAdmissionAction}
    {u : Threshold.Update} {j : Nat} {mark : Bool}

theorem trigger (mark : Bool) (priority : i.val = Admission.packetClass flow d.kind) :
    counts a d (some link) i = (arrived q d flow link).trigger (wire a mark) := by
  simp only [counts, arrived, entering, SwitchRole.Traffic.trigger, wire, priority, (entry_fields q d).2,
    Option.map_some, Option.getD_some]

theorem gauged_cells (which : pfcOf q.pfc = some p)
    (priority : i.val = Admission.packetClass flow d.kind)
    (gauged : Gauged p p' (some link) i small signals u) (after : image.SwitchQueueState) :
    let out := {after with pfc := withPfc q.pfc p'}
    held out = held q ∧ ∀ l k, monitor out l k =
      if (arrived q d flow link).incoming = some l ∧ k = (arrived q d flow link).priority
      then u.state else monitor q l k := by
  refine ⟨?_, ?_⟩
  · have sets := congrArg image.PfcQueueState.paused_by_controller gauged.2
    simp only [held, which, pfcOf_with, Option.map_some, sets]
  · intro l k
    simp only [monitor, which, pfcOf_with, Option.bind_some, moved gauged, Option.map_some,
      arrived, entering, priority]

theorem gauged_entry (mark : Bool) (one : v.privateState.rest.queues = [q])
    (empty : high q.pfc = []) (length : v.privateState.waiting.length = v.serviceQueue.length)
    (totals : Totals v.privateState.rest v.privateState.waiting)
    (which : pfcOf q.pfc = some p) (good : PauseSound p)
    (priority : i.val = Admission.packetClass flow d.kind) (small : i.val < 8)
    {bytes tag : U64}
    (read : v.privateState.rest.bytes.bind (·.val[0]?) = some bytes)
    (step : gauge p a d i (some link)
      (decidesAt j v.privateState.rest q bytes v.privateState.waiting.length d a) tag =
      some (choice, signals, p')) :
    ∃ act u, Gauged p p' (some link) i small (tagged 0#u64 signals) u ∧
      Threshold.Edges (counts a d (some link) i) (meter p (some link) i small) u ∧
      Admitted (policyOf q) (queue q v) (arrivalPacket q d) (variate v a j)
        (monitor q link.val (Admission.packetClass flow d.kind))
        ((arrived q d flow link).trigger (wire a mark)) act u ∧
      stays choice = QueueSpec.kept act ∧ SwitchArrive.marks choice = decide (act = .mark) := by
  rw [measured one empty length totals read] at step
  obtain ⟨policy, u, rfl, run, change⟩ := gauge_at good small step
  obtain ⟨act, record, kept, marked⟩ := veto (a := a) (port := queue q v)
    (x := arrivalPacket q d) (entry_fields q d).2.symm run
  refine ⟨act, u, change, Threshold.arrival_edges run, ?_, kept, marked⟩
  rw [monitor, which, Option.bind_some, ← priority, at_meter _ _ _ small, ← trigger mark priority]
  exact record

end DispatchProof.OnSpec.Adaptive.Pause
