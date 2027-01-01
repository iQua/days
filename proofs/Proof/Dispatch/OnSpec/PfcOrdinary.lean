import Proof.Dispatch.OnSpec.PfcDecision

/-! # A data arrival on a port without a monitor

An adaptive switch may have a mix of monitored and ordinary ports.
A plain output uses the real gate and has no pause prefix. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold (Update)
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {st : State} {n : Node} {via : HostArm.Paths}
    {a : Raw} {v : View} {b : Landing Kept} {q : image.SwitchQueueState}
    {d : image.PacketDescriptor} {j : Nat} {seq : U64} {time : Option Nat}
    {flow : image.FlowDescriptor} {link : event.LinkId}

theorem ordinary (site : Site) (mark : Bool)
    (reads : Reads st via n q v) (cursor : seq.val = st.cursor)
    (one : v.privateState.rest.queues = [q]) (empty : high q.pfc = [])
    (plain : trimOf q.pfc = none) (absent : pfcOf q.pfc = none)
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (totals : Totals v.privateState.rest v.privateState.waiting)
    (input : Ingress via v a q d flow link)
    (run : arrivalAt j v.privateState.rest (firstPort v).wake (firstPort v).busy.isNone
      v.privateState.waiting (some (time, d)) a seq = some b) :
    ∃ act wake u, Decision st site n v q j a mark seq d flow link b act wake u := by
  have low : SwitchArm.headers v.privateState.rest = 0 := by simp [SwitchArm.headers, one, empty]
  obtain ⟨bytes, read, _⟩ := totals.low one empty
  obtain ⟨vs, table, first⟩ := Option.bind_eq_some_iff.mp read
  have decide' := measured (j := j) (a := a) (d := d) one empty length totals read
  simp only [arrivalAt, one, table, first, behind, low, List.drop_zero, SwitchArrive.gate,
    plain] at run
  cases counted : U64.checked_add v.privateState.rest.arrived 1#u64 with
  | none => rw [counted] at run; cases run
  | some next =>
    simp only [counted, decide'] at run
    let pol := policyOf q
    let x := arrivalPacket q d
    let draw := variate v a j
    cases pick : pol.decide (queue q v).waiting.length (queue q v).depth x draw with
    | none => erw [pick] at run; cases run
    | some act =>
      erw [pick] at run
      simp only [Option.map_some] at run
      have rule := unmetered (t := (arrived q d flow link).trigger (wire a mark)) pick
      let active := q.egress_link.isSome && (firstPort v).busy.isNone && !(firstPort v).wake
      have wake := decision_wake (d := d) reads input.attached (PfcControl.Admission.packetClass flow d.kind) act
      rw [no_holders _ absent] at wake
      let quiet : Update := ⟨none, none⟩
      split at run
      · rename_i stays
        split at run
        rotate_left
        · cases run
        rename_i pos after charged joins _
        obtain rfl := Option.some.inj run
        obtain ⟨cable, control⟩ := joined_fields joins
        refine ⟨act, active, quiet, ?_, ?_, ?_, ?_, ?_⟩
        · rw [monitor, absent]; exact rule
        · simp only [stays, Bool.true_and, AdaptivePfcSpec.Holders.opens, List.isEmpty_nil, Bool.and_true] at wake
          exact wake
        · refine ⟨stays.symm, fun _ => ⟨_, rfl⟩, rfl, rfl, ?_, after, rfl, cable, ?_, ?_⟩
          · cases act <;> first | rfl | cases stays
          · rw [no_holders _ absent, no_holders _ ((congrArg pfcOf control).trans absent)]
          · intro l i
            simp [monitor, control, absent, quiet]
        · exact decision_events a mark seq active cursor site n rfl
        · intro delivery none'; cases none'
      · rename_i gone
        obtain ⟨lost, charged, rfl⟩ := Option.map_eq_some_iff.mp run
        have drop : act = .drop := by cases act <;> first | rfl | exact (gone rfl).elim
        subst act
        refine ⟨.drop, false, quiet, ?_, ?_, ?_, ?_, ?_⟩
        · rw [monitor, absent]; exact rule
        · rw [wake]; rfl
        · refine ⟨rfl, nofun, rfl, ?_, sum_of charged, q, rfl, rfl, rfl, ?_⟩
          · exact (Bool.or_false _).symm
          · intro l i
            simp [monitor, absent, quiet]
        · exact decision_events a mark seq false cursor site n rfl
        · intro delivery none'; cases none'

end DispatchProof.OnSpec.Adaptive.Pause
