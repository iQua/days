import Proof.Dispatch.OnSpec.PfcReception

/-! # Composing the PFC veto with the data-queue decision

The physical gate may finish before evaluating the decision at all.
In that case the base switch drops the packet and the threshold rule
reads no policy row. On every other path the decisions agree. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive
open PfcControl.Threshold
open LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)

structure Admitted (pol : QueueSpec.Policy) (q : QueueSpec.Port) (x : QueueSpec.Packet)
    (draw : Nat) (m : Option Monitor) (t : Trigger) (act : QueueSpec.Action) (u : Update) : Prop where
  base : ∃ row, QueueSpec.arrival pol q x draw (m.any (overflow · x.bytes)) =
    some (q.accept x act, act, row)
  meter : ∃ p, (arrive t m (.ok (AdaptivePfcSpec.aqm act)) : Except Unit Arrival) = .ok ⟨p, u⟩

variable {pol : QueueSpec.Policy} {port : QueueSpec.Port} {x : QueueSpec.Packet}
    {draw : Nat} {m : Option Monitor} {t : Trigger} {a : Raw} {act : QueueSpec.Action}
    {u : Update} {choice : Option Aqm.Action}

theorem Admitted.edges (entry : Admitted pol port x draw m t act u) : Edges t m u := by
  obtain ⟨_, run⟩ := entry.meter
  exact arrival_edges run

theorem veto (same : t.bytes = x.bytes)
    (step : arrive t m (decision (QueueRole.verdict a.target
      (pol.decide port.waiting.length port.depth x draw))) = .ok ⟨choice, u⟩) :
    ∃ act, Admitted pol port x draw m t act u ∧
      stays (choice.map raw) = QueueSpec.kept act ∧
      SwitchArrive.marks (choice.map raw) = decide (act = .mark) := by
  unfold arrive at step
  rw [same] at step
  split at step
  · rename_i full
    cases step
    refine ⟨.drop, ⟨⟨none, ?_⟩, none, ?_⟩, rfl, rfl⟩
    · rw [QueueSpec.arrival, ite_eq_left full]
    · simp only [arrive, same, full, ↓reduceIte]
  · rename_i fits
    cases pick : pol.decide port.waiting.length port.depth x draw with
    | none => rw [pick] at step; cases step
    | some action =>
      rw [pick] at step
      refine ⟨action, ⟨⟨QueueSpec.aqmRow pol port.depth x action, ?_⟩, ?_⟩, ?_⟩
      · simp only [QueueSpec.arrival, fits, Bool.false_eq_true, ↓reduceIte, pick, Option.map_some]
      · refine ⟨some (AdaptivePfcSpec.aqm action), ?_⟩
        simp only [arrive, same, fits]
        cases action <;> cases step <;> rfl
      · cases action <;> cases step <;> exact ⟨rfl, rfl⟩

theorem unmetered (pick : pol.decide port.waiting.length port.depth x draw = some act) :
    Admitted pol port x draw none t act ⟨none, none⟩ := by
  refine ⟨⟨QueueSpec.aqmRow pol port.depth x act, ?_⟩, some (AdaptivePfcSpec.aqm act), rfl⟩
  simp only [QueueSpec.arrival, Option.any_none, Bool.false_eq_true, ↓reduceIte, pick, Option.map_some]

theorem dropped (entry : Admitted pol port x draw m t .drop u) :
    u.record = none ∧ u.state = m := by
  obtain ⟨p, run⟩ := entry.meter
  unfold arrive at run
  split at run
  · cases run; exact ⟨rfl, rfl⟩
  · cases run
    cases m <;> simp [AdaptivePfcSpec.aqm]

theorem measured {q : image.SwitchQueueState} {v : View} {d : image.PacketDescriptor} {j : Nat}
    {bytes : U64} (one : v.privateState.rest.queues = [q]) (empty : high q.pfc = [])
    (length : v.privateState.waiting.length = v.serviceQueue.length)
    (totals : Totals v.privateState.rest v.privateState.waiting)
    (read : v.privateState.rest.bytes.bind (·.val[0]?) = some bytes) :
    decidesAt j v.privateState.rest q bytes v.privateState.waiting.length d a =
      (QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide
        (queue q v).waiting.length (queue q v).depth (QueueRole.onEntry q.drop_mark d)
        (QueueSpec.variate v.privateState.rest.net.seed.val a.target.val j a.payload.val) := by
  obtain ⟨n, found, size⟩ := totals.low one empty
  cases found.symm.trans read
  obtain ⟨len, volume, _⟩ := lengths (q := q) (via := fun _ => none) length
  unfold SwitchArrive.decidesAt
  rw [size, len, volume, length]

end DispatchProof.OnSpec.Adaptive.Pause
