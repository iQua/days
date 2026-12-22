import Proof.Dispatch.Projection
import Proof.Dispatch.Trace
import Proof.Queue.RecordWitness

/-! # A nonempty raw Full recording log for the projected TCP cut

Start with a fresh observation sink for this interval. A single departure
is recorded at the parent key. Host service adds no observation. The result
is independent of the TCP sequence number and retransmission metadata.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec QueueRecord
open QueueRecord.Witness (Model model_ops)

def startLog : Model where
  full := true
  totals :=
    { sourced_packets := 0#u128, sourced_bytes := 0#u128,
      departed_packets := 0#u128, departed_bytes := 0#u128,
      admitted_packets := 0#u128, admitted_bytes := 0#u128,
      received_packets := 0#u128, received_bytes := 0#u128,
      dropped_packets := 0#u128, dropped_bytes := 0#u128,
      feedback_packets := 0#u128, feedback_bytes := 0#u128 }
  residents := fun _ => none
  retained := fun _ => none
  arrivals := []
  departures := []
  scheduled := []
  rest := ()

def data (header : image.TcpDataHeader) : image.PacketDescriptor :=
  { id := 0#u64, flow := 0#u64, size_bytes := 1460#u64,
    ecn_marked := false, kind := .TcpData header }

theorem recorded_cut (header : image.TcpDataHeader)
    (classify : Trace.Classify) (classOf : classify (.TcpData header) = .data) :
    let p := data header
    capture.descriptors.head? = some [p.id.val, p.flow.val, p.size_bytes.val] ∧
    ∃ log, scalar.record.departure Witness.model startLog parent.target p parent.key =
      ok (.Ok (), log) ∧ log.scheduled = [.complete parent.target parent.key p] ∧
      Trace.Log Witness.model id classify startLog [completionFrame, serviceFrame] log ∧
      Trace.Mirrors classify log (observe finalState) := by
  intro p
  have counted : (totalsOf startLog.totals).depart (QueueRole.packetOf p) =
      some { totalsOf startLog.totals with departed := (1, 1460) } := rfl
  have stepped := departure_refines model_ops startLog parent.target p parent.key
  rw [show (totalsOf (id startLog).totals).depart (QueueRole.packetOf p) = _ from counted] at stepped
  obtain ⟨s, log, status, _, call, result⟩ := stepped
  rw [ite_eq_left (show (id startLog).full = true from rfl)] at result
  obtain ⟨rfl, shape⟩ := result
  have initial : Trace.Mirrors classify startLog (observe firstState) :=
    ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
  have raw : Trace.Log Witness.model id classify startLog [completionFrame, serviceFrame] log := by
    refine .cons (n := parent.target) (k := parent.key) (v := log) rfl rfl ?_
      (.cons (n := ready.target) (k := ready.key) rfl rfl (.nil _) (.nil _))
    have packetEq : Trace.descriptor classify p = (packet 0).toDescriptor false := by
      simp only [Trace.descriptor, p, data, classOf]
      rfl
    have write := Trace.Writes.depart (view := id) (classify := classify) call
      (Trace.Writes.nil log)
    rw [packetEq] at write
    exact write
  obtain ⟨_, loop⟩ := two_calls
  refine ⟨rfl, log, call, ?_, raw,
    (Trace.observed laws initial_rep loop model_ops raw initial).2.2⟩
  change (id log).scheduled = _
  rw [shape]
  rfl

end DispatchProof.Tcp
