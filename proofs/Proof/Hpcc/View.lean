import Proof.Card.Decide
import Proof.Card.Time
import Proof.Hpcc.Host
import Proof.Hpcc.SenderLaws

/-!
# A Rust HPCC sender, seen as a sender of the specification

`flowOf` and `senderOf` read the Rust sender. Its telemetry history lies beside it in the state of the host.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image
open HpccSpec (Flow Sender)

def flowOf (q : hpcc.HpccGenerator) : Flow where
  control := cfgOf q.config
  mtu := q.pacer.mtu_bytes.val
  total := q.pacer.total_bytes.val
  overhead := q.int_wire_bytes.val
  rto := q.rto_ns.val

def controlOf (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) : HpccSpec.State where
  windowBytes := q.window_bytes.val
  referenceWindowBytes := q.reference_window_bytes.val
  currentRateBps := q.current_rate_bps.val
  lastUpdateSeq := q.last_update_seq.val
  smoothedUQ32 := q.smoothed_u_q32.val
  incStage := q.inc_stage.val
  history := history.map histEntryOf

/-- The sender between two calls, and also between the parts of a call. -/
def senderOf (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) : Sender where
  control := controlOf q history
  una := q.snd_una.val
  next := q.next_psn.val
  sent := g.bytes_emitted.val
  packets := g.packets_emitted.val
  deadline := if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then some q.rto_deadline_ns.val else none
  last := q.pacer.first_pacing_time_ns.val
  pacer := CardProof.pacerOf false g.next_emission q.pacer_armed

/-- Without a timeout on its way, the saved time of the timeout is 0. The validator asks it, and each step keeps it. -/
def Quiet (g : FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop :=
  ¬(q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val) → q.rto_deadline_ns.val = 0

end HpccProof
