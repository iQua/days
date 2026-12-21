import Proof.Roce.Held
import Proof.Roce.Validated

/-! Local inputs needed again on the next dispatch. The PFC and
stage transitions supply their own views of a pause and a release.
The peer is held by the other host and is changed only by DATA. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (Advanced)

structure LocalPair (g : FlowGeneratorState) (r : RoceGenerator)
    (v : ReceiverConfig) (s : ReceiverState) : Prop where
  controller : Ready r
  period : 0 < (senderConfig r).pacingIntervalNs
  narrow : (senderConfig r).mtuBytes < 2 ^ 32
  floor : floorOk g r
  peer : Coupled (senderConfig r) (senderState g r) v s

variable {g j k : FlowGeneratorState} {r a : RoceGenerator} {v : ReceiverConfig} {s : ReceiverState}
  {next sourced count now stop m b : U64} {e : Event} {priority : U8} {tick : qp.Tick}
  {h : RoceAckHeader} {nack full halt : Bool} {c d : DcqcnController} {t : Option U64}
  {row : Option DcqcnTransitionRecord} {x y : DcqcnAdvance}

theorem Admitted.local_pair {i : Inventory} {p : RoceReceiverState} (entry : Admitted g r i)
    (ready : Ready r) (peer : i.peer = some p) :
    LocalPair g r (receiverConfig p) (receiverState p) := by
  obtain ⟨q, same, ok⟩ := entry.receiver
  have eq := Option.some.inj (same.symm.trans peer)
  subst q
  exact ⟨ready, entry.state.period, entry.state.narrow, entry.state.floor_ok,
    entry.state.prefix, ok.1⟩

theorem LocalPair.follows (entry : LocalPair g r v s) (same : senderConfig a = senderConfig r)
    (ctrl : Ready a) (floor : floorOk k a)
    (coupled : Coupled (senderConfig r) (senderState k a) v s) : LocalPair k a v s :=
  ⟨ctrl, same.symm ▸ entry.period, same.symm ▸ entry.narrow, floor, same.symm ▸ coupled⟩

theorem LocalPair.paced (entry : LocalPair g r v s)
    (phase : Advanced e g.flow full halt r.controller c row)
    (step : Paced g (consumed r c) next sourced e.target count e.key.time_ns priority
      (hostTick g r c e stop false) tick j a m b) :
    LocalPair j a v s := by
  have same := consumed_config r c phase.1
  have cfg := step.config.trans same
  apply entry.follows cfg (entry.controller.advance phase cfg step.control)
  · have sent : Prefix (senderConfig (consumed r c)) (senderState g (consumed r c)) := by
      rw [same]
      exact entry.peer.sent.transfer rfl
    rw [hostTick, ← consumed_tick g r c _ _ phase.1] at step
    exact step.floor_ok sent
  · rw [step.view]
    exact (entry.peer.tick _ _ _ _ false).1

theorem LocalPair.expired (entry : LocalPair g r v s)
    (phase : Advanced e g.flow full false r.controller c row)
    (step : Expired g (controlled r c) e.key.time_ns stop j a m t)
    (installed : senderState k a = responseView j a) : LocalPair k a v s := by
  have same := same_config r c phase.1
  have cfg := step.config.trans same
  apply entry.follows cfg (entry.controller.advance phase cfg step.control) step.floor_ok
  rw [installed, step.view, alarm, same]
  exact entry.peer.timeout

theorem LocalPair.reacted (entry : LocalPair g r v s)
    (act : Acted g r h now x c d y)
    (step : Reacted g (controlled r c) h nack now stop d j a t)
    (resident : RoceSpec.replyAllowed (senderConfig r) s.expectedPsn h.acknowledgment.val)
    (installed : senderState k a = responseView j a) : LocalPair k a v s := by
  have same := same_config r c act.prior.config
  have cfg := step.config.trans same
  apply entry.follows cfg (act.ready entry.controller cfg step.control)
    (step.floor_ok (r := controlled r c) entry.floor installed)
  rw [installed, step.view, intended, same]
  exact entry.peer.reply resident _ _

theorem LocalPair.received (entry : LocalPair g r v s) {p : DataArrival} {n : Nat}
    (packet : RoceSpec.dataAllowed (senderConfig r) g.bytes_emitted.val p.psn p.bytes)
    (clock : n ≤ maxU64) : LocalPair g r v (onData v s n p).state :=
  ⟨entry.controller, entry.period, entry.narrow, entry.floor, (entry.peer.data packet clock).1⟩

end RoceProof
