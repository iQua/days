import Proof.Roce.Finish

/-! Compose the three calls on the host's local queue pair. A final ACK
can overtake an armed tick. Such a tick neither accrues credit nor asks
a stop question. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def Variable (c : SenderConfig) : Prop :=
  c.variableWindow = true → 0 < c.maximumRateBps

theorem variable_transfer {r a : RoceGenerator} (same : senderConfig a = senderConfig r)
    (ok : variableOk r) : variableOk a := by
  change Variable (senderConfig a)
  rw [same]
  exact ok

def trySend (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId) :
    Result SentReturn :=
  if r.next_psn.val < r.pacer.total_bytes.val then qp.send g r next sourced node count now flow
  else ok (.Ok (none, none), g, r, next, sourced)

def proposed (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :=
  onTick (senderConfig r) r.controller.current_rate_bps.val r.controller.current_rate_bps.val
    now.val (controllerDue r.controller) (decide (now.val + r.pacer.pacing_interval_ns.val ≤ stop.val))
    (senderState g r)

def tickFits (g : FlowGeneratorState) (r : RoceGenerator) (next sourced : U64)
    (node : NodeId) (count now : U64) : Prop :=
  (r.next_psn.val < r.pacer.total_bytes.val → sendFits g r next sourced node count now) ∧
    advanceFits (senderConfig r) (pay (senderConfig r) r.controller.current_rate_bps.val
      now.val (senderState g r)).1 now.val

theorem attempt (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (ord : Sequence g r) (fits : tickFits g r next sourced node count now) :
    ∃ e t g' r' k v, trySend g r next sourced node count now flow =
      ok (.Ok (e, t), g', r', k, v) ∧ Sent g r next sourced node count now g' r' k v e t ∧
        (r'.next_psn.val < r'.pacer.total_bytes.val → r'.snd_una.val < r'.pacer.total_bytes.val) := by
  unfold trySend
  split
  · rename_i hp
    obtain ⟨e, t, g', r', k, v, step, sent⟩ :=
      send_refines g r next sourced node count now flow ord hp (fits.1 hp)
    refine ⟨_, _, _, _, _, _, step, sent, fun _ => ?_⟩
    rw [sent.una]
    change r.snd_una.val < (senderConfig r').totalBytes
    rw [sent.config]
    exact ord.una.trans_lt hp
  · rename_i done
    refine ⟨_, _, _, _, _, _, rfl, ?_, fun h => (done h).elim⟩
    refine ⟨?_, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ord.una.trans ord.high, by simp⟩
    rw [pay, ite_eq_right (show ¬(senderState g r).nextPsn < (senderConfig r).totalBytes from done)]
    rfl

variable {g j : FlowGeneratorState} {r a : RoceGenerator} {next sourced count now k v : U64}
  {node : NodeId} {e : Option RoceEmission} {t : Option U64}

theorem Sent.finish (sent : Sent g r next sourced node count now j a k v e t) (stop : U64) :
    finishAt j a e now stop = proposed g r now stop := by
  have interval : a.pacer.pacing_interval_ns.val = r.pacer.pacing_interval_ns.val :=
    congrArg SenderConfig.pacingIntervalNs sent.config
  rw [proposed, tick_parts, ← sent.view, finishAt, sent.control, sent.config, interval]

theorem Sent.advance (sent : Sent g r next sourced node count now j a k v e t)
    (fits : tickFits g r next sourced node count now) :
    advanceFits (senderConfig a) (senderState j a) now.val := by
  have h := fits.2
  rw [← sent.view] at h
  rw [sent.config]
  exact h

structure NextTick (g : FlowGeneratorState) (r : RoceGenerator)
    (out : SenderResult) (post : FlowGeneratorState) (a : RoceGenerator) (tick : Option U64) :
    Prop where
  view : senderState post a = out.state
  floor : windowFloor post a = RoceSpec.tickFloor (senderConfig r) 0 false false out
  timer : tick.map UScalar.val = pendingTick out.state
  config : senderConfig a = senderConfig r
  control : a.controller = r.controller
  token : a.pacing_timer_payload = r.pacing_timer_payload
  flow : post.flow = g.flow
  kind : post.kind = g.kind
  counters : mirrors post a

theorem finish_refines (g : FlowGeneratorState) (r : RoceGenerator) (flow : FlowId)
    (e : Option RoceEmission) (now stop : U64)
    (off : r.pacer_armed = false) (clear : r.window_parked = false)
    (varOk : variableOk r) (ho : r.snd_una.val ≤ g.bytes_emitted.val)
    (live : e.isSome = true → r.snd_una.val < g.bytes_emitted.val)
    (incomplete : r.next_psn.val < r.pacer.total_bytes.val → r.snd_una.val < r.pacer.total_bytes.val)
    (fits : advanceFits (senderConfig r) (senderState g r) now.val) :
    ∃ parked tick j a post, qp.reschedule g r flow e now stop = ok (.Ok (parked, tick), j, a) ∧
      settle_roce_sender j a parked = ok post ∧ NextTick g r (finishAt g r e now stop) post a tick := by
  obtain ⟨st, tick, j, a, hs, sched⟩ :=
    schedule_tick g r flow e now stop off clear varOk ho live incomplete fits
  obtain ⟨post, settle, view, counts, kind, flow, floor⟩ :=
    settle_with j a st (variable_transfer sched.config varOk) sched.outstanding
  exact ⟨st, tick, j, a, post, hs, settle, view.trans sched.view, floor.trans sched.floor,
    sched.tick, sched.config, sched.control, sched.token, flow.trans sched.flow,
    kind.trans sched.kind, counts⟩

end RoceProof
