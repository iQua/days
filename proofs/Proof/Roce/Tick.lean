import Proof.Roce.Pace

/-! Ordinary pacing after phase one and an open egress gate. The
independent window floor is absent on the pause path (see HostTick). -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status pacerFor)

def openTick (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :=
  RoceSpec.tick (senderConfig r) (senderState g r) r.controller.current_rate_bps.val now.val
    (controllerDue r.controller) stop.val false

theorem open_tick_parts (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :
    openTick g r now stop = if held g r then
      onWindowBlockedTick (senderConfig r) r.controller.current_rate_bps.val (senderState g r)
    else proposed g r now stop := rfl

structure Paced (g : FlowGeneratorState) (r : RoceGenerator) (next sourced : U64)
    (node : NodeId) (count now : U64) (priority : U8) (out : SenderResult)
    (tick : qp.Tick) (post : FlowGeneratorState) (a : RoceGenerator) (k v : U64) : Prop where
  installed : post.kind = .Roce a
  flow : post.flow = g.flow
  config : senderConfig a = senderConfig r
  control : a.controller = r.controller
  token : a.pacing_timer_payload = r.pacing_timer_payload
  view : senderState post a = out.state
  counters : mirrors post a
  packet : tick.emission.map emitted = out.emission
  fresh : charged node count next sourced k v (tick.emission.map RoceEmission.payload)
  timeout : tick.timer_ns.map UScalar.val = if out.emission.isSome then sendTimer g r now else none
  pace : tick.tick_ns.map UScalar.val = pendingTick out.state
  floor : windowFloor post a =
    RoceSpec.tickFloor (senderConfig r) now.val false (decide (held g r)) out
  rate : tick.rate = if held g r then none else activeRate r
  blocked : tick.blocked_class = if held g r then some priority else none

theorem blocked_view (g : FlowGeneratorState) (r : RoceGenerator) (off : r.pacer_armed = false) :
    let out := onWindowBlockedTick (senderConfig r) r.controller.current_rate_bps.val (senderState g r)
    readyView g {r with window_parked := true} .Blocked = out.state ∧
    pendingTick out.state = none := by
  by_cases complete : r.pacer.total_bytes.val ≤ r.snd_una.val <;>
    simp [readyView, onWindowBlockedTick, settle, senderConfig, senderState, pendingTick,
      updateStatus, status, off, pacerFor, complete] <;> rfl

theorem pace_refines {P : Type} (lookup : ClassRead P) (ctx : P)
    (g : FlowGeneratorState) (r old : RoceGenerator) (next sourced : U64)
    (node : NodeId) (count : U64) (parent : Event) (flow : FlowId) (stop : U64)
    (priority : U8) (read : held g r → lookup.call_once ctx () = ok (.Ok priority))
    (kind : g.kind = .Roce old) (time : g.next_emission.departure_time_ns = parent.key.time_ns)
    (ord : Sequence g r) (off : r.pacer_armed = false) (clear : r.window_parked = false)
    (varOk : variableOk r)
    (fits : ¬held g r → tickFits g r next sourced node count parent.key.time_ns) :
    ∃ tick post a k v, qp.pace lookup g r next sourced node count parent flow stop ctx =
      ok (.Ok tick, post, a, k, v) ∧ Paced g r next sourced node count parent.key.time_ns priority
        (openTick g r parent.key.time_ns stop) tick post a k v := by
  rw [open_tick_parts]
  by_cases block : held g r
  · rw [ite_eq_left block]
    obtain ⟨post, step, view, counts, _, same, floor⟩ :=
      settle_with g {r with window_parked := true} .Blocked varOk (ord.una.trans ord.high)
    have run := pace_blocked lookup ctx g r next sourced node count parent flow stop varOk block
      priority (read block) post step
    obtain ⟨matchesView, tick⟩ := blocked_view g r off
    refine ⟨_, _, _, _, _, run, rfl, same, rfl, rfl, rfl, view.trans matchesView, counts,
      rfl, ⟨rfl, rfl⟩, rfl, tick.symm, ?_, ?_, ?_⟩
    · apply floor.trans
      simp [windowFloor, RoceSpec.tickFloor, block, time]
    · simp [block]
    · simp [block]
  · rw [ite_eq_right block]
    obtain ⟨e, t, j, a, k, v, send, sent, incomplete⟩ :=
      attempt g r next sourced node count parent.key.time_ns flow ord (fits block)
    obtain ⟨parked, tick, u, b, post, sched, settle, result⟩ :=
      finish_refines j a flow e parent.key.time_ns stop (sent.armed.trans off)
        (sent.floor.trans clear) (variable_transfer sent.config varOk) sent.before sent.live
        incomplete (sent.advance (fits block))
    have run := pace_open lookup ctx g r next sourced node count parent flow stop varOk block
      e t tick j u post a b old k v parked send sched settle
      (result.kind.trans (sent.kind.trans kind))
    rw [← sent.finish stop]
    have out : (finishAt j a e parent.key.time_ns stop).emission = e.map emitted := by
      unfold finishAt finishTick
      split
      rfl
    refine ⟨_, _, _, _, _, run, rfl, result.flow.trans sent.flow, result.config.trans sent.config,
      result.control.trans sent.control, result.token.trans sent.token, result.view,
      result.counters, out.symm, sent.fresh, ?_, result.timer, ?_, ?_, ?_⟩
    · rw [out, Option.isSome_map]
      exact sent.deadline
    · apply result.floor.trans
      simp [RoceSpec.tickFloor, block, sent.config]
    · simp [block]
    · simp [block]

end RoceProof
