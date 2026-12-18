import Proof.RoceTick.Route

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

structure Output where
  landing : Landing
  seq : U64
  sourced : U64
  sent : Option RoceEmission
  timer : Option U64
  reason : Option TickPark
  rate : Option U64

def reportedRate (r : RoceGenerator) (reason : Option TickPark) : Option U64 :=
  if reason.isNone && r.next_psn < r.pacer.total_bytes then some r.controller.current_rate_bps
  else none

def complete (r : RoceGenerator) (reason : Option TickPark) (a : Charge) (m : Step Landing) :
    Step Output := do
  let dest ← m
  match dest with
  | .Err e => ok (.Err e)
  | .Ok l => ok (.Ok ⟨l, a.seq, a.sourced, a.sent, a.timer, reason, reportedRate r reason⟩)

/-- The ordinary arm after the two early parking checks. -/
def ordinary (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) : Step Output := do
  let paid ← charge i g r
  match paid with
  | .Err e => ok (.Err e)
  | .Ok a => complete r none a (route i a.g a.r a.sent)

def ordinaryCheck (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) :
    Option scalar.ExecutionError :=
  let s := senderState g r
  let c := senderConfig r
  let rate := r.controller.current_rate_bps.val
  match chargeCheck i g.flow c rate s with
  | some e => some e
  | none => routeCheck i g.flow c (debit c rate i.now.val s).1

def marked (r : RoceGenerator) : Option TickPark → RoceGenerator
  | some .WindowBlocked => {r with window_parked := true}
  | _ => r

/-- The full sender projection plus the event, counter and park information
    consumed by the rest of the host. -/
structure Matches (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (reason : Option TickPark) (out : SenderResult) (o : Output) : Prop where
  scheduled : Scheduled g (marked r reason) out.state out.stopQuery o.landing
  reasonEq : o.reason = reason
  rate : o.rate = reportedRate r reason
  emissionEq : o.sent.map emission = out.emission
  payload : o.sent.map (·.payload.val) = out.emission.map fun _ => i.node.val + i.count.val * i.seq.val
  seq : o.seq.val = i.seq.val + out.emission.isSome.toNat
  sourced : o.sourced.val = i.sourced.val + out.emission.isSome.toNat
  timer : o.timer.map UScalar.val =
    if out.emission.isSome && newTimer (senderConfig r) (senderState g r)
      then some (i.now.val + r.rto_ns.val) else none

theorem scheduled_paid {i : Input} {g : FlowGeneratorState} {r : RoceGenerator}
    {a : Charge} {d : SenderState × Option Emission} {s : SenderState} {q : Option Nat} {l : Landing}
    (p : Paid i g r d a) (h : Scheduled a.g a.r s q l) : Scheduled g r s q l := by
  refine ⟨h.observed, h.config.trans p.config, h.controller.trans p.controller,
    h.flow.trans p.flow, h.queryTime, h.next, ?_, ?_⟩
  · rw [h.departure, p.departure]
  · rw [h.parked, p.parked]

def OrdinaryDomain (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  ordinaryCheck i g r = none →
  let c := senderConfig r
  let rate := r.controller.current_rate_bps.val
  let d := debit c rate i.now.val (senderState g r)
  RouteDomain i c rate d.1 d.2

theorem ordinary_domain (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (hm : 0 < (senderConfig r).mtuBytes) (hw : WindowOK (senderConfig r))
    (ho : Ordered (senderState g r)) :
    OrdinaryDomain i g r := by
  intro _
  have ord := debit_ordered (senderConfig r) r.controller.current_rate_bps.val i.now.val
    (senderState g r) hm ho
  exact route_domain _ _ _ _ _ hw ord.1 ord.2

theorem ordinary_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (safe : OrdinaryDomain i g r) :
    let c := senderConfig r
    let rate := r.controller.current_rate_bps.val
    Agrees (ordinaryCheck i g r) (ordinary i g r)
      (Matches i g r none (onTick c rate rate i.now.val
        (controllerDue r.controller) (within i c) (senderState g r))) := by
  simp only [ordinary, ordinaryCheck, factor]
  cases charge_refines i g r with
  | error err hc he => exact .error err (by simp only [hc]) (by simp only [he, bind_ok])
  | success a hc he p =>
    simp only [hc, he, bind_ok, complete]
    have h := route_refines i a.g a.r a.sent
    simp only [p.flow, p.view, p.packet, p.config, p.controller] at h
    have h := h (fun checked => safe (by simp only [ordinaryCheck, hc, checked]))
    cases h with
    | error err hck hex => exact .error err hck (by simp only [hex, bind_ok])
    | success l hck hex post =>
      simp only [hex, bind_ok]
      refine .success _ hck rfl ⟨scheduled_paid p post, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [finish_emission]; exact p.packet
      · rw [finish_emission]; exact p.payload
      · rw [finish_emission]; exact p.seq
      · rw [finish_emission]; exact p.sourced
      · rw [finish_emission]; exact p.timer

end RoceTickProof
