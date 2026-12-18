import Proof.RoceTick.Tape

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- The owner map stays constant as flows interleave. Each host shares
    its own payload sequence and sourced count between its senders. -/
structure Network where
  stop : U64
  horizon : Option Nat
  count : U64
  owner : Nat → event.NodeId

structure Pair where
  g : FlowGeneratorState
  r : RoceGenerator
  dataClass : U8

structure Counters where
  seq : U64
  sourced : U64

structure World where
  pairs : Nat → Option Pair
  hosts : Nat → Counters

def start (hosts : Nat → Counters) : World := ⟨fun _ => none, hosts⟩

def Pair.config (a : Pair) := senderConfig a.r
def Pair.view (a : Pair) := senderState a.g a.r
def Pair.rate (a : Pair) := a.r.controller.current_rate_bps.val
def Pair.flow (a : Pair) := a.g.flow.val
def Pair.node (a : Pair) (d : Network) := d.owner a.flow
def Pair.slot (a : Pair) (d : Network) := ((a.node d).val, a.flow)

def params (d : Network) (s : World) (a : Pair) (k : event.EventKey) : Input :=
  let n := a.node d
  let h := s.hosts n.val
  ⟨k.time_ns, d.stop, n, d.count, h.seq, h.sourced⟩

def advance (a : Pair) (o : Output) : Pair := ⟨o.landing.g, o.landing.r, a.dataClass⟩

def write (d : Network) (s : World) (a : Pair) (o : Output) : World where
  pairs f := if f = a.flow then some (advance a o) else s.pairs f
  hosts n := if n = (a.node d).val then ⟨o.seq, o.sourced⟩ else s.hosts n

/-- A fixed-rate or pristine queue pair. -/
structure Steady (a : Pair) : Prop where
  config : validSenderConfig a.config
  interval : validNoccInterval a.config
  state : validSenderState a.config a.view
  rate : a.rate = a.config.initialRateBps
  due : controllerDue a.r.controller = maxU64
  unparked : a.r.pacer_armed = true → a.r.window_parked = false

def Initial (a : Pair) : Prop :=
  Steady a ∧ a.view = initialSender a.config a.view.gridAnchorNs a.rate

/-- No separate initial-state validity assumption is needed. -/
theorem begin_pair (a : Pair) (cfg : validSenderConfig a.config)
    (interval : validNoccInterval a.config) (rate : a.rate = a.config.initialRateBps)
    (due : controllerDue a.r.controller = maxU64) (clear : a.r.window_parked = false)
    (origin : a.view = initialSender a.config a.view.gridAnchorNs a.rate) :
    Initial a := by
  refine ⟨⟨cfg, interval, ?_, rate, due, fun _ => clear⟩, origin⟩
  apply view_valid
  change Logical a.config a.view
  rw [origin]
  have status := first_status a.config a.view.gridAnchorNs a.rate cfg (U64.le_max _)
  simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at cfg
  have mtu : 0 < a.config.mtuBytes := cfg.1
  have pos : 0 < a.config.totalBytes := cfg.2.2.1
  have empty : (a.config.mtuBytes - 1) / a.config.mtuBytes = 0 :=
    Nat.div_eq_of_lt (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try rw [status]
  all_goals simp [initialSender, boundary, empty, onGrid, Nat.ne_of_lt pos]
  all_goals split <;> simp

/-- Host dispatch and time conditions. Only the first event on each
    flow supplies initial validity. Every further one takes the actual
    updated generator, RoCE state and class from the preceding event. -/
structure Dispatch (d : Network) (s : World) (a : Pair) (k : event.EventKey) : Prop where
  previous : match s.pairs a.flow with
    | none => Initial a
    | some b => b = a
  armed : a.r.pacer_armed = true
  departure : a.g.next_emission.departure_time_ns = k.time_ns
  phase : k.phase.val = 1
  within : k.time_ns.val ≤ d.stop.val
  early : ∀ t, d.horizon = some t → k.time_ns.val < t
  room : k.time_ns.val + a.config.rtoNs ≤ maxU64

structure Arrives (d : Network) (s : World) (a : Pair) (k : event.EventKey) : Prop
    extends Dispatch d s a k where
  pending : a.view.rtoDeadlineNs.all (k.time_ns.val ≤ ·)

/-- Ordered only within each sender by the carried state. Global key
    order is a separate scheduling condition for the full logfile. -/
inductive History (d : Network) : World → List SenderRow → World → Prop
  | done (s) : History d s [] s
  | step {s z a k o rec ws} (line : Nat)
      (arrival : Arrives d s a k)
      (run : tick (params d s a k) a.g a.r false = ok (.Ok o))
      (observed : record (params d s a k) a.g a.r a.r.controller k a.dataClass o =
        ok (.Roce (.Sender rec)))
      (tail : History d (write d s a o) ws z) : History d s (senderRow rec line :: ws) z

/-- The end condition refers only to sender timers in the actual final
    machine state, independently of any checker result. -/
def Ends (d : Network) (s : World) : Prop :=
  ∀ id a, s.pairs id = some a → Drained (limit d.stop.val d.horizon) a.view

theorem steady_next (a : Pair) (o : Output) (i : Input) (k : event.EventKey)
    (steady : Steady a) (ready : Ready i a.g a.r k) (h : Faithful i a.g a.r false o) :
    Steady (advance a o) := by
  have same : (advance a o).config = a.config := by
    unfold Pair.config advance
    rw [h.scheduled.config]
    match reason a.g a.r false with | none | some .ClassPaused | some .WindowBlocked => rfl
  have controller : (advance a o).r.controller = a.r.controller := by
    simp only [advance, h.scheduled.controller]
    match reason a.g a.r false with | none | some .ClassPaused | some .WindowBlocked => rfl
  have valid := Matches.valid h (domain_valid _ _ ready.config ready.state).mtu
    ready.state ready.next.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact steady.config
  · rw [same]; exact steady.interval
  · rw [same]; exact valid
  · rw [same, Pair.rate, controller]; exact steady.rate
  · rw [controller]; exact steady.due
  · intro armed
    have live : (predicted i a.g a.r false).state.pacer = .armed := by
      rw [← h.scheduled.observed.state]
      change o.landing.r.pacer_armed = true at armed
      simp [senderState, armed, pacerFor]
    change o.landing.r.window_parked = false
    rw [h.scheduled.parked, live, ite_eq_right (by simp)]
    have previous := steady.unparked ready.armed
    unfold predicted at live
    cases why : reason a.g a.r false with
    | none => exact previous
    | some gate =>
      rw [why] at live
      cases gate <;> simp [reference, onPausedTick, onWindowBlockedTick, settle] at live
      all_goals split at live <;> contradiction

end RoceTickProof
