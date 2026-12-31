import DaysExecutor.Transition

/-! # The rule for a withdrawn resend timer, on real steps and on wrong ones

`TimerUpdateValid` of the run model has one rule for a departure event of BBR that withdraws the resend timer of its flow. `tests/bbr_witness.rs`
writes each such step of its runs in a line. `accepts` puts the line into the model and decides the rule, and `wrong` changes the line in
five ways, each of which the rule must refuse. -/

namespace DispatchProof.TimerWitness

open DaysExecutor

/-- One line of the test. -/
structure Step where
  flow : Nat
  now : Nat
  token : Nat
  /-- SND.UNA and SND.NXT before the event. -/
  una : Nat
  sent : Nat
  stop : Nat
  node : Nat
  /-- The resend timers of the host: flow, packet and deadline. -/
  before : List (Nat × Nat × Nat)
  after : List (Nat × Nat × Nat)
  /-- The packets in the queue of the host and in service. -/
  copies : List Nat
  queue : List Nat
  /-- The timeouts that wait, and those that the event adds: packet, time and number. -/
  waiting : List (Nat × Nat × Nat)
  added : List (Nat × Nat × Nat)
  /-- Data packets: flow and sequence number. -/
  data : List (Nat × Nat × Nat)
  kind : EventKind := .pacingTimer
  /-- The withdrawn timer, if it is not that of the flow. -/
  withdrawn : Option (Nat × Nat) := none
  /-- The packet of the event, if it is that of another flow. -/
  rung : Option Nat := none
deriving Repr

/-- The state of the host: its timers, and the interval of the flow. -/
private abbrev Rows : StateFamily := fun _ => List (FlowId × ArmedTimer) × (Nat × Nat)

private def timers (l : List (Nat × Nat × Nat)) : List (FlowId × ArmedTimer) := l.map fun (flow, packet, time) => (flow, ⟨.tcp packet, time⟩)

def Step.host (s : Step) : NodeDescriptor := ⟨s.node, .host, 0⟩

private def Step.image (s : Step) : SimulationImage Rows where
  stopTimeNs := s.stop
  nodes := [s.host]
  stateArena := fun _ => []
  links := []
  channels := []
  initialEvents := []
  initialNextOriginSeq := fun _ => 0
  initialPacketStore := fun _ => []
  pinnedPayloads := fun _ => s.token :: s.rung.toList
  packetIdentity := fun p => match s.data.lookup p with
    | some (flow, _) => ⟨p, flow, 1, .data⟩
    | none => ⟨p, if s.rung = some p then s.flow + 1000 else s.flow, 0, .rocePacingTimer⟩
  payloadBytes := fun _ => 1
  armedTimers := fun _ st => st.privateState.1
  tcpAttempt := fun p => (s.data.lookup p).bind fun (flow, start) => if flow = s.flow then some start else none
  tickSenders := [(s.flow, .bbr s.token fun _ st => st.privateState.2)]

private def Step.timeout (s : Step) : Nat × Nat × Nat → Event := fun (packet, time, seq) =>
  ⟨⟨time, eventPhase .retransmissionTimeout, s.node, seq⟩, s.node, .retransmissionTimeout, packet, false⟩

private def Step.event (s : Step) : Event := ⟨⟨s.now, eventPhase s.kind, s.node, 0⟩, s.node, s.kind, s.rung.getD s.token, false⟩

/-- **The rule of the run model for this step.** -/
def accepts (s : Step) : Bool :=
  let old := match s.withdrawn with
    | some t => some t
    | none => s.before.lookup s.flow
  let state : RoleState Rows s.host.kind := (⟨(timers s.before, (s.una, s.sent)), s.copies, [], []⟩ : RoleState Rows .host)
  let result : TransitionResult Rows s.host.kind :=
    show TransitionResult Rows .host from
    { nextState := ⟨(timers s.after, (s.una, s.sent)), s.queue, [], []⟩, children := s.added.map s.timeout
      packetReferenceIncrements := [], packetReferenceConsumptions := [], summaryDelta := RunSummary.zero
      observedPackets := [], departures := [], arrivals := [], decisions := []
      supersededTimer := old.map fun (packet, time) => ⟨.tcp packet, time⟩ }
  decide (TimerUpdateValid s.image s.host s.event state result (s.waiting.map s.timeout))

private def edit (l : List (Nat × Nat × Nat)) (flow : Nat) (f : Nat × Nat → Nat × Nat) : List (Nat × Nat × Nat) :=
  l.map fun (g, t) => if g = flow then (g, f t) else (g, t)

/-- The new timer names the packet `p`. -/
private def Step.names (s : Step) (p : Nat) : Step :=
  { s with after := edit s.after s.flow fun t => (p, t.2), added := s.added.map fun t => (p, t.2) }

/-- **Wrong steps.** Each differs from the step `s` in one thing. -/
def wrong (s : Step) : List (String × Step) :=
  let other := s.flow + 1000
  let theirs := s.token + 1000
  let timed := { s with before := (other, theirs, s.stop) :: s.before, waiting := (theirs, s.stop, 0) :: s.waiting
                        data := (theirs, other, 0) :: s.data }
  let old := ((s.before.lookup s.flow).getD (0, 0)).1
  [("the timer of another flow", { timed with withdrawn := some (theirs, s.stop), after := s.after }),
   ("no new timer", { s with after := s.after.filter (·.1 ≠ s.flow), added := [] }),
   ("a packet that was sent before", { s.names old with queue := old :: s.queue }),
   ("a packet that waited before", { s with copies := ((s.after.lookup s.flow).getD (0, 0)).1 :: s.copies }),
   ("a packet outside the queue", { s with queue := s.queue.filter (· ≠ ((s.after.lookup s.flow).getD (0, 0)).1) }),
   ("the start of service", { s with kind := .txReady }),
   ("a resend timer", { s with kind := .retransmissionTimeout }),
   ("the departure event of another flow", { s with rung := some theirs })]

/-- Three numbers at a time. -/
private def triples : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: rest => (a, b, c) :: triples rest
  | _ => []

/-- Read a line. -/
def read (parts : List (List String)) : Option Step := do
  let [head, before, after, copies, queue, waiting, added, data] ← parts.mapM (·.mapM String.toNat?) | none
  let [flow, now, token, una, sent, stop, node] := head | none
  some { flow, now, token, una, sent, stop, node, copies, queue, before := triples before, after := triples after
         waiting := triples waiting, added := triples added, data := triples data }

end DispatchProof.TimerWitness
