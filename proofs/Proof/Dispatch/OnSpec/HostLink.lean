import Proof.Credit.HostReady
import Proof.Dispatch.HostDraft
import Proof.Dispatch.Occurs

/-! # The link of a host after a step

The link of a host keeps who waits at the card, where the next round starts, the paused classes, the credits, and the
telemetry of the HPCC flows. `LinkStep` says what a step does to each of them. The senders that wait at the card are always
those that have a packet to send now (`Attended`), so the senders of the host determine them. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm CardSpec

/-- What the link keeps for HPCC. -/
def hpccOf (port : Option image.HostPfcState) : Option hpcc.HostHpccState :=
  match port.bind (·.extra) with
  | some (.Hpcc hpcc) | some (.CreditHpcc _ hpcc) => some hpcc
  | _ => none

/-- **The credits of the link after a packet of `size` bytes has left**, or after a step without a packet. The packet pays its
    units (`CreditSpec.charge`). -/
def LinkPays (size : Option Nat) (port port' : Option image.HostPfcState) : Prop :=
  match creditOf port, creditOf port' with
  | none, none => True
  | some c, some c' => CreditProof.grant c' = CreditProof.grant c ∧
      match size with
      | none => c' = c
      | some n => CreditSpec.charge (CreditProof.balance c) n = some (CreditProof.balance c')
  | _, _ => False

/-- **The link of a host after a step.** `senders` are the senders after it. A step with a packet of `size` bytes pays for it.
    After it the round of the card starts at the place `next`, or it stays as it was. -/
structure LinkStep (net : image.SimulationImage) (senders : List image.FlowGeneratorState) (next : Option Nat) (size : Option Nat)
    (port port' : Option image.HostPfcState) : Prop where
  waits : Attended net senders (waitingOf port')
  next' : port'.map (·.next.val) = port.map fun link => next.getD link.next.val
  paused : port'.map (·.paused_by_controller) = port.map (·.paused_by_controller)
  pays : LinkPays size port port'
  telemetry : hpccOf port' = hpccOf port

variable {net : image.SimulationImage} {l senders : List image.FlowGeneratorState} {port port' after : Option image.HostPfcState}

theorem LinkPays.same (credit : creditOf port' = creditOf port) : LinkPays none port port' := by
  unfold LinkPays
  rw [credit]
  cases creditOf port <;> simp

/-- A step that does not touch the link. -/
theorem LinkStep.rest (waits : Attended net senders (waitingOf port)) : LinkStep net senders none none port port :=
  ⟨waits, rfl, rfl, .same rfl, rfl⟩

/-- `reseat` changes only who waits. -/
theorem reseat_rest {node : event.NodeId} {class' : U8} {place : Usize} {waited : Bool} {g' : image.FlowGeneratorState}
    (run : scalar.host.reseat node port class' place waited g' = ok (.Ok (), after)) :
    after = port ∨ ∃ link sets, port = some link ∧ after = some { link with waiting := sets } := by
  unfold scalar.host.reseat at run
  obtain ⟨waits, _, run⟩ := bound run
  split at run
  · cases same run; exact .inl rfl
  · unfold scalar.card.seat at run
    cases port with
    | none => simp at run
    | some link =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨⟨_, _⟩, _, run⟩ := bound run
      dsimp only [uncurry] at run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := bound run; cases same run; exact .inr ⟨link, _, rfl, rfl⟩
      · obtain ⟨⟨_, _⟩, _, run⟩ := bound run; cases same run; exact .inr ⟨link, _, rfl, rfl⟩

/-- **After a step of the sender at `place`** without a packet, it waits at the card exactly if it has a packet to send now. -/
theorem LinkStep.reseat {node : event.NodeId} {class' : U8} {place : Usize} {waited : Bool} {g g' : image.FlowGeneratorState}
    (old : Attended net l (waitingOf port)) (at' : l[place.val]? = some g) (flow : g'.flow = g.flow)
    (own : scalar.image_flow_priority net g.flow = ok (.Ok class')) (was : scalar.card.waits g = ok waited)
    (run : scalar.host.reseat node port class' place waited g' = ok (.Ok (), after)) :
    LinkStep net (l.set place.val g') none none port after := by
  have waits := (old.reseat at' flow own was run).1
  rcases reseat_rest run with rfl | ⟨link, sets, rfl, rfl⟩
  · exact .rest waits
  · exact ⟨waits, rfl, rfl, .same rfl, rfl⟩

/-! ## A packet leaves -/

/-- The units that a packet pays. -/
theorem charged {c : image.CreditEgressState} {stamp : Option Nat} {packet : image.PacketDescriptor}
    (fits : packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    CreditSpec.charge (CreditProof.balance c) packet.size_bytes.val = some (CreditProof.balance (pay c (some (stamp, packet)))) := by
  have value : (pay c (some (stamp, packet))).available_credits.val =
      c.available_credits.val - CreditSpec.cost c.unit_bytes.val packet.size_bytes.val := by
    have := c.available_credits.hBounds
    simp only [pay, UScalar.val, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    change _ - _ < 2 ^ 64
    have : c.available_credits.val < 2 ^ 64 := by simpa using this
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
  unfold CreditSpec.charge
  rw [ite_eq_left (show packet.size_bytes.val ≤ (CreditProof.balance c).free * (CreditProof.balance c).quantum from fits)]
  simp only [CreditProof.balance, value]
  rfl

theorem credit_billed (packet : Seen) (port : Option image.HostPfcState) :
    creditOf (billed packet port) = (creditOf port).map (pay · packet) := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

/-- **After the packet of a step has left**, for a step that has changed the link from `port` to `mid`. -/
theorem LinkStep.billed {next : Option Nat} {mid : Option image.HostPfcState} {stamp : Option Nat} {packet : image.PacketDescriptor}
    (step : LinkStep net senders next none port mid)
    (fits : ∀ c, creditOf port = some c → packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    LinkStep net senders next (some packet.size_bytes.val) port (billed (some (stamp, packet)) mid) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(billed_card _ _).1]; exact step.waits
  · rw [← step.next']; cases mid <;> rfl
  · rw [← step.paused]; cases mid <;> rfl
  · have pays := step.pays
    unfold LinkPays at pays ⊢
    rw [credit_billed]
    cases was : creditOf port with
    | none =>
      rw [was] at pays
      cases now : creditOf mid with
      | none => trivial
      | some c => rw [now] at pays; exact pays
    | some c =>
      rw [was] at pays
      cases now : creditOf mid with
      | none => rw [now] at pays; exact pays
      | some c' =>
        rw [now] at pays
        obtain ⟨_, rfl⟩ := pays
        exact ⟨rfl, charged (fits _ was)⟩
  · rw [← step.telemetry]; rcases mid with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

/-- **The first packet of the queue leaves.** After a control packet the round of the card goes on as before, and after any other
    packet it starts again. -/
theorem LinkStep.leaves {stamp : Option Nat} {packet : image.PacketDescriptor} (waits : Attended net senders (waitingOf port))
    (fits : ∀ c, creditOf port = some c → packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    LinkStep net senders (if control packet.kind then none else some 0) (some packet.size_bytes.val) port
      (HostArm.billed (some (stamp, packet)) (rounded (some (stamp, packet)) port)) := by
  refine LinkStep.billed ?_ fits
  by_cases on : control packet.kind = true
  · have same' : rounded (some (stamp, packet)) port = port := by cases port <;> simp [rounded, on]
    rw [ite_eq_left on, same']
    exact .rest waits
  · have eq : rounded (some (stamp, packet)) port = port.map fun link => { link with next := 0#usize } := by
      cases port <;> simp [rounded, on]
    rw [ite_eq_right on, eq]
    refine ⟨?_, ?_, ?_, .same ?_, ?_⟩
    · cases port <;> exact waits
    all_goals rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

/-- **The card has taken the sender at `place`.** The next round starts behind it. -/
theorem LinkStep.served {node : event.NodeId} {class' : U8} {place : Usize} {g g' : image.FlowGeneratorState} {seated : Option image.HostPfcState}
    {stamp : Option Nat} {packet : image.PacketDescriptor}
    (old : Attended net l (waitingOf port)) (at' : l[place.val]? = some g) (flow : g'.flow = g.flow)
    (own : scalar.image_flow_priority net g.flow = ok (.Ok class')) (was : scalar.card.waits g = ok true)
    (run : scalar.host.reseat node port class' place true g' = ok (.Ok (), seated)) (round : scalar.card.served seated place = ok after)
    (fits : ∀ c, creditOf port = some c → packet.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val) :
    LinkStep net (l.set place.val g') (some (place.val + 1)) (some packet.size_bytes.val) port
      (HostArm.billed (some (stamp, packet)) after) := by
  refine LinkStep.billed ?_ fits
  have sat := LinkStep.reseat old at' flow own was run
  unfold scalar.card.served at round
  cases seated with
  | none =>
    cases same round
    exact ⟨sat.waits, by have := sat.next'; cases port <;> simp at this ⊢, sat.paused, sat.pays, sat.telemetry⟩
  | some link =>
    dsimp only at round
    obtain ⟨next, more, round⟩ := bound round
    cases same round
    have value : next.val = place.val + 1 := by
      have := UScalar.add_equiv place 1#usize
      rw [more] at this
      exact this.2.1
    refine ⟨sat.waits, ?_, sat.paused, ?_, ?_⟩
    · have := sat.next'
      cases port with
      | none => simp at this
      | some _ => simp [value]
    · have := sat.pays
      exact this
    · rw [← sat.telemetry]; rfl

/-! ## The link at the start of a step -/

theorem credit_unrecorded (port : Option image.HostPfcState) : creditOf (unrecorded port) = creditOf port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

/-- **In each state of the run** the senders that wait at the card of a host are those that have a packet to send now. -/
theorem OccursAt.attended {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) :
    Attended net k.state.generators.val (waitingOf k.state.pfc) := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have gens : (HostArm.senders x)[slot]? = some s.generators.val := by simp [HostArm.senders, host]
  obtain ⟨o, other, eq⟩ : ∃ o, (others x)[slot]? = some o ∧ o.waiting = waitingOf s.pfc := by
    simp [others, host]
  have := (still.attended.at' gens other).1
  rw [eq] at this
  rw [state]
  simpa only [HostArm.erase, waiting_unrecorded] using this

end DispatchProof.OnSpec
