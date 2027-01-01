import Proof.Dispatch.SwitchArm

/-! # One real switch completion, replayed

The Rust test `a_completion_wakes_for_the_next_packet`
(`executor/src/scalar/switch/tests.rs`) observes this call in a Scalar run:
at 5 ns packet 0 completes at switch 2 while packet 10 waits. The arm emits
one wake, and it names packet 10. The numbers below are the ones that test
asserts. The model's body admits exactly this outcome. -/

namespace DispatchProof.SwitchArm.Witness

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model

variable {H : Type} (image : SimulationImage (family (Role H))) (host : Discipline (Role H))
  (kept : Kept) (first second : Seen)

def switch : NodeDescriptor := ⟨2, .switch, 1⟩
def event (phase : U16) (seq : U64) (kind : event.EventKind) (payload : U64) : Raw :=
  ⟨⟨5#u64, phase, 2#u64, seq⟩, 2#u64, kind, payload⟩
def done : Raw := event 1#u16 1#u64 .TxComplete 0#u64

/-- Packet 0 is in service and packet 10 waits. The cursor is 3. -/
def before : RoleState (family (Role H)) .switch :=
  ⟨⟨false, 0, 3, [second], [first], kept, none⟩, [10], [0], []⟩

theorem admitted (mem : switch ∈ image.nodes)
    (plain : ∀ waiting seen, wakes kept waiting seen = waiting.head?)
    (ordered : Egress.CompletionOrder image switch done false [10]
      3#u64 true 10#u64) :
    ∃ rows r, Completes image (ports host) .SwitchTxComplete switch done false
      (before kept first second) 3#u64 rows none r := by
  refine ⟨_, _, (Completes.one rfl).mpr ⟨_, _, _, some 10#u64, _, mem, rfl, rfl, rfl, rfl, ⟨?_, ordered⟩, rfl, rfl, ?_, ?_, rfl, rfl,
    rfl, rfl⟩⟩
  · intro _; change 3 < U64.max; scalar_tac
  · exact (Holds.one rfl rfl).mpr ⟨List.nodup_singleton 10, by change 0 ∉ [10]; decide,
      List.nodup_nil, fun _ mem => absurd mem List.not_mem_nil⟩
  · simp [ports, switch, plain]

/-- The original replay with the run model's default settings. -/
theorem admitted_default (mem : switch ∈ image.nodes)
    (plain : ∀ waiting seen, wakes kept waiting seen = waiting.head?) :
    ∃ rows r, Completes { image with trimming := none } (ports host) .SwitchTxComplete switch done false
      (before kept first second) 3#u64 rows none r := by
  refine admitted { image with trimming := none } host kept first second mem plain ⟨?_, ?_, fun _ => ?_⟩
  · simp [EventCopyValid, SimulationImage.cut]
  · simp [SimulationImage.cut]
  · exact WakeOrder.intact rfl (by simp [SimulationImage.headerAt, SimulationImage.cut])

/-- **Every outcome the body admits is the observed one.** -/
theorem observed {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role H)) .switch}
    (plain : ∀ waiting seen, wakes kept waiting seen = waiting.head?)
    (call : Completes image (ports host) .SwitchTxComplete switch done false
      (before kept first second) 3#u64 rows req r) :
    rows.map Recorded.event = [event 2#u16 3#u64 .TxReady 10#u64] ∧ req = none ∧
      r.nextState.serviceQueue = [10] ∧ r.nextState.committedService = [] ∧
      r.nextState.privateState = ⟨true, 1, 4, [second], [], stepped kept [first] done, none⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := (Completes.one rfl).mp call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = some 10#u64 := by
    cases next with
    | none => simp [ports, switch, plain] at named
    | some n =>
      have : n.val = 10 := by simpa [ports, switch, plain] using named
      exact congrArg some (UScalar.eq_of_val_eq this)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Under PFC the specification passes over a head whose class is paused. -/
theorem passes_over {net : RustTime.image.SimulationImage} {sets : Paused} {a b : RustTime.image.PacketDescriptor}
    {f g : RustTime.image.FlowDescriptor} {rest : List Seen}
    (flow : flowAt net a.flow = some f) (flow' : flowAt net b.flow = some g)
    (closed : openAt sets (PfcControl.Admission.packetClass f a.kind) = false)
    (clear : openAt sets (PfcControl.Admission.packetClass g b.kind) = true) :
    firstOpen net sets (some (none, a) :: some (none, b) :: rest) = some b.id.val := by
  simp [firstOpen, descriptors, flow, flow', closed, clear]

/-- With credits, a winner that the credits cannot pay for waits. No smaller
    packet behind it is served in its place. -/
theorem waits {control : RustTime.image.CreditQueueState} {credit : RustTime.image.CreditEgressState}
    {a : RustTime.image.PacketDescriptor} {rest : List Seen} (own : control.egress = some credit)
    (short : credit.available_credits.val * credit.unit_bytes.val < a.size_bytes.val) :
    afforded control .Fifo (some (none, a) :: rest) = none := by
  simp [afforded, own, descriptors, winner, roundOf, CreditSpec.eligible, CreditProof.balance,
    RoundProof.packet, Nat.not_le.mpr short]

end DispatchProof.SwitchArm.Witness
