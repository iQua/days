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
  ⟨⟨false, 0, 3, [second], [first], kept⟩, [10], [0], []⟩

theorem admitted (mem : switch ∈ image.nodes)
    (plain : (kept.queues.head?.bind fun q => Completion.pfcOf q.pfc) = none) :
    ∃ rows r, Completes image (creditless host) .SwitchTxComplete switch done false
      (before kept first second) 3#u64 rows none r := by
  refine ⟨_, _, _, _, _, some 10#u64, _, mem, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl,
    rfl, rfl⟩
  · intro _; change 3 < U64.max; scalar_tac
  · exact ⟨List.nodup_singleton 10, by change 0 ∉ [10]; decide,
      List.nodup_nil, fun _ mem => absurd mem List.not_mem_nil⟩
  · simp [creditless, switch, plain]

/-- **Every outcome the body admits is the observed one.** -/
theorem observed {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role H)) .switch}
    (plain : (kept.queues.head?.bind fun q => Completion.pfcOf q.pfc) = none)
    (call : Completes image (creditless host) .SwitchTxComplete switch done false
      (before kept first second) 3#u64 rows req r) :
    rows.map Recorded.event = [event 2#u16 3#u64 .TxReady 10#u64] ∧ req = none ∧
      r.nextState.serviceQueue = [10] ∧ r.nextState.committedService = [] ∧
      r.nextState.privateState = ⟨true, 1, 4, [second], [], stepped kept [first] done⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = some 10#u64 := by
    cases next with
    | none => simp [creditless, switch, plain] at named
    | some n =>
      have : n.val = 10 := by simpa [creditless, switch, plain] using named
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

end DispatchProof.SwitchArm.Witness
