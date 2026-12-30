import Proof.Queue.Service

/-! The arrival half of the ramp log. In departure mode only a refusal
of the data queue writes now. A PFC veto has no policy answer. -/

namespace DepartureProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

def arrivalRow (e : Event) (slot bytes : U64) (pkt : PacketDescriptor) (p : model.EcnRampPolicy)
    (a : QueueAdmissionAction) : AqmTransitionRecord where
  key := e.key
  node := e.target
  queue_id := slot
  payload := pkt.id
  queued_bytes_before := bytes
  packet_size_bytes := pkt.size_bytes
  ecn_before := pkt.ecn_marked
  ecn_after := match a with | .Mark => true | _ => pkt.ecn_marked
  policy := p
  action := match a with
    | .Enqueue | .High => .Enqueue
    | .Mark => .Mark
    | .Drop => .Drop
    | .Trim => .Trim

def logNow (e : Event) (slot bytes : U64) (pkt : PacketDescriptor) :
    model.DropMarkPolicy → Option QueueAdmissionAction → Option AqmTransitionRecord
  | .EcnRamp p, some a => some (arrivalRow e slot bytes pkt p a)
  | .EcnRampAtDeparture p, some .Drop => some (arrivalRow e slot bytes pkt p .Drop)
  | .EcnRampAtDeparture p, some .Trim => some (arrivalRow e slot bytes pkt p .Trim)
  | _, _ => none

/-- The actual arrival filter and the complete row it passes to the
vector. The caller supplies the queue and its raw decision. -/
theorem observe_ramp (s : TransitionState) (e : Event) (state slot : Usize) (bytes : U64)
    (pkt : PacketDescriptor) (choice : Option QueueAdmissionAction)
    (ss : SwitchState) (q : SwitchQueueState)
    (switchAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SwitchState)
      s.switch_states state = ok ss)
    (queueAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SwitchQueueState)
      ss.queues slot = ok q) :
    scalar.switch.TransitionState.observe_ramp s e state slot bytes pkt choice =
      (match logNow e (UScalar.cast .U64 slot) bytes pkt q.drop_mark choice with
      | none => ok s
      | some r => do
        let v ← alloc.vec.Vec.push s.aqm_transitions r
        ok { s with aqm_transitions := v }) := by
  rcases choice with _ | (_ | _ | _ | _ | _) <;> cases pol : q.drop_mark <;>
    simp only [scalar.switch.TransitionState.observe_ramp, switchAt, bind_ok, queueAt, pol,
      logNow, lift, Bool.false_eq_true, ite_false, ite_true, scalar.queue.aqm_record] <;> rfl

/-- A cut is a refusal of the *low* queue. It carries the arriving
packet's size and CE, even though the high queue charges fewer bytes. -/
theorem cut_row (e : Event) (slot bytes : U64) (pkt : PacketDescriptor) (p : model.EcnRampPolicy) :
    let r := arrivalRow e slot bytes pkt p .Trim
    logNow e slot bytes pkt (.EcnRampAtDeparture p) (some .Trim) = some r ∧
    logNow e slot bytes pkt (.EcnRamp p) (some .Trim) = some r ∧
    r.action = .Trim ∧ r.ecn_before = r.ecn_after ∧
    QueueSpec.aqmRow (.ramp (QueueProof.ramp (EcnProof.cfg p))) bytes.val (QueueRole.packetOf pkt) .drop =
      some ⟨r.queued_bytes_before.val, r.packet_size_bytes.val, r.ecn_before, r.ecn_after, .drop⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DepartureProof
