import Proof.Constant.Timing

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar

/-- Inputs after the host has located the generator and the packet. -/
structure Input where
  node : NodeId
  nodeCount : U64
  sequence : U64
  sourced : U64
  stop : U64
  trigger : Event
  packet : PacketDescriptor

def matched (slot : ScheduledEmission) (e : Event) : Prop :=
  slot.status = .Scheduled ∧ slot.departure_time_ns = e.key.time_ns ∧ slot.payload = e.payload

/-- Short-circuit comparisons from scalar.rs:2129–2132. -/
def accepts (slot : ScheduledEmission) (e : Event) : Result Bool := do
  let inactive ← GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.ne slot.status .Scheduled
  if inactive then ok false
  else if slot.departure_time_ns ≠ e.key.time_ns then ok false
  else
    let wrong ← PayloadId.Insts.CoreCmpPartialEqPayloadId.ne slot.payload e.payload
    ok (!wrong)

theorem accepts_iff (slot : ScheduledEmission) (e : Event) :
    (accepts slot e = ok true ↔ matched slot e) ∧
    (accepts slot e = ok false ↔ ¬ matched slot e) := by
  have hn (s : GeneratorStatus) :
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.ne s .Scheduled =
      ok (match s with | .Scheduled => false | _ => true) := by
    cases s <;> simp only [core.cmp.PartialEq.ne.default,
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, bind_tc_ok] <;> rfl
  unfold accepts
  rw [hn, bind_ok]
  cases h : slot.status <;> by_cases t : slot.departure_time_ns = e.key.time_ns <;>
    simp [matched, h, t, core.cmp.PartialEq.ne.default, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
      UScalar.eq_equiv]

/-- The actual scheduled-emission type and the next local payload cursor. -/
structure Installation where
  emission : ScheduledEmission
  sequence : U64
  packet : Option PacketDescriptor

def successor (i : Input) (c : ConstantGenerator) (id : PayloadId) : PacketDescriptor :=
  ⟨id, i.packet.flow, c.packet_size_bytes, false, .Data⟩

/-- Manual sequencing of the status match, filter, allocation and field
    writes at scalar.rs:2171–2210. The allocation call is translated. -/
def install (i : Input) (c : ConstantGenerator) (old : ScheduledEmission) (candidate : Option U64) :
    Result (Except ExecutionError Installation) := do
  let status := match candidate with
    | some t => if t ≤ i.stop then GeneratorStatus.Scheduled else GeneratorStatus.Stopped
    | none => GeneratorStatus.Finished
  let due ← filtered i.stop candidate
  match due with
  | some t =>
    let id ← allocate_payload_id i.node i.nodeCount i.sequence
    match id with
    | none => ok (.error (.PayloadSequenceOverflow i.node))
    | some payload =>
      match U64.checked_add i.sequence 1#u64 with
      | none => ok (.error (.PayloadSequenceOverflow i.node))
      | some cursor =>
        ok (.ok ⟨⟨.Scheduled, t, payload⟩, cursor, some (successor i c payload)⟩)
  | none =>
    let pending := { old with status, departure_time_ns := candidate.getD old.departure_time_ns }
    ok (.ok ⟨pending, i.sequence, none⟩)

def payload (i : Input) : Nat := i.node.val + i.nodeCount.val * i.sequence.val

def space (i : Input) : Bool := decide (i.sequence.val < U64.max ∧ payload i ≤ U64.max)

def deadline (i : Input) (c : ConstantGenerator) : Nat :=
  i.trigger.key.time_ns.val + c.interval_ns.val

def planned (i : Input) (c : ConstantGenerator) (old : ScheduledEmission) (live : Bool) :
    Installation :=
  if live then
    if deadline i c ≤ i.stop.val then
      ⟨⟨.Scheduled, word (deadline i c), word (payload i)⟩, word (i.sequence.val + 1),
        some (successor i c (word (payload i)))⟩
    else ⟨⟨.Stopped, word (deadline i c), old.payload⟩, i.sequence, none⟩
  else ⟨{ old with status := .Finished }, i.sequence, none⟩

def due (i : Input) (c : ConstantGenerator) (live : Bool) : Bool :=
  live && decide (deadline i c ≤ i.stop.val)

/-- Only a scheduled successor requires payload space. The stopped timer
    records the candidate time but keeps the old payload. -/
theorem install_refines (i : Input) (c : ConstantGenerator) (old : ScheduledEmission) (live : Bool)
    (fit : live → deadline i c ≤ U64.max) :
    install i c old (if live then some (word (deadline i c)) else none) =
      ok (if due i c live && !space i then .error (.PayloadSequenceOverflow i.node)
          else .ok (planned i c old live)) := by
  cases live with
  | false => simp [install, filter_refines, due, planned]
  | true =>
    have fit' := fit rfl
    by_cases before : deadline i c ≤ i.stop.val
    · simp only [install, filter_refines, due, planned, Option.filter, word_eq fit',
        before, decide_true, Bool.true_and, ite_true, bind_ok, allocated, space, payload,
        added, show (1#u64).val = 1 from rfl]
      by_cases room : i.sequence.val < U64.max ∧
          i.node.val + i.nodeCount.val * i.sequence.val ≤ U64.max
      · have inc : i.sequence.val + 1 ≤ U64.max := by omega
        simp [room, inc]
      · simp [room]
    · simp [install, filter_refines, due, planned, Option.filter, word_eq fit',
        UScalar.le_equiv, before]

end ConstantProof
