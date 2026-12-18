import Proof.QueuePfc.Trace

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open RustQueuePfc.event (Event EventKey event_phase NodeId PayloadId)
open RustQueuePfc.scalar (PfcFramePlan)
open LeanGuard.Days.LinkReplay

def framePacket (frame : PfcFramePlan) (id : U64) : PacketDescriptor :=
  ⟨id, frame.flow, 64#u64, false, .Pfc frame.header⟩

def frameEvent (node seq id target time : U64) (phase : U16) : Event :=
  ⟨⟨time, phase, node, seq⟩, target, .RemoteArrival, id⟩

inductive Rejection where
  | payload
  | arrival
  | sequence
  | nonMonotone

abbrev ChildResult := Except Rejection (PacketDescriptor × Event × U64)

/-- After channel resolution, excluding packet-store and child-vector
    operations. This composes the checked arithmetic and generated phase,
    payload and event-key comparison in scalar.rs:7468–7511 and :6671–6715.
    The final word is the switch's next sequence number. -/
def inlineChild (k : EventKey) (node count seq : U64) (frame : PfcFramePlan)
    (channel : RemoteChannel) : Result ChildResult := do
  let payload ← PayloadId.from_node_sequence node count seq
  match payload with
  | none => ok (.error .payload)
  | some id =>
    match U64.checked_add k.time_ns channel.min_delay_ns with
    | none => ok (.error .arrival)
    | some arrival =>
      match U64.checked_add seq 1#u64 with
      | none => ok (.error .sequence)
      | some next =>
        let phase ← event_phase .RemoteArrival
        let child := frameEvent node seq id channel.target arrival phase
        let failed ← core.cmp.PartialOrd.le.trait_default
          EventKey.Insts.CoreCmpPartialOrdEventKey child.key k
        if failed then ok (.error .nonMonotone) else ok (.ok (framePacket frame id, child, next))

abbrev room (node count seq : U64) : Prop :=
  seq.val < U64.max ∧ node.val + count.val * seq.val ≤ U64.max

def due (k : EventKey) (channel : RemoteChannel) := k.time_ns.val + channel.min_delay_ns.val

def childKey (k : EventKey) (node seq : U64) (channel : RemoteChannel) : DaysExecutor.EventKey :=
  ⟨due k channel, 0, node.val, seq.val⟩

/-- The same roots as Proof.Event are generated in this group so the
    dispatch proof can use its own concrete Rust EventKey type. -/
theorem cursor_refines (node count seq : U64) :
    if room node count seq then
      ∃ id next : U64, PayloadId.from_node_sequence node count seq = ok (some id) ∧
        U64.checked_add seq 1#u64 = some next ∧
        id.val = node.val + count.val * seq.val ∧ next.val = seq.val + 1
    else PayloadId.from_node_sequence node count seq = ok none := by
  have hs := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at hs
  unfold room
  simp only [PayloadId.from_node_sequence, lift, bind_ok]
  cases h : U64.checked_add seq 1#u64 with
  | none =>
    rw [h] at hs
    rw [ite_eq_right (by omega)]
    simp only [RustQueuePfc.core.option.Option.and_then, bind_ok, core.option.Option.map]
  | some next =>
    rw [h] at hs
    have hm := U64.checked_mul_bv_spec seq count
    rw [Nat.mul_comm seq.val] at hm
    simp only [RustQueuePfc.core.option.Option.and_then,
      show PayloadId.from_node_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        (seq, count) next = ok (U64.checked_mul seq count) from rfl, bind_ok]
    cases product : U64.checked_mul seq count with
    | none =>
      rw [product] at hm
      rw [ite_eq_right (by omega)]
      simp only [bind_ok, core.option.Option.map]
    | some x =>
      rw [product] at hm
      have ha := U64.checked_add_bv_spec x node
      simp only [
        PayloadId.from_node_sequence.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
        bind_ok]
      cases sum : U64.checked_add x node with
      | none =>
        rw [sum] at ha
        rw [ite_eq_right (by omega)]
        rfl
      | some id =>
        rw [sum] at ha
        rw [ite_eq_left (by omega)]
        refine ⟨id, next, ?_, rfl, by omega, hs.2.1⟩
        simp only [core.option.Option.map, RustQueuePfc.P.Insts.CoreOpsFunctionFnOnceTupleU64PayloadId.call_once,
          PayloadId.constructor, bind_tc_ok]

theorem child_order_refines (child parent : EventKey) :
    core.cmp.PartialOrd.le.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey child parent =
      ok (!decide (key parent < key child)) := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp,
    EventKey.Insts.CoreCmpOrd.cmp, NodeId.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU16.cmp,
    Nat.compare_eq_ite_lt child.origin_seq.val]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  repeat' split
  all_goals simp [bind_tc_ok, lt, key, DaysExecutor.EventKey.lexLT, Nat.compare_eq_lt,
    Nat.compare_eq_gt] at *
  all_goals omega

/-- Exact result, including zero delay. The sequence increment cannot
    fail after the generated payload constructor has succeeded. -/
theorem child_refines (k : EventKey) (node count seq : U64) (frame : PfcFramePlan)
    (channel : RemoteChannel) :
    let run := inlineChild k node count seq frame channel
    if room node count seq then
      if due k channel ≤ U64.max then
        if key k < childKey k node seq channel then
          ∃ id time next : U64, run = ok (.ok (framePacket frame id,
            frameEvent node seq id channel.target time 0#u16, next)) ∧
            id.val = node.val + count.val * seq.val ∧ time.val = due k channel ∧
            next.val = seq.val + 1
        else run = ok (.error .nonMonotone)
      else run = ok (.error .arrival)
    else run = ok (.error .payload) := by
  dsimp only
  have payload := cursor_refines node count seq
  by_cases fits : room node count seq
  · rw [ite_eq_left fits] at payload ⊢
    obtain ⟨id, next, okId, okNext, idVal, nextVal⟩ := payload
    simp only [inlineChild, okId, bind_ok]
    have ht := U64.checked_add_bv_spec k.time_ns channel.min_delay_ns
    cases sum : U64.checked_add k.time_ns channel.min_delay_ns with
    | none =>
      rw [sum] at ht
      rw [ite_eq_right (show ¬ due k channel ≤ U64.max from Nat.not_le.mpr ht)]
    | some time =>
      rw [sum] at ht
      rw [ite_eq_left (show due k channel ≤ U64.max from ht.1)]
      have phase : event_phase .RemoteArrival = ok 0#u16 := rfl
      have stamp : key (frameEvent node seq id channel.target time 0#u16).key =
          childKey k node seq channel := by
        simp only [frameEvent, key, childKey, due, ht.2.1]
        rfl
      simp only [okNext, phase, bind_ok, child_order_refines, stamp]
      split
      · rename_i h
        exact ⟨id, time, next, by simp [h], idVal, ht.2.1, nextVal⟩
      · rename_i h
        simp [h]
  · rw [ite_eq_right fits] at payload ⊢
    simp only [inlineChild, payload, bind_ok]

end QueuePfcProof
