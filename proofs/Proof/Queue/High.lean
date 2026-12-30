import Proof.Queue.Arrival

/-! Offloading a decision to the trim adapter. The high class bypasses
both the waiting data and its charge, but it may wake the same idle port. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

variable {K C Q : Type} (lanes : pfc.order.Lane K) (ctrl : pfc.reception.Controllers C)
  (ops : scalar.queue.Waiting Q) (e : Event) (slot : U64)
  (pkt : PacketDescriptor) (flow : FlowDescriptor) (pol : model.DropMarkPolicy) (cap seed : U64)
  (b : pfc.egress.Buffer K) (link : Option LinkId) (busy : Option PayloadId) (pending : Bool)
  (drops : U64) (q : Q) (place : scalar.queue.Place) (count : U64)

/-- A precomputed enqueue, mark or refusal has exactly the unmonitored
queue effect of making the decision in the ordinary closure. -/
theorem precomputed (n : ops.count q = ok count) (a : QueueSpec.Action)
    (answer : scalar.queue.decide pol cap count b.bytes pkt seed e slot = ok (.Ok (QueueProof.answer a))) :
    let port : pfc.egress.PortState C := { sets := none, link, busy }
    scalar.queue.arrive lanes ctrl ops e slot pkt flow none pol cap seed b port pending drops q place
        (some (QueueProof.answer a)) =
      scalar.queue.arrive lanes ctrl ops e slot pkt flow none pol cap seed b port pending drops q place none := by
  simp only [scalar.queue.arrive, n, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
    pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false, pfc.threshold.arrive, uncurry,
    scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
    answer]

/-- The extracted shared egress step does not insert a high or freshly
trimmed packet a second time, debit the low queue or use a data placement.
Both cases reserve the same wake token as a data arrival. -/
theorem high_admission (n : ops.count q = ok count) (unordered : b.order = none)
    (a : QueueAdmissionAction) (high : a = .High ∨ a = .Trim) :
    let port : pfc.egress.PortState C := { sets := none, link, busy }
    let wake := link.isSome && busy.isNone && !pending
    let accepted : pfc.egress.Admission :=
      { choice := some a, kept := true, mark := false
        token := if wake then some e.payload else none
        update := (none, none) }
    scalar.queue.arrive lanes ctrl ops e slot pkt flow none pol cap seed b port pending drops q place
      (some a) = ok (.Ok accepted, b, pending || wake, drops, q) := by
  rcases high with rfl | rfl <;>
    simp only [scalar.queue.arrive, n, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
      pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      ite_false, pfc.threshold.arrive, uncurry,
      scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, unordered, core.option.Option.is_none, pfc.order.open, ite_true] <;>
    cases link <;> cases busy <;> cases pending <;> simp [← unordered]

/-- A full high FIFO can refuse a control or a header independently of
the data policy. No data bytes or service opportunity change on this path. -/
theorem high_refusal (n : ops.count q = ok count) :
    let port : pfc.egress.PortState C := { sets := none, link, busy }
    scalar.queue.arrive lanes ctrl ops e slot pkt flow none pol cap seed b port pending drops q place
      (some .Drop) =
        match U64.checked_add drops 1#u64 with
        | some total => ok (.Ok ⟨some .Drop, false, false, none, (none, none)⟩, b, pending, total, q)
        | none => ok (.Err (.CounterOverflow e.target), b, pending, drops, q) := by
  cases h : U64.checked_add drops 1#u64 <;>
    simp only [scalar.queue.arrive, n, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
      pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      ite_false, pfc.threshold.arrive, uncurry,
      scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, lift, core.option.Option.ok_or, h,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

end QueueRole
