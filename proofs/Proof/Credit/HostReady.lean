import Proof.Credit.Start
import Proof.Queue.Service

/-! Host ready with a credited egress. A host queue is FIFO. The head is
the only candidate, so a shortage leaves the queue and the grant alone. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec
open QueueRole (Pops)

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {values : Q → List PayloadId}
  {ctrl : pfc.reception.Controllers C}
  {read : core.ops.function.Fn P PayloadId (core.result.Result PacketDescriptor ExecutionError)}
  {flows : core.ops.function.Fn F FlowId (core.result.Result FlowDescriptor ExecutionError)}

/-- The return arrival and the ready event read the same head decision. -/
theorem credit_head_refines (q : Q) (c : CreditEgressState) (packets : P)
    (head : ops.head q = ok (values q).head?) (hq : 0 < c.unit_bytes.val) (id : PayloadId)
    (w : PacketDescriptor) (first : (values q).head? = some id)
    (get : read.call packets id = ok (.Ok w)) :
    ∃ n, pfc.host.credit_head ops read q c packets =
        ok (.Ok (if w.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val
          then some (id, n) else none)) ∧ n.val = cost c.unit_bytes.val w.size_bytes.val := by
  obtain ⟨n, units, value⟩ := egress_units c w.size_bytes hq
  have le := cost_le hq w.size_bytes.val c.available_credits.val
  rw [← value] at le
  refine ⟨n, ?_, value⟩
  simp only [pfc.host.credit_head, head, first, bind_ok, get, units,
    core.result.Result.Insts.CoreOpsTry.branch, core.bool.Bool.then_some, ge_iff_le,
    UScalar.le_equiv]
  by_cases h : n.val ≤ c.available_credits.val
  · simp [h, le.mp h]
  · simp [h, mt le.mpr h]

theorem credit_head_empty (q : Q) (c : CreditEgressState) (packets : P)
    (head : ops.head q = ok (values q).head?) (empty : (values q).head? = none) :
    pfc.host.credit_head ops read q c packets = ok (.Ok none) := by
  simp [pfc.host.credit_head, head, empty]

/-- The credited branch of `pfc.host.ready` is `Port.start` with the
head as the winner. Only a grant pops the queue and debits its units. -/
theorem credit_ready_refines (q : Q) (pops : Pops ops values q)
    (head : ops.head q = ok (values q).head?) (sets : Array C 8#usize)
    (c : CreditEgressState) (hq : 0 < c.unit_bytes.val)
    (node : NodeId) (link : LinkId) (pending : Bool) (packets : P) (image : F)
    (id : PayloadId) (w : PacketDescriptor) (first : (values q).head? = some id)
    (get : read.call packets id = ok (.Ok w)) :
    let s := (port (values q) none pending (some c) ()).start (some (0, w.size_bytes.val, ()))
    ∃ q' c', pfc.host.ready ops ctrl read flows node link q none pending (some (sets, some c))
        packets image =
      ok (if w.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val then
          (.Ok (some (link, id)), q', some id, false, some (sets, some c'))
        else (.Ok none, q, none, false, some (sets, some c))) ∧
      grant c' = grant c ∧
      s = some (if w.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val then
          port (values q') (some id) false (some c') ()
        else port (values q) none false (some c) ()) := by
  obtain ⟨q', pop, rest⟩ := pops
  obtain ⟨n, decision, value⟩ := credit_head_refines q c packets head hq id w first get
  have le := cost_le hq w.size_bytes.val c.available_credits.val
  have atHead : (values q)[0]? = some id := by
    rw [List.head?_eq_getElem?] at first; exact first
  by_cases fits : w.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val
  · have enough : n.val ≤ c.available_credits.val := by rw [value, le]; exact fits
    obtain ⟨left, sub, val⟩ := minus enough
    refine ⟨q', { c with available_credits := left }, ?_, rfl, ?_⟩
    · simp [pfc.host.ready, core.option.Option.is_some, decision, fits,
        core.result.Result.Insts.CoreOpsTry.branch, lift, sub, core.option.Option.ok_or, pop, first]
    · simp only [Port.start, port, Option.map_none, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, List.getElem?_map, atHead, Option.map_some, charge, balance, fits,
        Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Port.mk.injEq, true_and,
        and_true]
      refine ⟨?_, ?_⟩
      · simp only [List.eraseIdx_zero, rest]; cases values q <;> rfl
      · simp [val, value]
  · refine ⟨q, c, ?_, rfl, ?_⟩
    · simp [pfc.host.ready, core.option.Option.is_some, decision, fits,
        core.result.Result.Insts.CoreOpsTry.branch]
    · simp [Port.start, port, List.getElem?_map, atHead, charge, balance, fits]

/-- A busy host spends the token on an error and keeps its credit. -/
theorem credit_ready_busy (q : Q) (sets : Array C 8#usize) (c : CreditEgressState)
    (node : NodeId) (link : LinkId) (current : PayloadId) (pending : Bool) (packets : P) (image : F) :
    pfc.host.ready ops ctrl read flows node link q (some current) pending (some (sets, some c))
        packets image =
      ok (.Err (.HostAlreadyTransmitting node), q, some current, false, some (sets, some c)) := by
  simp [pfc.host.ready, core.option.Option.is_some]

theorem credit_ready_empty (q : Q) (head : ops.head q = ok (values q).head?)
    (empty : (values q).head? = none) (sets : Array C 8#usize) (c : CreditEgressState)
    (node : NodeId) (link : LinkId) (pending : Bool) (packets : P) (image : F) :
    pfc.host.ready ops ctrl read flows node link q none pending (some (sets, some c))
        packets image = ok (.Ok none, q, none, false, some (sets, some c)) := by
  simp [pfc.host.ready, core.option.Option.is_some, credit_head_empty q c packets head empty,
    core.result.Result.Insts.CoreOpsTry.branch]

end CreditProof
