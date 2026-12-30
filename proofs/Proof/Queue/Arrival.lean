import Proof.Departure.Step
-- Downstream of the M10 admission proofs, so an M10 mutant of the shared
-- egress step fails a single target.
import Proof.Pfc.SwitchCharge

/-! One arrival at a switch egress without a PFC monitor, and head service.

`scalar::queue::arrive` reads the waiting count and the counter the buffer
charges, calls the M10 egress step with a decision-only closure, and places
an admitted packet. The closure's body is the extracted `decide`, so the
decision is bound to the very count, bytes, event and queue slot the step
uses. The waiting queue is reached only through the `Waiting` trait. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueSpec QueueProof EcnProof

/-- The queue's policy in the specification. -/
def policyOf : model.DropMarkPolicy → U64 → QueueSpec.Policy
  | .TailDrop, cap => .tailDrop cap.val
  | .EcnRamp p, _ | .EcnRampAtDeparture p, _ => .ramp (ramp (cfg p))

/-- Validation accepts every ECN policy before the run. -/
def Admitted : model.DropMarkPolicy → Prop
  | .TailDrop => True
  | .EcnRamp p | .EcnRampAtDeparture p => ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ())

def packetOf (pkt : PacketDescriptor) : QueueSpec.Packet :=
  ⟨pkt.id.val, pkt.size_bytes.val, data pkt.kind, pkt.ecn_marked⟩

def markPoint : model.DropMarkPolicy → QueueSpec.MarkPoint
  | .EcnRampAtDeparture _ => .departure
  | _ => .arrival

def onEntry (pol : model.DropMarkPolicy) (pkt : PacketDescriptor) : QueueSpec.Packet :=
  match markPoint pol with
  | .arrival => packetOf pkt
  | .departure => { packetOf pkt with capable := false }

def isMark : QueueAdmissionAction → Bool
  | .Mark => true
  | _ => false

def verdict (node : NodeId) :
    Option QueueSpec.Action → core.result.Result QueueAdmissionAction ExecutionError
  | none => .Err (.CounterOverflow node)
  | some a => .Ok (answer a)

/-- The arrival's decision: the specification's policy on the waiting
count and bytes, with the variate of the event's switch and payload. -/
def decision (pol : model.DropMarkPolicy) (cap waiting bytes : U64) (pkt : PacketDescriptor)
    (seed : U64) (e : Event) (slot : U64) : Option QueueSpec.Action :=
  (policyOf pol cap).decide waiting.val bytes.val (onEntry pol pkt)
    (variate seed.val e.target.val slot.val e.payload.val)

theorem decide_spec (pol : model.DropMarkPolicy) (adm : Admitted pol)
    (cap waiting bytes : U64) (pkt : PacketDescriptor) (seed : U64) (e : Event) (slot : U64) :
    scalar.queue.decide pol cap waiting bytes pkt seed e slot =
      ok (verdict e.target (decision pol cap waiting bytes pkt seed e slot)) := by
  cases pol with
  | TailDrop =>
    rw [scalar.queue.decide, taildrop_spec]
    simp only [decision, policyOf, QueueSpec.Policy.decide, onEntry, markPoint, packetOf]
    cases QueueSpec.tailDrop cap.val waiting.val bytes.val pkt.size_bytes.val <;> rfl
  | EcnRamp p =>
    rw [scalar.queue.decide, ecn_action_spec p adm]
    simp only [bind_ok]
    rfl

  | EcnRampAtDeparture p =>
    let u := variate seed.val e.target.val slot.val e.payload.val
    have nomark := arrival_unmarked (ramp (cfg p)) bytes.val pkt.size_bytes.val u
    rw [scalar.queue.decide, DepartureProof.arriving_decision p ((policy_spec p).mp adm) _ _ u]
    change (do
      let a ← ok (action (toAqm ((ramp (cfg p)).decide false bytes.val pkt.size_bytes.val u)))
      match a with
      | .Enqueue => ok (.Ok .Enqueue)
      | .Mark => ok (.Ok .Enqueue)
      | .Drop => ok (.Ok .Drop)) =
        ok (verdict e.target (some ((ramp (cfg p)).decide false bytes.val pkt.size_bytes.val u)))
    cases h : (ramp (cfg p)).decide false bytes.val pkt.size_bytes.val u
    · rw [bind_ok]; rfl
    · exact (nomark h).elim
    · rw [bind_ok]; rfl

/-- Every admitted arrival fits the byte counter: both policies drop an
arrival whose total would exceed a word. -/
theorem kept_fits {pol : model.DropMarkPolicy} {cap waiting bytes : U64} {pkt : PacketDescriptor}
    {seed : U64} {e : Event} {slot : U64} {a : QueueSpec.Action}
    (h : decision pol cap waiting bytes pkt seed e slot = some a) (k : kept a = true) :
    bytes.val + pkt.size_bytes.val ≤ maxWord := by
  by_contra fit
  have over : maxWord < bytes.val + pkt.size_bytes.val := by omega
  cases pol with
  | TailDrop =>
    simp only [decision, policyOf, QueueSpec.Policy.decide, QueueSpec.tailDrop, onEntry, markPoint, packetOf, over,
      ite_true] at h
    split at h
    · cases h
    · cases h
      simp [kept] at k
  | EcnRamp p | EcnRampAtDeparture p =>
    simp only [decision, policyOf, QueueSpec.Policy.decide, Ramp.decide, onEntry, markPoint, packetOf, over,
      true_or, ite_true, Option.some.injEq] at h
    subst h
    simp [kept] at k

/-- The trait's contract, met by `VecDeque<PayloadId>`: the count is the
length, which is below `isize::MAX`, and both writes edit the sequence in
place. -/
structure Line {Q : Type} (ops : scalar.queue.Waiting Q) (values : Q → List PayloadId) : Prop where
  count : ∀ q, (values q).length ≤ U64.max → ∃ n : U64, ops.count q = ok n ∧ n.val = (values q).length
  append : ∀ q id, ∃ q', ops.append q id = ok q' ∧ values q' = values q ++ [id]
  put : ∀ q (i : Usize) id, i.val ≤ (values q).length →
    ∃ q', ops.put q i id = ok q' ∧ values q' = (values q).insertIdx i.val id

/-- Where the discipline puts an admitted payload. WFQ inserts it itself. -/
def placed (place : scalar.queue.Place) (ids : List PayloadId) (id : PayloadId) : List PayloadId :=
  match place with
  | .Tail => ids ++ [id]
  | .At i => ids.insertIdx i.val id
  | .Ranked => ids

def Place.fits (place : scalar.queue.Place) (n : Nat) : Prop :=
  match place with
  | .At i => i.val ≤ n
  | _ => True

/-- One unmonitored arrival. `decision` is the policy's answer; the
ready request, the byte charge, the drop count and the placement follow
the specification, and every failure leaves the queue unchanged. -/
def Arrived (e : Event) (pending : Bool) (drops : U64) (bytes : U64) (size : Nat)
    (attached : Bool) (busy : Option PayloadId) (ids : List PayloadId) (place : scalar.queue.Place)
    (d : Option QueueSpec.Action)
    (result : core.result.Result pfc.egress.Admission ExecutionError × U64 × Bool × U64 ×
      List PayloadId) : Prop :=
  match d with
  | none => result = (.Err (.CounterOverflow e.target), bytes, pending, drops, ids)
  | some a =>
    if kept a then
      let wake := attached && busy.isNone && !pending
      ∃ charged : U64, charged.val = bytes.val + size ∧
        result = (.Ok ⟨some (answer a), true, decide (a = .mark),
          if wake then some e.payload else none, (none, none)⟩, charged, pending || wake, drops,
          placed place ids e.payload)
    else if drops.val + 1 ≤ maxWord then
      ∃ counted : U64, counted.val = drops.val + 1 ∧
        result = (.Ok ⟨some (answer a), false, false, none, (none, none)⟩, bytes, pending,
          counted, ids)
    else result = (.Err (.CounterOverflow e.target), bytes, pending, drops, ids)

variable {K C Q : Type} {lanes : pfc.order.Lane K} {ctrl : pfc.reception.Controllers C}
  {ops : scalar.queue.Waiting Q} {values : Q → List PayloadId}

/-- The unmonitored arrival step on every input, given the trait's
contract and an admitted policy. -/
theorem arrive_plain (line : Line ops values) (q : Q) (e : Event) (queue_id : U64)
    (pkt : PacketDescriptor) (flow : FlowDescriptor) (pol : model.DropMarkPolicy)
    (adm : Admitted pol) (cap seed : U64) (b : pfc.egress.Buffer K) (unordered : b.order = none)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (place : scalar.queue.Place) (fits : Place.fits place (values q).length)
    (short : (values q).length ≤ U64.max) :
    ∃ count : U64, count.val = (values q).length ∧
    ∃ out b' pending' drops' q', scalar.queue.arrive lanes ctrl ops e queue_id pkt flow none pol cap seed
        b ⟨none, link, busy⟩ pending drops q place none = ok (out, b', pending', drops', q') ∧
      b'.order = none ∧
      Arrived e pending drops b.bytes pkt.size_bytes.val link.isSome busy (values q) place
        (decision pol cap count b.bytes pkt seed e queue_id)
        (out, b'.bytes, pending', drops', values q') := by
  obtain ⟨count, hcount, hlen⟩ := line.count q short
  refine ⟨count, hlen, ?_⟩
  have run := decide_spec pol adm cap count b.bytes pkt seed e queue_id
  cases hd : decision pol cap count b.bytes pkt seed e queue_id with
  | none =>
    rw [hd] at run
    refine ⟨_, _, _, _, _, ?_, ?_, rfl⟩
    · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
        pfc.egress.trigger,
        core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
        pfc.threshold.arrive, uncurry,
        scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
        run, verdict, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    · exact unordered
  | some a =>
    rw [hd] at run
    cases hk : kept a with
    | true =>
      have room := kept_fits hd hk
      have add := U64.checked_add_bv_spec b.bytes pkt.size_bytes
      cases hadd : U64.checked_add b.bytes pkt.size_bytes with
      | none =>
        rw [hadd, U64.max_eq] at add
        exact absurd room (by simp only [maxWord, word]; omega)
      | some charged =>
        rw [hadd] at add
        obtain ⟨_, hv, _⟩ := add
        let wake := link.isSome && busy.isNone && !pending
        have hmark : decide (a = .mark) = isMark (answer a) := by cases a <;> rfl
        cases hans : answer a with
        | Drop | High | Trim => exfalso; cases a <;> simp_all [answer, kept]
        | Enqueue | Mark =>
          cases place with
          | Tail =>
            obtain ⟨q', happ, hq'⟩ := line.append q e.payload
            refine ⟨(.Ok ⟨some (answer a), true, decide (a = .mark), if wake then some e.payload else none, (none, none)⟩), ⟨b.ingresses, none, charged⟩, pending || wake, drops, q', ?_,
              rfl, ?_⟩
            · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
              pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none,
              Bool.false_eq_true, ite_false, pfc.threshold.arrive, uncurry,
              scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
              run, verdict, core.result.Result.Insts.CoreOpsTry.branch, hans, hmark, isMark, lift,
              core.option.Option.ok_or, unordered, core.option.Option.is_none, pfc.order.open, hadd, happ]
              cases link <;> cases busy <;> cases pending <;> simp [wake]
            · simp only [Arrived, hk, ite_true]
              exact ⟨charged, hv, by rw [hq']; rfl⟩
          | At i =>
            obtain ⟨q', hput, hq'⟩ := line.put q i e.payload fits
            refine ⟨(.Ok ⟨some (answer a), true, decide (a = .mark), if wake then some e.payload else none, (none, none)⟩), ⟨b.ingresses, none, charged⟩, pending || wake, drops, q', ?_,
              rfl, ?_⟩
            · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
              pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none,
              Bool.false_eq_true, ite_false, pfc.threshold.arrive, uncurry,
              scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
              run, verdict, core.result.Result.Insts.CoreOpsTry.branch, hans, hmark, isMark, lift,
              core.option.Option.ok_or, unordered, core.option.Option.is_none, pfc.order.open, hadd, hput]
              cases link <;> cases busy <;> cases pending <;> simp [wake]
            · simp only [Arrived, hk, ite_true]
              exact ⟨charged, hv, by rw [hq']; rfl⟩
          | Ranked =>
            refine ⟨(.Ok ⟨some (answer a), true, decide (a = .mark), if wake then some e.payload else none, (none, none)⟩), ⟨b.ingresses, none, charged⟩, pending || wake, drops, q, ?_,
              rfl, ?_⟩
            · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
              pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none,
              Bool.false_eq_true, ite_false, pfc.threshold.arrive, uncurry,
              scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
              run, verdict, core.result.Result.Insts.CoreOpsTry.branch, hans, hmark, isMark, lift,
              core.option.Option.ok_or, unordered, core.option.Option.is_none, pfc.order.open, hadd]
              cases link <;> cases busy <;> cases pending <;> simp [wake]
            · simp only [Arrived, hk, ite_true]
              exact ⟨charged, hv, rfl⟩
    | false =>
      have hans : answer a = .Drop := by cases a <;> simp_all [kept, answer]
      have add := U64.checked_add_bv_spec drops 1#u64
      rw [show (1#u64).val = 1 from rfl] at add
      cases hadd : U64.checked_add drops 1#u64 with
      | none =>
        rw [hadd, U64.max_eq] at add
        refine ⟨.Err (.CounterOverflow e.target), b, pending, drops, q, ?_, unordered, ?_⟩
        · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
            pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none,
            Bool.false_eq_true, ite_false, pfc.threshold.arrive, uncurry,
            scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
            run, verdict, core.result.Result.Insts.CoreOpsTry.branch, hans, lift,
            core.option.Option.ok_or, hadd,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        · have full : ¬ drops.val + 1 ≤ maxWord := by simp only [maxWord, word]; omega
          simp only [Arrived, hk, Bool.false_eq_true, ite_false, full]
      | some counted =>
        rw [hadd] at add
        obtain ⟨fit, hv, _⟩ := add
        refine ⟨.Ok ⟨some (answer a), false, false, none, (none, none)⟩, b, pending, counted, q,
          ?_, unordered, ?_⟩
        · simp only [scalar.queue.arrive, hcount, bind_ok, pfc.egress.arrive, pfc.egress.monitor,
            pfc.egress.trigger, core.option.Option.is_some, Option.isSome_none,
            Bool.false_eq_true, ite_false, pfc.threshold.arrive, uncurry,
            scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError.call_once,
            run, verdict, core.result.Result.Insts.CoreOpsTry.branch, hans, lift,
            core.option.Option.ok_or, hadd]
        · have room : drops.val + 1 ≤ maxWord := by
            rw [U64.max_eq] at fit; simp only [maxWord, word]; omega
          simp only [Arrived, hk, Bool.false_eq_true, ite_false, room, ite_true]
          exact ⟨counted, hv, rfl⟩

end QueueRole
