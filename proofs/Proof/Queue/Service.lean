import Proof.Queue.Arrival

/-! Head service at an unmonitored egress and the AQM observation. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueSpec QueueProof EcnProof

variable {Q T : Type} {ops : pfc.host.Queue Q} {values : Q → List PayloadId}

/-- `VecDeque::pop_front` through the port's queue trait. -/
def Pops (ops : pfc.host.Queue Q) (values : Q → List PayloadId) (q : Q) : Prop :=
  ∃ q', ops.pop q = ok ((values q).head?, q') ∧ values q' = (values q).tail

abbrev Check (T : Type) := core.ops.function.FnOnce T PayloadId (core.result.Result Unit ExecutionError)

/-- Head service in order: remove the head, let the discipline check it,
commit it to service, then debit its bytes. An empty queue is an error,
and so is a debit below zero. -/
def Served (node : NodeId) (ids : List PayloadId) (busy : Option PayloadId) (bytes size : U64)
    (answer : core.result.Result Unit ExecutionError)
    (result : core.result.Result PayloadId ExecutionError × Option PayloadId × U64) : Prop :=
  match ids.head? with
  | none => result = (.Err (.InvalidSchedulerState node), busy, bytes)
  | some id =>
    match answer with
    | .Err err => result = (.Err err, busy, bytes)
    | .Ok () =>
      if size.val ≤ bytes.val then
        ∃ left : U64, left.val = bytes.val - size.val ∧ result = (.Ok id, some id, left)
      else result = (.Err (.CounterOverflow node), some id, bytes)

theorem head_refines {work : Check T} {ctx : T} (q : Q) (pops : Pops ops values q)
    (node : NodeId) (busy : Option PayloadId) (bytes size : U64)
    (answer : core.result.Result Unit ExecutionError)
    (check : ∀ id, (values q).head? = some id → work.call_once ctx id = ok answer) :
    ∃ out busy' bytes' q', queue.head ops work node q busy bytes size ctx =
        ok (out, q', busy', bytes') ∧ values q' = (values q).tail ∧
      Served node (values q) busy bytes size answer (out, busy', bytes') := by
  obtain ⟨q', pop, rest⟩ := pops
  cases hh : (values q).head? with
  | none =>
    refine ⟨.Err (.InvalidSchedulerState node), busy, bytes, q', ?_, rest, by simp [Served, hh]⟩
    simp [queue.head, pop, hh, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | some id =>
    have run := check id hh
    cases answer with
    | Err err =>
      refine ⟨.Err err, busy, bytes, q', ?_, rest, by simp [Served, hh]⟩
      simp [queue.head, pop, hh, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, run,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok u =>
      cases u
      have sub := U64.checked_sub_bv_spec bytes size
      cases hs : U64.checked_sub bytes size with
      | none =>
        rw [hs] at sub
        refine ⟨.Err (.CounterOverflow node), some id, bytes, q', ?_, rest, ?_⟩
        · simp [queue.head, pop, hh, bind_ok, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch, run, lift, hs,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
        · have below : ¬ size.val ≤ bytes.val := by simp only [] at sub; omega
          simp only [Served, hh, below, ite_false]
      | some left =>
        rw [hs] at sub
        obtain ⟨le, lv, _⟩ := sub
        refine ⟨.Ok id, some id, left, q', ?_, rest, ?_⟩
        · simp [queue.head, pop, hh, bind_ok, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch, run, lift, hs]
        · simp only [Served, hh, le, ite_true]
          exact ⟨left, lv, rfl⟩

/-- Head service is the specification's selection when every waiter is
eligible: the first waiter enters service and leaves the waiting list. -/
theorem head_is_first (xs : List QueueSpec.Packet) :
    QueueSpec.first (fun _ => true) xs = xs.head?.map fun x => (0, x) := by
  cases xs <;> rfl

def traceAction : QueueSpec.Action → AqmTransitionAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

/-- The AQM row is the specification's observation of a ramp decision:
the waiting bytes before, the size and the CE bit before and after. -/
theorem aqm_record_spec (e : Event) (slot bytes : U64) (pkt : PacketDescriptor)
    (p : model.EcnRampPolicy) (a : QueueSpec.Action) :
    ∃ r, queue.aqm_record e slot bytes pkt p (answer a) = ok r ∧
      r.key = e.key ∧ r.node = e.target ∧ r.queue_id = slot ∧ r.payload = e.payload ∧
      r.policy = p ∧ r.action = traceAction a ∧
      aqmRow (.ramp (ramp (cfg p))) bytes.val (packetOf pkt) a =
        some ⟨r.queued_bytes_before.val, r.packet_size_bytes.val, r.ecn_before, r.ecn_after, a⟩ := by
  cases a <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QueueRole
