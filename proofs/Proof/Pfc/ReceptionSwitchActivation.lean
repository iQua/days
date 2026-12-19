import Proof.Pfc.ReceptionSwitchStore

/-! The PAUSE branch builds a class order from the physical, possibly
wrapped, payload ring. A repeated PAUSE does not rebuild its index. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open LeanGuard.Days.Semantics

variable {T S K : Type} {ops : pfc.reception.SwitchStore T S K} {view : T → Bank S K}
  {slot : Usize} {flows : FlowId → Option FlowDescriptor} {contents : K → List U64}
  {t : T} {e : Egress S K} {xs : List Waiting}

/-- The startup entry point also accepts a queue without PFC. -/
theorem ensure_inactive (lib : SwitchOps ops view slot flows contents)
    (owner : (view t).owner = some e) (inactive : e.port.sets = none) :
    pfc.reception.ensure ops t slot 0#usize = ok (.Ok 0#usize, t) := by
  simp only [pfc.reception.ensure, lib.read _ _ owner, inactive, lib.order _ _ owner,
    bind_ok, pfc.order.needed, core.option.Option.is_some, uncurry, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]

/-- Stored index status, all eight lanes and accounting for a rebuild. -/
structure Activated (contents : K → List U64) (e : Egress S K) (xs : List Waiting)
    (keys : Option (PfcClassOrder K)) (reads : Usize) : Prop where
  present : keys.isSome = (e.keys.isSome || e.port.fifo)
  table : Indexed contents keys xs e.port.cursor
  retained : e.keys.isSome → keys = e.keys
  fresh : e.keys = none → ∀ o ∈ keys, o.next_seq.val = xs.length
  probes : reads.val = if e.keys.isSome || !e.port.fifo then 0 else xs.length

/-- In either the restore caller or reception, the queue-read, map
operation, classifier and key-ring construction all run in the extracted
entry point. -/
theorem ensure_refines (lib : SwitchOps ops view slot flows contents)
    (owner : (view t).owner = some e) (active : e.port.sets.isSome)
    (queue : Residents flows (view t).packets e.port.payloads xs)
    (old : Indexed contents e.keys xs e.port.cursor) :
    ∃ reads out keys, pfc.reception.ensure ops t slot 0#usize = ok (.Ok reads, out) ∧
      view out = { view t with owner := some { e with keys := keys } } ∧
      Activated contents e xs keys reads := by
  have rows := queue.rows lib
  obtain ⟨empty, alloc, initial⟩ := lib.empty t
  obtain ⟨need, call, updated, build⟩ := Switch.Storage.activation lib.rings rows
    queue.deque e.port.cursor empty initial e.port.fifo e.keys.isSome
  have needed : need = (e.port.fifo && !e.keys.isSome) := by
    cases fifo : e.port.fifo <;> cases present : e.keys.isSome <;>
      simp [pfc.order.needed, fifo, present] at call ⊢ <;> exact call
  simp only [pfc.reception.ensure, lib.read _ _ owner, lib.order _ _ owner,
    core.option.Option.is_some, active, call, bind_ok]
  cases h : need with
  | false =>
    refine ⟨0#usize, t, e.keys, rfl, ?_, ?_, old, fun _ => rfl, ?_, ?_⟩
    · simp [← owner]
    · rw [h] at updated
      simpa using updated
    · intro absent o mem
      simp [absent] at mem
    · rw [h] at needed
      cases fifo : e.port.fifo <;> cases present : e.keys.isSome <;>
        simp [fifo, present] at needed ⊢
  | true =>
    obtain ⟨o, es, run, table, same, count⟩ := build h
    have yes := h.symm.trans needed
    have ⟨fifo, absent⟩ := Bool.and_eq_true _ _ |>.mp yes.symm
    have missing : e.keys = none := by simpa using absent
    have len : e.port.payloads.1.len.val + e.port.payloads.2.len.val = xs.length := by
      simpa only [Slice.len_val, Slice.length, List.length_append] using rows.length
    obtain ⟨n, add, eq⟩ := Protocols.success
      (Usize.add_spec (x := e.port.payloads.1.len) (y := e.port.payloads.2.len) (len ▸ rows.fits))
    obtain ⟨out, install, stored⟩ := lib.install t e o owner
    refine ⟨n, out, some o, ?_, stored, by simp [fifo], ?_, by simp [missing], ?_, ?_⟩
    · change pfc.order.PfcClassOrder.build ops.orderLaneInst
        (pfc.reception.ensure.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
          ops) empty e.port.payloads.1 e.port.payloads.2 t = ok (.Ok o) at run
      simp only [uncurry, ↓reduceIte, alloc, run, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, add, install]
    · intro other present
      cases present
      exact ⟨es, table, same⟩
    · intro _ other present
      cases present
      exact count
    · simpa [missing, fifo] using eq.trans len

end PfcControl.Reception
