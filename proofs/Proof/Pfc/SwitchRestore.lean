import Proof.Pfc.SwitchQueue
import Proof.Pfc.ReceptionSwitch

/-! Initialize the total across both slices and the lazy FIFO entry.
A queue with no entry must either use a different discipline or have
all eight classes open. This is preserved even by repeated RESUMEs. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole PortQueue
open LeanGuard.Days.Semantics

structure Active (fifo present : Bool) (m : Pfc.PauseMask) : Prop where
  indexed_fifo : present → fifo
  lazy_ok : fifo → present = false → ∀ i, i < 8 → Pfc.eligible m i

variable {T C K : Type} {read : core.ops.function.Fn T PayloadId (Option U64)}
  {ctx : T} {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {m : Pfc.PauseMask} {xs : Packets} {hop : Hop} {left right : Slice PayloadId}

private def Rebuilt (node : NodeId) (bytes : Nat) (build : Bool)
    (run : Result (core.result.Result (U64 × Bool) ExecutionError)) : Prop :=
  if bytes ≤ maxWord then ∃ n, run = ok (.Ok (n, build)) ∧ n.val = bytes
  else run = ok (.Err (.CounterOverflow node))

private theorem restore_from (node : NodeId) (build : Bool)
    (order : left.val ++ right.val = xs.map (fun v => v.2.id))
    (fits : xs.length ≤ Usize.max)
    (sizes : ∀ v ∈ xs, read.call ctx v.2.id = ok (some v.2.size_bytes))
    (i : Usize) (bound : i.val ≤ xs.length) (total : U64) :
    Rebuilt node (total.val + depth ((xs.drop i.val).map (traffic hop))) build
      (pfc.order.restore_loop read node left right ctx build total i) := by
  rw [pfc.order.restore_loop.eq_def]
  have len : left.len.val + right.len.val = xs.length := by
    simpa [Slice.len_val, Slice.length] using congrArg List.length order
  obtain ⟨n, sum, count⟩ :=
    Protocols.success (Usize.add_spec (x := left.len) (y := right.len) (len ▸ fits))
  rw [len] at count
  simp only [sum, bind_ok, UScalar.lt_equiv, count]
  split
  case isFalse =>
    have stop : i.val = xs.length := by omega
    have okSize : total.val ≤ maxWord := U64.le_max _
    simp only [stop, List.drop_length, List.map_nil, depth, List.sum_nil, Nat.add_zero,
      Rebuilt, okSize, ↓reduceIte]
    exact ⟨total, rfl, rfl⟩
  case isTrue =>
    rename_i hi
    have get := at_refines PayloadId.Insts.CoreMarkerCopy left right i (by simp [order, hi])
    simp only [order, List.getElem_map] at get
    have lookup := sizes _ (List.getElem_mem hi)
    have splitBytes : depth ((xs.drop i.val).map (traffic hop)) =
        xs[i.val].2.size_bytes.val + depth ((xs.drop (i.val + 1)).map (traffic hop)) := by
      rw [List.drop_eq_getElem_cons hi, List.map_cons, depth, List.map_cons, List.sum_cons]
      rfl
    simp only [get, lookup, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      lift, splitBytes]
    have add := U64.checked_add_bv_spec total xs[i.val].2.size_bytes
    cases step : U64.checked_add total xs[i.val].2.size_bytes with
    | none =>
      rw [step, U64.max_eq] at add
      have full : maxWord < total.val + xs[i.val].2.size_bytes.val := add
      rw [Rebuilt, ite_eq_right (by omega)]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | some subtotal =>
      rw [step] at add
      obtain ⟨j, inc, advance⟩ :=
        Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at advance
      simp only [bind_ok, inc, ← Nat.add_assoc, ← add.2.1, ← advance]
      exact restore_from node build order fits sizes j (by omega) subtotal
termination_by xs.length - i.val
decreasing_by omega

/-- Every successful restoration of an activated PFC port starts with
the physical total and the exact condition for installing the index.
The overflow verdict does not need a sum-in-range assumption. -/
theorem restore_refines (counts : Reception.Counts ctrl sets m)
    (node : NodeId) (fifo : Bool) (hop : Hop)
    (order : left.val ++ right.val = xs.map (fun v => v.2.id))
    (fits : xs.length ≤ Usize.max)
    (sizes : ∀ v ∈ xs, read.call ctx v.2.id = ok (some v.2.size_bytes)) :
    let run := pfc.order.restore ctrl read node fifo (some sets) (left, right) ctx
    let bytes := depth (xs.map (traffic hop))
    if bytes ≤ maxWord then ∃ n build, run = ok (.Ok (n, build)) ∧
      n.val = bytes ∧ Active fifo build m ∧
      (build = true ↔ fifo ∧ ∃ i, i < 8 ∧ ¬Pfc.eligible m i)
    else run = ok (.Err (.CounterOverflow node)) := by
  obtain ⟨paused, test, clear⟩ := any_paused_refines counts
  have call := restore_from (hop := hop) node (fifo && paused) order fits sizes 0#usize
    (by simp) 0#u64
  have flag : (if fifo then pfc.order.any_paused ctrl sets else ok false) =
      ok (fifo && paused) := by cases fifo <;> simp [test]
  simp only [pfc.order.restore, flag, bind_ok]
  simp only [show (0#u64).val = 0 from rfl, show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add, Rebuilt] at call
  split at call
  · rename_i small
    obtain ⟨bytes, run, total⟩ := call
    rw [ite_eq_left small]
    refine ⟨_, _, run, total, ?_, ?_⟩
    · exact ⟨fun h => (Bool.and_eq_true_iff.mp h).1, fun yes no => clear.mp (by simpa [yes] using no)⟩
    · have blocked : paused = true ↔ ∃ i, i < 8 ∧ ¬Pfc.eligible m i := by
        rw [← Bool.not_eq_false, clear]
        simp
      rw [Bool.and_eq_true, blocked]
  · rename_i full
    rwa [ite_eq_right full]

theorem Active.receive {fifo old : Bool} (h : Active fifo old m) (f : Frame) :
    Active fifo (Reception.indexed f fifo old) (f.maskAfter m) := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with present | build
    · exact h.indexed_fifo present
    · exact (Bool.and_eq_true_iff.mp build).1
  · intro yes no i small
    obtain ⟨absent, resume⟩ : old = false ∧ f.header.pause = false := by
      simpa [Reception.indexed, yes] using no
    have openClass := h.lazy_ok yes absent i small
    have empty : m.getD i [] = [] := by simpa [Pfc.eligible] using openClass
    by_cases hit : f.header.priority = i
    · simp [Pfc.eligible, Frame.maskAfter, resume, Pfc.applyControl, hit, empty]
    simp [Pfc.eligible, Frame.maskAfter, resume, Pfc.applyControl, Std.HashMap.getD_insert, hit,
      empty]

/-- The map returned by reception is immediately usable by the next
physical queue operation. No assumption about previously unpaused
FIFOs is needed. -/
theorem Active.received {egress : Reception.Egress C K} {contents : K → List U64}
    {f : Frame} {actual : pfc.Step} {keys : Option (pfc.order.PfcClassOrder K)}
    {reads : Usize} {q : List Traffic} {p : Port}
    (prior : Active egress.port.fifo egress.keys.isSome p.mask)
    (waiters : p.waiting = q.map Traffic.waiter)
    (applied : Reception.OrderResult contents egress p f actual keys reads) :
    Active egress.port.fifo keys.isSome (f.maskAfter p.mask) ∧
      IndexAt contents keys q actual.cursor := by
  exact ⟨by rw [applied.present]; exact prior.receive f, by rw [IndexAt, ← waiters]; exact applied.table⟩

end PfcControl.Switch
