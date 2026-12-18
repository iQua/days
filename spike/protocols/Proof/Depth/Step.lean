import Proof.Depth.Funs
import Proof.DepthStore.Result

/-! The checked step of derive_switch_queue_bytes at scalar.rs:8917–8924.
    Both packet representations pass through the pinned lookup boundary
    in FunsExternal. The try_fold traversal is composed explicitly. -/

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar RustDepth.packet_store

abbrev Store := PacketStore ResidentPacket
abbrev resident := ResidentPacket.Insts.Days_executorPacket_storeResident
abbrev fetch := PacketStore.get resident
abbrev step := derive_switch_queue_bytes.closure.closure.closure.Insts.CoreOpsFunctionFnMutPairU64Shared12PayloadIdResultU64ExecutionError.call_mut
abbrev SumResult := core.result.Result U64 ExecutionError

theorem small_lookup (xs : alloc.vec.Vec ResidentPacket) (id : U64) :
    fetch (.Small xs) id = ok (xs.val.find? fun p => p.descriptor.id = id) := by
  exact DepthStoreProof.findSmall_exact ⟨resident.payload⟩ (fun p : ResidentPacket => p.descriptor.id)
    id xs.val (fun _ _ => rfl)

theorem large_lookup (s : Slab ResidentPacket) (id : U64) {answer : Option Nat}
    (shift : s.shift.val < 64)
    (path : DepthStoreProof.Probe s.buckets.val id (DepthStoreProof.home id s.shift) answer) :
    fetch (.Large s) id = DepthStoreProof.resolve s answer := by
  exact DepthStoreProof.get_refines s id shift path

/-- Includes lookup failure and divergent inputs. The closure environment
    is preserved on both ordinary and error returns. -/
theorem step_exact (store : Store) (node total id : U64) :
    step (store, node) (total, id) = (do
      let o ← fetch store id
      match o with
      | none => ok (.Err (.UnknownPacket id), (store, node))
      | some p =>
        match U64.checked_add total p.descriptor.size_bytes with
        | none => ok (.Err (.CounterOverflow node), (store, node))
        | some n => ok (.Ok n, (store, node))) := by
  simp [step,
    derive_switch_queue_bytes.closure.closure.closure.Insts.CoreOpsFunctionFnMutPairU64Shared12PayloadIdResultU64ExecutionError.call_mut,
    fetch, resident]
  congr 1
  funext o
  cases o with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | some p =>
    cases add : U64.checked_add total p.descriptor.size_bytes <;>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift, add]

/-- Thread the actual FnMut state and stop at the first error. -/
def run : List U64 → Store → U64 → U64 → Result SumResult
  | [], _, _, total => ok (.Ok total)
  | id :: ids, store, node, total => do
    let (out, (store', node')) ← step (store, node) (total, id)
    match out with
    | .Err e => ok (.Err e)
    | .Ok n => run ids store' node' n

theorem run_cons (id : U64) (ids : List U64) (store : Store) (node total : U64) :
    run (id :: ids) store node total = (do
      let o ← fetch store id
      match o with
      | none => ok (.Err (.UnknownPacket id))
      | some p =>
        match U64.checked_add total p.descriptor.size_bytes with
        | none => ok (.Err (.CounterOverflow node))
        | some n => run ids store node n) := by
  rw [run, step_exact, Aeneas.Std.bind_assoc]
  congr 1
  funext o
  cases o with
  | none => simp; rfl
  | some p =>
    cases add : U64.checked_add total p.descriptor.size_bytes <;> simp [add] <;> rfl

end DepthProof
