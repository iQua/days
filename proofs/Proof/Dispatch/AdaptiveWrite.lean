import Proof.Dispatch.AdaptivePoll
import Proof.Dispatch.Completion

/-! # What a successful comparison writes before admission -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open StoreProof (storeMap StoreInv)

variable {a : Arrival} {w : State} {i j : U32} {x y z : U64}

structure Write (a : Arrival) (w : State) (i j p : U32) (next : adaptive.AdaptiveState)
    (r r' : U32) : Prop extends Poll a i j p next where
  runtime : a.x.spray = some a.runtime
  record : a.runtime.switches.val[a.slot.val]? = some a.st
  ranks : Ranks a r
  refined : adaptive.refine a.plan.fabric a.node.state_slot a.ends.last r p = ok r'
  changed : Changed a w next r'

def Writes (a : Arrival) (w : State) : Prop := ∃ i j p next r r', Write a w i j p next r r'

private theorem ranks_of_read (has : a.x.spray = some a.runtime) (inv : StoreInv entryId a.runtime.packets)
    {r : U32} (get : a.x.spray_packet_choice a.id = ok (some r)) : Ranks a r := by
  simp only [scalar.TransitionState.spray_packet_choice, has,
    StoreProof.store_get rankInst rankCopy entryId rank_reads _ inv, bind_ok] at get
  cases lookup : storeMap entryId a.runtime.packets a.id.val with
  | none => simp [lookup, core.option.Option.map] at get
  | some row =>
    obtain ⟨id, value⟩ := row
    have named : id = a.id := by
      apply UScalar.eq_of_val_eq
      generalize a.runtime.packets = t at lookup inv
      cases t with
      | Small l => exact (StoreProof.lookup_some lookup).2
      | Large s => exact StoreProof.slabMap_key entryId inv lookup
    simp [lookup, core.option.Option.map,
      scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once,
      ] at get
    exact ⟨inv, by rw [lookup, named, get]⟩

/-- The suffix shared by the two memory branches of choose_uplink. -/
def commit (a : Arrival) (i j : U32) (x y z : U64) :
    Result (core.result.Result Unit scalar.ExecutionError × State) := do
  let chosen ← adaptive.choose a.st i j x y z
  match chosen with
  | none => ok (.Err (.CounterOverflow a.node.id), a.x)
  | some pair =>
    let (port, next) := pair
    let old ← a.x.spray_packet_choice a.id
    match old with
    | none => ok (.Err (.UnknownPacket a.id), a.x)
    | some rank =>
      let value ← adaptive.refine a.plan.fabric a.node.state_slot a.ends.last rank port
      let w ← a.x.install_spray_choice a.id value
      match w.spray with
      | none => ok (.Ok (), w)
      | some runtime =>
        let (_, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          adaptive.AdaptiveState) runtime.switches a.slot
        ok (.Ok (), { w with spray := some {runtime with switches := put next} })

theorem committed (has : a.x.spray = some a.runtime) (inv : StoreInv entryId a.runtime.packets)
    (row : a.runtime.switches.val[a.slot.val]? = some a.st)
    (shape : Shape a.plan.fabric) (valid : ∀ ports, (a.sw ports).valid (model a.plan.fabric))
    (probe : a.probe = ok (some (.Compare i j)))
    (left : a.measure i = ok (.Ok x)) (right : a.measure j = ok (.Ok y))
    (memory : (a.st.memory = none ∧ z = 0#u64) ∨ ∃ m, a.st.memory = some m ∧ a.measure m = ok (.Ok z))
    (run : commit a i j x y z = ok (.Ok (), w)) : Writes a w := by
  unfold commit at run
  obtain ⟨chosen, pick, run⟩ := bound run
  cases chosen with
  | none => simp at run
  | some pair =>
    obtain ⟨port, next⟩ := pair
    obtain ⟨old, get, run⟩ := bound run
    cases old with
    | none => simp at run
    | some r =>
      have live := ranks_of_read (a := a) has inv get
      obtain ⟨value, refined, run⟩ := bound run
      obtain ⟨packets, write, kept, effect⟩ := install_rank a.id value has inv (by
        rw [live.2]; intro impossible; cases impossible)
      have update := StoreProof.vindex_mut a.runtime.switches a.slot (List.getElem?_eq_some_iff.mp row).1
      simp only [write, update, bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq, true_and] at run
      exact ⟨i, j, port, next, r, value, ⟨⟨sampled shape probe, valid, probe, x, y, z, left, right,
        memory, pick⟩, has, row, live, refined, packets, kept, effect, run.symm⟩⟩

end DispatchProof.AdaptiveArm
