import Proof.Dispatch.OnSpec.AdaptiveMoves

/-! # A live rank lasts until its packet leaves the store

Each move in the part of a dispatch after any routing decision
leaves a live value alone or clears it for a retired packet. New
values, including those in the departure record, are always zero. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open StoreProof (store_insert store_insert_room store_remove)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {w x y : Rust} {k : U32} {p : event.PayloadId} {now : U64} {asks : Asks}

def Released (x y : Rust) (p : event.PayloadId) : Prop :=
  packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
    scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets p = ok none ∧
  scalar.TransitionState.drop_spray_choice x p = ok y ∧ choiceNow y p = none

theorem cleared {im T} (table : SprayTable im plan T x)
    (run : scalar.TransitionState.drop_spray_choice x p = ok y) : choiceNow y p = none := by
  obtain ⟨rt, has, inv⟩ := table.choices
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨_, _, run⟩ := bound run
  simp only [has] at run
  obtain ⟨ps, remove, _, view, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads rt.packets inv p
  rw [remove] at run
  simp only [bind_ok, uncurry] at run
  have empty : StoreProof.storeMap choiceOf ps p.val = none := by rw [view]; simp [StoreSpec.Map.erase]
  split at run
  · cases Completion.same run; simp [choiceNow, empty]
  · split at run
    · obtain ⟨_, _, run⟩ := bound run
      cases Completion.same run; simp [choiceNow, empty]
    · cases Completion.same run; simp [choiceNow, empty]

theorem installed {im T} (table : SprayTable im plan T x)
    (run : scalar.TransitionState.install_spray_choice x p k = ok y) : choiceNow y p = some k := by
  obtain ⟨rt, has, inv⟩ := table.choices
  unfold scalar.TransitionState.install_spray_choice at run
  simp only [has] at run
  obtain ⟨⟨_, ps⟩, put, run⟩ := bound run
  obtain ⟨_, stored, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads rt.packets inv ⟨p, k⟩
    (store_insert_room choiceInst choiceCopy choiceOf choice_reads rt.packets inv ⟨p, k⟩ put)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Completion.same (put.symm.trans stored))
  cases Completion.same run
  simp [choiceNow, view, StoreSpec.Map.put, choiceOf]

def Fresh (asks : Asks) (w : Rust) : Prop :=
  ∀ d k, asks d k → (∀ j, ¬Held w d.id j) ∧ k = 0#u32

theorem Network.noNew (net : Network r plan) (fresh : Fresh asks w)
    (table : SprayTable r.net plan now.val w) (moves : SprayMoves now asks w x)
    (held : Held x p k) : Held w p k ∨ k = 0#u32 := by
  rcases (moves.stepped table net.woven net.checked.present).2.2 _ _ held with
    old | drew | ⟨d, _, permitted⟩
  · exact .inl old
  · exact .inr (drew_zero net drew)
  · exact .inr (fresh _ _ permitted).2

theorem Network.preserved (net : Network r plan) (fresh : Fresh asks w)
    (table : SprayTable r.net plan now.val w) (moves : SprayMoves now asks w x)
    (move : SprayMove now asks x y) (had : choiceNow x p = some k) :
    choiceNow y p = some k ∨ Released x y p := by
  have here := (moves.stepped table net.woven net.checked.present).1
  rcases move.choice_stays here net.checked.present had with same | rewrite
  · exact .inl same
  cases rewrite with
  | drops _ gone run => exact .inr ⟨gone, run, cleared here run⟩
  | copies d v is given run =>
    subst p
    obtain ⟨unused, zero⟩ := fresh _ _ given
    have old := (net.noNew fresh table moves (.inl had)).resolve_left (unused k)
    exact .inl ((installed here run).trans (congrArg some (zero.trans old.symm)))

end DispatchProof.OnSpec.Adaptive
