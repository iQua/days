import Proof.Dispatch.Projection
import Proof.Dispatch.Production

/-! # Preparing the host-0 projection as a fresh run

The input retains a wire packet and an armed timeout from the capture.
The physical endpoint and the receiving LP occupy different switch slots.
This checks the model's static admission rules on the projection alone.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof
open FelProof FelProof.Live Lists FelProof.Witness

private theorem slots : ExactStateOwnership network := by
  refine ⟨by unfold DescriptorSlotsValid; decide, ?_⟩
  intro k i
  cases k <;> constructor
  · intro h
    change i < 1 at h
    have : i = 0 := by omega
    subst i
    exact ⟨source, by decide, rfl, rfl, by simp [network, source, peer, physical]⟩
  · rintro ⟨n, mem, kind, rfl, _⟩
    rw [← kind]
    exact (show DescriptorSlotsValid network by unfold DescriptorSlotsValid; decide) n mem
  · intro h
    change i < 2 at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨peer, by decide, rfl, rfl, by simp [network, source, peer, physical]⟩
    · exact ⟨physical, by decide, rfl, rfl, by simp [network, source, peer, physical]⟩
  · rintro ⟨n, mem, kind, rfl, _⟩
    rw [← kind]
    exact (show DescriptorSlotsValid network by unfold DescriptorSlotsValid; decide) n mem

private theorem stores : InitialPacketStoresWellFormed network := by
  constructor
  · unfold DescriptorStoreSorted
    decide
  · intro n mem state read
    change n ∈ [source, peer, physical] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    all_goals
      have eq := Option.some.inj (Eq.trans (show some _ = _ from rfl) read)
      subst state
      unfold OwnedReferencesMatchStore
      decide

theorem static_image : StaticImageWellFormed network := by
  refine ⟨laws.ids, slots, ?_, ?_, ?_, ?_, ?_, ?_, ?_, laws.oracle, stores, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kind
    cases kind <;> decide
  · unfold UniqueEventKeys; decide
  · unfold InitialEventsOrdered; decide
  · unfold UniqueLinkIds; decide
  · unfold UniqueChannelRoutes; decide
  · unfold InitialTargetsDeclared; decide
  · unfold InitialKeysCanonical; decide
  · unfold InitialOriginSequencesReserved; decide
  · unfold PositiveLinkRates; decide
  · unfold DeclaredLinkEndpoints; decide
  · unfold PositiveChannelBounds; decide
  · unfold DeclaredChannelEndpoints; decide
  · unfold ChannelsReferenceDirectedLinks; decide
  · refine ⟨?_, ?_, ?_⟩
    · unfold EventMarkValid; decide
    · intro kind
      unfold LocalMarksValid
      cases kind <;> decide
    · simp [network]

private local instance (k : NodeKind) (e : EventKind) : Decidable (roleSupports k e) := by
  cases k <;> cases e <;> unfold roleSupports <;> infer_instance

theorem initial_roles : InitialEventsRoleCorrect network := by
  unfold InitialEventsRoleCorrect
  decide

private def emptySmall : Small L L := { heap := [], timers := [] }
private def one : Small L L := { heap := [parent], timers := [] }
private def two : Small L L := { heap := [parent, Sample.rawRemote 0], timers := [] }

private abbrev loadList := loader api.marks

private theorem load_step {a : Raw} {xs : L} {seen : List EventKey} {s next : Small L L}
    {final : Queue L L}
    (fresh : key a.key ∉ seen)
    (insert : fel.ScalarFutureEvents.insert_with store.heap store.map allocate
      (.Small s) a () = ok (.Ok (), .Small next))
    (rest : scalar.load_events_loop loadList.next loadList.fresh loadList.put xs
      (key a.key :: seen) (.Small next) = ok (.Ok (), final)) :
    scalar.load_events_loop loadList.next loadList.fresh loadList.put (a :: xs)
      seen (.Small s) = ok (.Ok (), final) := by
  rw [scalar.load_events_loop.eq_def]
  have read : loadList.next.call_mut (a :: xs) () = ok (some a, xs) := rfl
  have check : loadList.fresh.call_mut seen a.key = ok (true, key a.key :: seen) := by
    change ok (decide (key a.key ∉ seen), _) = _
    rw [decide_eq_true fresh]
  have put : loadList.put.call_mut (.Small s) a = ok (.Ok (), .Small next) := insert
  simp only [read, bind_ok, uncurry, check, ↓reduceIte, put,
    core.result.Result.Insts.CoreOpsTry.branch]
  exact rest

private theorem loaded :
    scalar.load_events loadList.next loadList.fresh loadList.put
      [parent, Sample.rawRemote 0, deadline] [] (.Small emptySmall) =
      ok (.Ok (), queue parent) := by
  unfold scalar.load_events
  refine load_step (next := one) (by decide) ?_ ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks emptySmall parent
      (by change 0 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind parent.kind ≠ .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, emptySmall, one, fel.FutureEvents.insert,
      Live.timeout, test, heap]
    rfl
  refine load_step (next := two) (by decide) ?_ ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks one
      (Sample.rawRemote 0) (by change 1 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind (Sample.rawRemote 0).kind ≠ .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, one, two, fel.FutureEvents.insert,
      Live.timeout, test, heap]
    rfl
  refine load_step (next := {two with timers := [deadline]}) (by decide) ?_ ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks two deadline
      (by change 2 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind deadline.kind = .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, two, fel.FutureEvents.insert,
      Live.timeout, test, timers]
    rfl
  rw [scalar.load_events_loop.eq_def]
  have done : loadList.next.call_mut [] () = ok (none, []) := rfl
  simp only [done, uncurry, bind_ok]
  rfl

def startup : Startup api network (queue parent) where
  I := L
  F := List EventKey
  Q := Queue L L
  B := Unit
  loader := loadList
  it := [parent, Sample.rawRemote 0, deadline]
  seen := []
  emptyQueue := .Small emptySmall
  loaded := queue parent
  events := Slice.from [parent, Sample.rawRemote 0, deadline] (by scalar_tac)
  input := rfl
  same := rfl
  view := by
    change empty 3 = store.small api.marks emptySmall
    simp [empty, Store.small, store, emptySmall]
  blank := rfl
  load := loaded
  queue := rfl

theorem startup_rep : InitialMachine network firstState ∧
    Represents api network (queue parent) firstState :=
  let init := (prepare static_image initial_roles fallback).1
  ⟨init, startup.represents init⟩

end DispatchProof.Tcp
