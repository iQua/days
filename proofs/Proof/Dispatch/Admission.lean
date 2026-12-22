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

def initialEvents : Slice Raw :=
  Slice.from [parent, Sample.rawRemote 0, deadline] (by scalar_tac)

private theorem load_step {a : Raw} {read next : Usize} {set set' : KeySet} {s s' q : Queue L L}
    (guard : read < Slice.len initialEvents) (get : Slice.index_usize initialEvents read = ok a)
    (check : RustTime.alloc.collections.btree.set.BTreeSet.insert
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.EventKey.Insts.CoreCmpOrd set a.key =
        ok (true, set'))
    (insert : fel.ScalarFutureEvents.insert_with store.heap store.map allocate s a () = ok (.Ok (), s'))
    (step : read + 1#usize = ok next)
    (rest : fel.ScalarFutureEvents.load_loop store.heap store.map allocate initialEvents () set' s'
      next = ok (.Ok q)) :
    fel.ScalarFutureEvents.load_loop store.heap store.map allocate initialEvents () set s read =
      ok (.Ok q) := by
  rw [fel.ScalarFutureEvents.load_loop.eq_def]
  simp only [guard, ↓reduceIte, get, bind_ok, check, uncurry, insert,
    core.result.Result.Insts.CoreOpsTry.branch, step]
  exact rest

/-- The extracted loader on the three events of the image. -/
private theorem loaded : fel.ScalarFutureEvents.load api.store.heap api.store.map
    Lists.copy api.alloc initialEvents api.env = ok (.Ok (queue parent)) := by
  have len : (Slice.len initialEvents).val = 3 := rfl
  have at' (i : Usize) (h : i.val < 3) : Slice.index_usize initialEvents i =
      ok ([parent, Sample.rawRemote 0, deadline][i.val]) := by
    obtain ⟨_, get, rfl⟩ := Protocols.success (Slice.index_usize_spec initialEvents i h)
    exact get
  have inside0 : (0#usize : Usize).val < 3 := by decide
  have inside1 : (1#usize : Usize).val < 3 := by decide
  have inside2 : (2#usize : Usize).val < 3 := by decide
  have up (a b : Usize) (h : b.val = a.val + 1) (small : b.val ≤ 3) : a + 1#usize = ok b := by
    obtain ⟨out, run, val⟩ := Protocols.success
      (Usize.add_spec (x := a) (y := 1#usize) (by simp; scalar_tac))
    rw [run, (Aeneas.Std.UScalar.eq_equiv out b).mpr (by simpa [h] using val)]
  have few : ¬ Slice.len initialEvents > fel.RADIX_PROMOTION_THRESHOLD := by
    rw [gt_iff_lt, Aeneas.Std.UScalar.lt_equiv, len, FelProof.threshold]; decide
  have start : fel.ScalarFutureEvents.sized store.heap store.map allocate
      (Slice.len initialEvents) () = ok (.Small {heap := [], timers := []}) := by
    simp only [fel.ScalarFutureEvents.sized, few, ↓reduceIte, fel.FutureEvents.with_capacity]
    simp [store, heap, timers]
  have fresh {t : KeySet} {ks : List EventKey} (a : Raw) (held : (seenKeys t).Perm ks)
      (new : key a.key ∉ ks) : ∃ t', RustTime.alloc.collections.btree.set.BTreeSet.insert
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.EventKey.Insts.CoreCmpOrd t a.key =
          ok (true, t') ∧ (seenKeys t').Perm (key a.key :: ks) := by
    obtain ⟨t', run, more⟩ := key_insert t a.key
    have out : key a.key ∉ seenKeys t := fun mem => new (held.subset mem)
    exact ⟨t', by simpa [out] using run, (more out).trans (held.cons _)⟩
  obtain ⟨t₁, one, held₁⟩ := fresh (t := ⟨[]⟩) (ks := []) parent (.refl _) List.not_mem_nil
  obtain ⟨t₂, two, held₂⟩ := fresh (Sample.rawRemote 0) held₁ (by decide)
  obtain ⟨t₃, three, _⟩ := fresh deadline held₂ (by decide)
  change fel.ScalarFutureEvents.load store.heap store.map Lists.copy allocate initialEvents () = _
  simp only [fel.ScalarFutureEvents.load,
    RustTime.alloc.collections.btree.set.BTreeSetTGlobal.new, bind_ok, start]
  refine load_step (a := parent) (s' := .Small {heap := [parent], timers := []}) (next := 1#usize)
    ((Aeneas.Std.UScalar.lt_equiv ..).mpr (len ▸ inside0)) (at' 0#usize inside0) one ?_
    (up 0#usize 1#usize rfl (by decide)) ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks ⟨[], []⟩ parent
      (by change 0 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind parent.kind ≠ .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, fel.FutureEvents.insert, Live.timeout, test, heap]
    rfl
  refine load_step (a := Sample.rawRemote 0)
    (s' := .Small {heap := [parent, Sample.rawRemote 0], timers := []}) (next := 2#usize)
    ((Aeneas.Std.UScalar.lt_equiv ..).mpr (len ▸ inside1)) (at' 1#usize inside1) two ?_
    (up 1#usize 2#usize rfl (by decide)) ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks ⟨[parent], []⟩
      (Sample.rawRemote 0) (by change 1 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind (Sample.rawRemote 0).kind ≠ .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, fel.FutureEvents.insert, Live.timeout, test, heap]
    rfl
  refine load_step (a := deadline) (s' := queue parent) (next := 3#usize)
    ((Aeneas.Std.UScalar.lt_equiv ..).mpr (len ▸ inside2)) (at' 2#usize inside2) three ?_
    (up 2#usize 3#usize rfl (by decide)) ?_
  · rw [fel.ScalarFutureEvents.insert_with, needs_promotion store api.marks
      ⟨[parent, Sample.rawRemote 0], []⟩ deadline (by change 2 ≤ Usize.max; scalar_tac), bind_ok]
    have test : kind deadline.kind = .retransmissionTimeout := by decide
    simp [needsPromotion, Store.small, store, fel.FutureEvents.insert, Live.timeout, test, timers]
    rfl
  rw [fel.ScalarFutureEvents.load_loop.eq_def, ite_eq_right (by
    rw [Aeneas.Std.UScalar.lt_equiv, len]; decide)]

def startup : Startup api network (queue parent) where
  events := initialEvents
  same := rfl
  copy := Lists.copy
  load := loaded

theorem startup_rep : InitialMachine network firstState ∧
    Represents api network (queue parent) firstState :=
  let init := (prepare static_image initial_roles fallback).1
  ⟨init, startup.represents init⟩

end DispatchProof.Tcp
