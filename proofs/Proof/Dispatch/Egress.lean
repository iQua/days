import Proof.Dispatch.Switch
import Proof.Dispatch.Wire
import Proof.Dispatch.Records

/-! # Ownership and mark changes of a plain FIFO port

A ready event releases its own hold and the selected queue hold. It
commits the selected packet irrespective of the wake payload. A later
completion releases its own hold and the committed hold. The caller
supplies the private protocol updates and the flat FIFO projection.
-/

namespace DispatchProof.Egress

open DaysExecutor DispatchSpec EventProof ServiceProof
open Aeneas.Std (U64)
open Aeneas.Std.Result

variable {S : StateFamily} (image : SimulationImage S) (n : NodeDescriptor)

private theorem distinct (p q : Nat) :
    ownedQueueReference image n.id p ≠ ownedInServiceReference image n.id q := by
  intro same
  cases congrArg OwnedPacketReference.owner same

private theorem queued (q : List Nat) (unique : q.Nodup) :
    (q.map (ownedQueueReference image n.id)).Nodup := by
  apply unique.map
  intro a b h
  cases congrArg OwnedPacketReference.owner h
  rfl

private theorem exchange (xs : List OwnedPacketReference) (a b : OwnedPacketReference)
    (different : a ≠ b) :
    [a].Perm (listBagDifference (a :: xs) (xs ++ [b])) ∧
    [b].Perm (listBagDifference (xs ++ [b]) (a :: xs)) := by
  constructor <;> rw [List.perm_iff_count] <;> intro x <;>
    rw [count_listBagDifference] <;>
    simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq]
  all_goals split <;> split <;> first | omega | grind

def startFrame (old new : S n.kind) (rest marks : List Nat) (s : Service) (d a next : U64) :
    Frame S :=
  let e := wire s.parent false
  let p := s.payload.val
  ⟨n, e, ⟨old, p :: rest, [], marks⟩,
    { nextState := ⟨new, rest, [p], marks⟩
      children := (servicePair s d a next).map Recorded.wire
      packetReferenceIncrements := [ownedInServiceReference image n.id p]
      packetReferenceConsumptions := [ownedEventReference image e, ownedQueueReference image n.id p]
      summaryDelta := RunSummary.zero
      observedPackets := [], arrivals := [], departures := []
      decisions := [⟨n.id, e.key, p, true⟩] }⟩

/-- Discharge the six effect obligations for an idle port starting its
    head. The only channel needed is the delivery's service lane. -/
theorem started (old new : S n.kind) (rest marks : List Nat) (s : Service)
    {before out : Children} {d a next last minimum : U64} {channel : RustTime.image.RemoteChannel}
    (sent : Sent s before d a next last out)
    (ready : s.parent.kind = .TxReady) (owner : n.id = s.parent.target.val)
    (unique : rest.Nodup)
    (valid : LocalMarksValid image (⟨old, s.payload.val :: rest, [], marks⟩ : RoleState S n.kind))
    (snapshot : marks.contains s.payload.val = s.marked)
    (create : RustTime.image.RemoteChannel.for_packet_link_to s.link s.target minimum =
      ok (.Ok channel))
    (declared : TimeProof.link s.link ∈ image.links)
    (source : s.link.source = s.parent.target)
    (bytes : image.wireBytes (s.arrival a next).wire = s.bytes.val)
    (lane : (image.packetIdentity s.payload.val).kind.deliveryLane = some .service)
    (present : TimeProof.serviceChannel channel ∈ image.channels)
    (size : minimum.val ≤ s.bytes.val) (machine : MachineState S)
    (token : EventCopyValid image (wire s.parent false))
    (order : ServiceOrder image n (wire s.parent false) s.payload.val)
    (once : image.cut s.payload.val ≠ none → n.kind = .switch → s.payload.val ∉ rest)
    (children : ∀ c ∈ (servicePair s d a next).map Recorded.wire, EventCopyValid image c) :
    let f := startFrame image n old new rest marks s d a next
    Effects image machine f ∧ ServiceDecisionChildrenMatch image f.result := by
  intro f
  have parent : f.parent.kind = .txReady := congrArg kind ready
  obtain ⟨remove, add⟩ := exchange (rest.map (ownedQueueReference image n.id)) _ _
    (distinct image n s.payload.val s.payload.val)
  have updated : LocalMarksValid image f.result.nextState := by
    refine ⟨valid.1, fun p hp => ⟨?_, (valid.2 p hp).2⟩⟩
    have mem := (valid.2 p hp).1
    simpa [f, startFrame, RoleState.wireCopies, or_comm] using mem
  have matches' : ServiceDecisionChildrenMatch image f.result :=
    (service_decision s d a next image lane f.result rfl).mpr rfl
  have starts (cut : image.cut s.payload.val ≠ none) (sw : n.kind = .switch) :
      StartsService image n f.parent f.input f.result s.payload.val :=
    ⟨owner.symm, parent, rfl, List.mem_cons_self, by simp [f, startFrame], once cut sw,
      List.mem_singleton.mpr rfl, matches'⟩
  refine ⟨⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩,
    matches'⟩
  · rw [eventPacketReferences, parent]
    simpa [f, startFrame, stateReferenceConsumptions, ownedRoleStateReferences] using
      remove.cons (ownedEventReference image f.parent)
  · simpa [ReferenceIncrementsValid, f, startFrame, stateReferenceIncrements,
      ownedRoleStateReferences] using add
  · simp only [f, startFrame, ownedRoleStateReferences, List.map_singleton]
    refine List.nodup_append.mpr ⟨queued image n rest unique, by simp, ?_⟩
    intro r hr t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ht
    exact distinct image n p s.payload.val
  · refine ⟨?_, no_arrival (by simp [parent]) rfl, by simp [parent], ?_, fun _ => token,
      fun child mem _ => service_copies order owner starts children child mem⟩
    · rw [snapshot_unchanged (before := f.input) (r := f.result) (fun _ h => h)]
      refine ⟨by intro h; contradiction, by simp [parent], valid, updated,
        ?_, ?_, service_marks f.input s d a next snapshot, by simp [f, startFrame]⟩
      · intro p _ h
        simpa [f, startFrame, incomingMark, wire] using h
      · intro p hp
        exact .inl (by simp [f, startFrame, incomingMark, wire, show p ∈ marks from hp])
    · refine ⟨by simp [parent], fun p hp fresh => ?_, fun p hp _ => ?_⟩
      · exact absurd (List.mem_cons_of_mem s.payload.val hp) fresh
      · obtain rfl := List.mem_singleton.mp hp
        exact order.committed starts
  · exact (service_batch sent none (.nil ..) create image false declared source bytes lane
      present size n owner f.result rfl (by simp)).2.2.2.2

/-- `token` is the payload the wake names. A host names the completed
    packet, a switch the one it may serve next. -/
def finishFrame (old new : S n.kind) (rest marks : List Nat) (a : RustTime.event.Event)
    (seq : U64) (reserve mark : Bool) (token : U64 := a.payload)
    (before : List Nat := [a.payload.val]) (after : List Nat := []) : Frame S :=
  let e := wire a mark
  let p := a.payload.val
  let packet := image.wirePacket e
  ⟨n, e, ⟨old, rest, before, marks⟩,
    { nextState := ⟨new, rest, after, marks.filter (· != p)⟩
      children := if reserve then [(Host.wake { a with payload := token } seq).wire] else []
      packetReferenceIncrements := []
      packetReferenceConsumptions := [ownedEventReference image e, ownedInServiceReference image n.id p]
      summaryDelta := Trace.departed packet.sizeBytes
      observedPackets := [packet.toDescriptor mark]
      departures := [⟨e.key, p, e.key.timeNs⟩], arrivals := [], decisions := [] }⟩

theorem finishFrame_one (old new : S n.kind) (rest marks : List Nat) (a : RustTime.event.Event)
    (seq : U64) (reserve mark : Bool) (token : U64) :
    let f := finishFrame image n old new rest marks a seq reserve mark token
    f.input.committedService = [a.payload.val] ∧ f.result.nextState.committedService = [] := ⟨rfl, rfl⟩

/-- The current completion is one of the events of the fixed attempt.
Only a queued header may be named by a new header wake. -/
structure CompletionOrder (image : SimulationImage S) (n : NodeDescriptor) (a : RustTime.event.Event)
    (mark : Bool) (q : List Nat) (seq : U64) (reserve : Bool) (token : U64) : Prop where
  input : EventCopyValid image (wire a mark)
  localOrigin : image.cut a.payload.val ≠ none → a.key.origin_node.val = n.id
  wake : reserve = true → WakeOrder image q (Host.wake { a with payload := token } seq).wire

/-- Completing the committed packet clears just its local CE bit. Its
    departure retains that bit. A same-time wake has no CE or remote lane. -/
theorem finished_at (old new : S n.kind) (rest marks : List Nat) (a : RustTime.event.Event)
    (seq : U64) (reserve mark : Bool)
    (done : a.kind = .TxComplete) (owner : n.id = a.target.val)
    (before after : List Nat) (moved : before.Perm (a.payload.val :: after))
    (unique : (rest ++ after).Nodup) (absent : a.payload.val ∉ rest ++ after)
    (valid : LocalMarksValid image (⟨old, rest, before, marks⟩ : RoleState S n.kind))
    (snapshot : marks.contains a.payload.val = mark)
    (id : (image.packetIdentity a.payload.val).id = a.payload.val)
    (machine : MachineState S) (token : U64 := a.payload)
    (order : CompletionOrder image n a mark rest seq reserve token) :
    Effects image machine (finishFrame image n old new rest marks a seq reserve mark token before after) := by
  let f := finishFrame image n old new rest marks a seq reserve mark token before after
  have parent : f.parent.kind = .txComplete := congrArg kind done
  have updated : LocalMarksValid image f.result.nextState := by
    refine ⟨valid.1.filter _, ?_⟩
    intro p hp
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hp
    have seen := (valid.2 p mem).1
    refine ⟨?_, (valid.2 p mem).2⟩
    change p ∈ rest ++ before at seen
    change p ∈ rest ++ after
    rw [List.mem_append] at seen ⊢
    exact seen.imp_right fun mem => (List.mem_cons.mp (moved.mem_iff.mp mem)).resolve_left (bne_iff_ne.mp ne)
  change Effects image machine f
  refine ⟨?_, ?_, ?_, no_timer f.parent f.input f.result (by simp [parent]) rfl _, ?_, ?_⟩
  · rw [eventPacketReferences, parent]
    simp only [f, finishFrame, stateReferenceConsumptions, ownedRoleStateReferences, List.perm_iff_count]
    intro r
    simp [count_listBagDifference, (moved.map (ownedInServiceReference image n.id)).count_eq r, List.count_cons]
    omega
  · simp only [f, finishFrame, ReferenceIncrementsValid, stateReferenceIncrements,
      ownedRoleStateReferences, List.perm_iff_count]
    intro r
    simp [count_listBagDifference, (moved.map (ownedInServiceReference image n.id)).count_eq r, List.count_cons]
  · change (rest.map (ownedQueueReference image n.id) ++ after.map (ownedInServiceReference image n.id)).Nodup
    obtain ⟨first, last, _⟩ := List.nodup_append.mp unique
    refine List.nodup_append.mpr ⟨queued image n rest first, last.map ?_, ?_⟩
    · intro a b eq
      cases congrArg OwnedPacketReference.owner eq
      rfl
    · intro a ma b mb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ma
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp mb
      exact distinct image n i j
  · refine ⟨?_, no_arrival (by simp [parent]) rfl, by simp [parent], ?_, fun _ => order.input, ?_⟩
    · rw [snapshot_quiet (by simp [parent])]
      refine ⟨?_, fun _ => snapshot.symm, valid, updated, ?_, ?_, ?_, ?_⟩
      · intro hm
        have seen : a.payload.val ∈ marks := List.contains_iff_mem.mp (snapshot.trans hm)
        exact ⟨(valid.2 _ seen).2, .inr (.inr parent)⟩
      · intro p hp h
        have diff : p ≠ a.payload.val := fun eq => absent (eq ▸ (show p ∈ rest ++ after from hp))
        simp [f, finishFrame, incomingMark, wire, Ne.symm diff] at h
        simp [f, finishFrame, h, diff]
      · intro p hp
        have seen : p ∈ marks := (List.mem_filter.mp hp).1
        exact .inl (by simp [f, finishFrame, incomingMark, seen])
      · cases reserve <;> simp [f, finishFrame, Host.wake, Recorded.wire, wire, emittedMark, kind]
      · have key : (image.wirePacket (wire a mark)).id = a.payload.val := wire_id id
        simp only [f, finishFrame, List.forall_mem_singleton, PacketIdentity.ecnMarked_toDescriptor,
          PacketIdentity.id_toDescriptor, key]
        simp [observedMark, incomingMark, wire]
        exact fun h => snapshot.symm.trans (List.contains_iff_mem.mpr h)
    · exact ⟨fun _ cut => ⟨order.localOrigin cut, moved.mem_iff.mpr List.mem_cons_self, absent⟩,
        fun _ hp fresh => absurd hp fresh,
        fun _ hp fresh => absurd (moved.mem_iff.mpr (List.mem_cons_of_mem _ hp)) fresh⟩
    · intro child mem _
      simp only [f, finishFrame] at mem
      split at mem
      · rename_i reserved
        obtain rfl := List.mem_singleton.mp mem
        exact (order.wake reserved).child rfl owner.symm owner.symm
      · contradiction
  · cases reserve <;>
      simp [RemoteChildrenCertified, f, finishFrame, Host.wake, Recorded.wire, wire, owner]

/-- The completion rule on a single busy slot. -/
theorem finished (old new : S n.kind) (rest marks : List Nat) (a : RustTime.event.Event)
    (seq : U64) (reserve mark : Bool)
    (done : a.kind = .TxComplete) (owner : n.id = a.target.val)
    (unique : rest.Nodup) (absent : a.payload.val ∉ rest)
    (valid : LocalMarksValid image (⟨old, rest, [a.payload.val], marks⟩ : RoleState S n.kind))
    (snapshot : marks.contains a.payload.val = mark)
    (id : (image.packetIdentity a.payload.val).id = a.payload.val)
    (machine : MachineState S) (token : U64 := a.payload)
    (order : CompletionOrder image n a mark rest seq reserve token) :
    Effects image machine (finishFrame image n old new rest marks a seq reserve mark token) := by
  exact finished_at image n old new rest marks a seq reserve mark done owner [a.payload.val] [] (.refl _)
    (by simpa using unique) (by simpa using absent) valid snapshot id machine token order


end DispatchProof.Egress
