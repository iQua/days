import Proof.Dispatch.Results
import Proof.Dispatch.Wire

/-! # A step of the serial model is a step of a round

`localRoundStep_materializes_scalar` takes a step of a round to a step of the serial model. The two theorems here go the
other way. `Shadow.next`: a step that the serial model takes can be taken inside a round, by the LP that
executes the event. `Shadow.exchange`: when all LPs have drained, the exchange can be executed, and it ends in
a state from which the next round can start. Both need that no buffered event is below the horizon, and that no
buffered event is a retransmission timeout: a timeout holds no packet, and an envelope always does. -/

namespace DispatchProof

open DaysExecutor

variable {S : StateFamily} {image : SimulationImage S} {step : TransitionRelation S}

/-! ## The packets that an LP holds -/

abbrev Genuine (image : SimulationImage S) (r : OwnedPacketReference) : Prop :=
  r.descriptor = image.packetIdentity r.descriptor.id

abbrev releaseAll (refs : List OwnedPacketReference) (store : List PacketStoreEntry) : List PacketStoreEntry :=
  refs.foldl (fun current reference => releaseOwnedReference reference current) store

abbrev acquireAll (refs : List OwnedPacketReference) (store : List PacketStoreEntry) : List PacketStoreEntry :=
  refs.foldl (fun current reference => acquireOwnedReference reference current) store

private theorem match_perm {refs same : List OwnedPacketReference} {store : List PacketStoreEntry} (perm : refs.Perm same)
    (holds : OwnedReferencesMatchStore refs store) : OwnedReferencesMatchStore same store :=
  ⟨fun r mem => by rw [← perm.count_eq]; exact holds.1 r (perm.mem_iff.mpr mem),
    fun entry mem owner inside => by rw [← perm.count_eq]; exact holds.2 entry mem owner inside⟩

private theorem held_of_match {refs part : List OwnedPacketReference} {store : List PacketStoreEntry}
    (holds : OwnedReferencesMatchStore refs store) (le : ∀ r, part.count r ≤ refs.count r) : PacketReferencesHeld part store := by
  intro r mem
  have := List.count_pos_iff.mpr mem
  rw [← holds.1 r (List.count_pos_iff.mp (by have := le r; omega))]
  exact le r

/-- A store that holds `held` releases `gone` and acquires `new`. -/
theorem store_turn {store : List PacketStoreEntry} {held gone new final : List OwnedPacketReference}
    (coherent : DescriptorStoreCoherent image store) (holds : OwnedReferencesMatchStore held store)
    (genuine : ∀ r ∈ held, Genuine image r) (genuineGone : ∀ r ∈ gone, Genuine image r) (genuineNew : ∀ r ∈ new, Genuine image r)
    (inside : PacketReferencesHeld gone store) (normal : final.Perm (new ++ listBagDifference held gone)) (once : final.Nodup) :
    DescriptorStoreCoherent image (acquireAll new (releaseAll gone store)) ∧
      OwnedReferencesMatchStore final (acquireAll new (releaseAll gone store)) := by
  obtain ⟨coherent', refs⟩ := releaseOwnedReferences_preserves image gone store coherent genuineGone inside
  have kept : (storeOwnedReferences (releaseAll gone store)).Perm (listBagDifference held gone) := by
    rw [refs]
    exact listBagDifference_perm ((ownedReferencesMatchStore_iff_perm image held store coherent genuine).mp holds).symm (.refl _)
  have once' := (normal.trans (kept.symm.append_left new)).nodup_iff.mp once
  obtain ⟨onceNew, _, apart⟩ := List.nodup_append.mp once'
  obtain ⟨coherent'', refs'⟩ := acquireOwnedReferences_preserves image new (releaseAll gone store) coherent' onceNew genuineNew
    fun r mem => by
      rw [← storeOwnedReferences_count image _ r coherent' (genuineNew r mem)]
      exact List.count_eq_zero.mpr fun other => apart r mem r other rfl
  have genuineFinal : ∀ r ∈ final, Genuine image r := by
    intro r mem
    rcases List.mem_append.mp (normal.mem_iff.mp mem) with mem | mem
    · exact genuineNew r mem
    · refine genuine r (List.count_pos_iff.mp ?_)
      have := List.count_pos_iff.mpr mem
      rw [count_listBagDifference] at this
      omega
  exact ⟨coherent'', (ownedReferencesMatchStore_iff_perm image final _ coherent'' genuineFinal).mpr
    ((normal.trans (kept.symm.append_left new)).trans refs'.symm)⟩

/-! ## Envelopes -/

/-- The envelope that an LP builds for an event of another LP. -/
def envelope (image : SimulationImage S) (source : NodeId) (e : Event) : RemoteEnvelope :=
  ⟨source, e, (image.wirePacket e).toDescriptor e.ecnMarked⟩

/-- The physical message, including its service mark, is published unchanged.
Only the hold accounting uses a projection back to the original key. -/
private theorem ledger_map (vs : List RemoteEnvelope) :
    ledgerEnvelopes image vs = vs.map (RemoteEnvelope.forLedger image) := by
  cases ht : image.trimming
  · simp only [ledgerEnvelopes, ht]
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, ih.symm, RemoteEnvelope.forLedger, ht]
  · simp only [ledgerEnvelopes, ht]

@[local simp] private theorem ledger_event (v : RemoteEnvelope) :
    (v.forLedger image).event = v.event := by
  unfold RemoteEnvelope.forLedger
  split <;> rfl

@[local simp] private theorem ledger_source (v : RemoteEnvelope) :
    (v.forLedger image).source = v.source := by
  unfold RemoteEnvelope.forLedger
  split <;> rfl

private theorem ledger_append (vs ws : List RemoteEnvelope) :
    ledgerEnvelopes image (vs ++ ws) = ledgerEnvelopes image vs ++ ledgerEnvelopes image ws := by
  simp only [ledger_map, List.map_append]

private theorem ledger_packet {v : RemoteEnvelope} (same : v.Coherent image) :
    (v.forLedger image).packet.identity = image.packetIdentity v.event.payload := by
  cases ht : image.trimming
  · unfold RemoteEnvelope.Coherent at same
    simp [RemoteEnvelope.forLedger, ht, same, SimulationImage.wirePacket, SimulationImage.copyAt]
  · simp [RemoteEnvelope.forLedger, ht]

private theorem coherent_ref {v : RemoteEnvelope} (same : v.Coherent image) :
    ownedEnvelopeReference (v.forLedger image) = ownedEnvelopeEventReference image v.source v.event := by
  simp [ownedEnvelopeReference, ownedEnvelopeEventReference, ledger_packet same]

private theorem envelope_ref (source : NodeId) (e : Event) :
    ownedEnvelopeReference ((envelope image source e).forLedger image) = ownedEnvelopeEventReference image source e :=
  coherent_ref (v := envelope image source e) rfl

private theorem genuine_out {vs : List RemoteEnvelope} (oracle : DescriptorOracleWellFormed image)
    (same : ∀ v ∈ vs, v.Coherent image) :
    ∀ x ∈ (ledgerEnvelopes image vs).map ownedEnvelopeReference, Genuine image x := by
  rw [ledger_map]
  intro x inside
  obtain ⟨v, there, rfl⟩ := List.mem_map.mp inside
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp there
  rw [coherent_ref (same w mem)]
  simp [Genuine, ownedEnvelopeEventReference, (oracle w.event.payload).1]

private theorem envelopes_built (oracle : DescriptorOracleWellFormed image) {source : NodeId} {store : List PacketStoreEntry}
    {events : List Event} (held : ∀ e ∈ events, 0 < ownedReferenceCount (ownedEnvelopeEventReference image source e) store) :
    RemoteEnvelopesFromStore image source store events (events.map (envelope image source)) := by
  induction events with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨rfl, rfl, ?_, wire_id (oracle e.payload).1, rfl,
      ih fun o mem => held o (List.mem_cons_of_mem _ mem)⟩
    rw [envelope_ref]
    exact held e List.mem_cons_self

private theorem owners_apart {n : NodeDescriptor} {pending : List Event} {role : RoleState S n.kind} {out : List RemoteEnvelope}
    (canonical : CanonicalPending pending) (once : (ownedRoleStateReferences image n role).Nodup)
    (keys : (out.map fun v => v.event.key).Nodup) :
    ((pendingOwnedReferencesFor image n.id pending ++ ownedRoleStateReferences image n role) ++
      out.map ownedEnvelopeReference).Nodup := by
  refine List.nodup_append.mpr ⟨machine_owner_shape_nodup image n pending role canonical once, ?_, ?_⟩
  · exact map_nodup_of_key_nodup out _ _ keys fun a b eq => by
      have := congrArg OwnedPacketReference.owner eq
      simp only [ownedEnvelopeReference, ReferenceOwner.envelope.injEq] at this
      exact this.2
  · intro r mem o other eq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp other
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
      exact absurd (congrArg OwnedPacketReference.owner eq) (by simp [ownedEventReference, ownedEnvelopeReference])
    · rcases List.mem_append.mp mem with mem | mem <;> obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem <;>
        exact absurd (congrArg OwnedPacketReference.owner eq)
          (by simp [ownedQueueReference, ownedInServiceReference, ownedEnvelopeReference])

/-- The holds for the children of a call: those that stay, and those in envelopes. -/
private theorem children_split {source : NodeId} {children : List Event}
    (packets : ∀ e ∈ children, e.target ≠ source → e.kind ≠ .retransmissionTimeout) :
    (childPacketReferences image source children).Perm
      (pendingOwnedReferencesFor image source (localChildren source children) ++
        (remoteChildren source children).map (ownedEnvelopeEventReference image source)) := by
  induction children with
  | nil => exact .refl _
  | cons e rest ih =>
    have ih := ih fun o mem => packets o (List.mem_cons_of_mem _ mem)
    have own := packets e List.mem_cons_self
    unfold childPacketReferences pendingOwnedReferencesFor localChildren remoteChildren at ih ⊢
    by_cases stays : e.target = source
    · by_cases timer : e.kind = .retransmissionTimeout
      · simpa [List.filter_cons, stays, timer] using ih
      · simpa [List.filter_cons, stays, timer, ownedChildReferenceAtSource] using ih
    · have timer := own stays
      simp only [List.filter_cons, stays, timer, ne_eq, not_false_eq_true, decide_true, decide_false, ↓reduceIte,
        List.map_cons, Bool.false_eq_true, ownedChildReferenceAtSource]
      exact (ih.cons _).trans List.perm_middle.symm

/-! ## The round beside the serial model -/

/-- A state inside a round, and the state of the serial model after the same events. -/
structure Shadow (image : SimulationImage S) (bounds : BoundFamily) (cpu : RoundState S) (s : MachineState S) : Prop where
  progress : RoundScalarProgress image cpu s
  held : RoundReferencesHeld image cpu
  coherent : ∀ n ∈ image.nodes, DescriptorStoreCoherent image (cpu.machine.packetStore n)
  out : ∀ n ∈ image.nodes, ∀ v ∈ cpu.outboxes n.id, v.source = n.id ∧ v.Coherent image ∧ ¬ belowBound bounds v.event ∧
    v.event.kind ≠ .retransmissionTimeout

variable {bounds : BoundFamily} {cpu : RoundState S} {s s' : MachineState S} {e : Event} {n : NodeDescriptor}

theorem Shadow.start (ready : PostExchangeStart image cpu) : Shadow image bounds cpu cpu.machine :=
  ⟨roundScalarProgress_start image cpu ready, ready.2.2, ready.2.1.2.2.2.2.1, fun n mem v inside => by
    rw [ready.1 n mem] at inside; cases inside⟩

theorem Shadow.wellFormed (h : Shadow image bounds cpu s) : MachineWellFormed image s := h.progress.1

theorem Shadow.roles (h : Shadow image bounds cpu s) : ∀ n ∈ image.nodes, cpu.machine.localState n = s.localState n := h.progress.2.2.1

theorem Shadow.cover (h : Shadow image bounds cpu s) : ∀ e, e ∈ s.pending ↔ e ∈ roundEventUniverse image cpu :=
  h.progress.2.2.2.2.2.2.2.1

/-- An event below the horizon is never in an envelope. -/
theorem Shadow.here (h : Shadow image bounds cpu s) (mem : e ∈ s.pending) (below : belowBound bounds e) : e ∈ cpu.machine.pending := by
  rcases List.mem_append.mp ((h.cover e).mp mem) with mem | mem
  · exact mem
  · obtain ⟨v, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n, node, inside⟩ := List.mem_flatMap.mp inside
    exact absurd below (h.out n node v inside).2.2.1

private theorem Shadow.outKeys (h : Shadow image bounds cpu s) :
    ((flattenedOutboxes image cpu).map fun v => v.event.key).Nodup := by
  have once := (List.nodup_append.mp h.progress.2.1).2.1
  have := List.Nodup.map_on (f := Event.key) (fun a ma b mb eq =>
    event_eq_of_canonical_key_eq s.pending h.wellFormed.1 ((h.cover a).mpr (List.mem_append_right _ ma))
      ((h.cover b).mpr (List.mem_append_right _ mb)) eq) once
  simpa [List.map_map, Function.comp_def] using this

/-- **A step of the serial model is a step of the round.** The LP takes the least of its events below the horizon. -/
theorem Shadow.next (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (det : TransitionDeterministic step) (targets : GeneratedEventsRoleCorrect image step)
    (descriptors : TransitionDescriptorEffectsCoherent image step) (h : Shadow image bounds cpu s)
    (once : AvailableEventStep image step e s s') (node : n ∈ image.nodes) (at' : e.target = n.id) (below : belowBound bounds e)
    (least : ∀ o ∈ cpu.machine.pending, o.target = n.id → belowBound bounds o → e.key ≤ o.key)
    (far : ∀ child, PotentialEmissionEdge step e child → child.target ≠ e.target →
      ¬ belowBound bounds child ∧ child.kind ≠ .retransmissionTimeout) :
    ∃ cpu', LocalRoundStep image step bounds n cpu e cpu' ∧ Shadow image bounds cpu' s' := by
  have wf := h.wellFormed
  have wf' := availableEventStep_preserves_machineWellFormed image step ids oracle targets descriptors e s s' wf once
  obtain ⟨mem, m, nodeM, r, atM, tr, _, allocates, applies, _, _, pending', emissions'⟩ := id once
  obtain rfl := node_eq_of_unique_ids ids node nodeM (at'.symm.trans atM)
  have far : ∀ child ∈ r.children, child.target ≠ n.id → ¬ belowBound bounds child ∧ child.kind ≠ .retransmissionTimeout :=
    fun child inside away => far child ⟨n, _, r, tr, inside⟩ (at' ▸ away)
  have here := h.here mem below
  obtain ⟨_, _, roles, summary, packets, departures, arrivals, cover, cursor, allocated, edges, canonical, _⟩ := h.progress
  obtain ⟨sequence, childKeys, childFresh, allocated', cursorHere, cursorOther⟩ := allocates
  obtain ⟨state', _, others, ⟨summary', packets', departures', arrivals'⟩, gone, new, timers, wire⟩ := applies
  have cancelled := h.progress.cancelledTimer_eq e r.supersededTimer
  obtain ⟨genuineNew, genuineGone, _⟩ := descriptors n e _ r tr
  have known : ∀ o ∈ roundEventUniverse image cpu, o.key ∈ s.allocatedKeys := fun o mem => (wf.2.2.2.1 o ((cover o).mpr mem)).1
  -- The state after the step.
  let stay := localChildren n.id r.children
  let away := remoteChildren n.id r.children
  let sent := away.map (envelope image n.id)
  let queue := insertEvents stay (dispatchResidue e r.supersededTimer cpu.machine.pending)
  let cpu' : RoundState S :=
    { machine := { s' with
        packetStore := fun t => if t.id = n.id then
            holdEmittedChildReferences image n.id r.children (applyPacketEffects r (cpu.machine.packetStore t))
          else cpu.machine.packetStore t
        pending := queue }
      outboxes := fun id => if id = n.id then cpu.outboxes id ++ sent else cpu.outboxes id
      cancelled := cpu.cancelled ++ (cancelledTimer e r.supersededTimer cpu.machine.pending).toList }
  have fresh : ∀ child ∈ r.children, ∀ o ∈ roundEventUniverse image cpu, child.key ≠ o.key :=
    fun child inside o other eq => childFresh child inside (eq ▸ known o other)
  have canonical' : CanonicalPending queue := by
    refine canonicalPending_insertEvents _ _ (canonicalPending_dispatchResidue canonical) ?_ fun child inside o other => ?_
    · exact (List.filter_sublist.map Event.key).nodup childKeys
    · exact fresh child (List.mem_filter.mp inside).1 o (List.mem_append_left _ (mem_of_mem_dispatchResidue other))
  -- What the LP holds, before and after.
  have outKeys : ((cpu.outboxes n.id ++ sent).map fun v => v.event.key).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · obtain ⟨front, back, eq⟩ := List.append_of_mem node
      have := h.outKeys
      unfold flattenedOutboxes at this
      simp only [eq, List.flatMap_append, List.flatMap_cons, List.map_append] at this
      exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
    · have : sent.map (fun v => v.event.key) = away.map Event.key := by simp [sent, envelope]
      rw [this]
      exact (List.filter_sublist.map Event.key).nodup childKeys
    · intro a old b young eq
      obtain ⟨v, inside, rfl⟩ := List.mem_map.mp old
      obtain ⟨w, new, is⟩ := List.mem_map.mp young
      obtain ⟨child, made, rfl⟩ := List.mem_map.mp new
      refine absurd (eq.trans is.symm).symm (fresh child (List.mem_filter.mp made).1 v.event ?_)
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨n, node, inside⟩))
  let P := pendingOwnedReferencesFor image n.id cpu.machine.pending
  let R := ownedRoleStateReferences image n (cpu.machine.localState n)
  let O := (ledgerEnvelopes image (cpu.outboxes n.id)).map ownedEnvelopeReference
  let final := (pendingOwnedReferencesFor image n.id queue ++ ownedRoleStateReferences image n r.nextState) ++
    (ledgerEnvelopes image (cpu.outboxes n.id ++ sent)).map ownedEnvelopeReference
  have onceRole : (ownedRoleStateReferences image n r.nextState).Nodup := by
    have := machineOwnedReferencesFor_nodup image s' wf' n node oracle
    unfold machineOwnedReferencesFor at this
    rw [state'] at this
    exact (List.nodup_append.mp this).2.1
  have onceFinal : final.Nodup := owners_apart canonical' onceRole (by
    simpa [ledger_map, Function.comp_def] using outKeys)
  have splitP := pendingOwnedReferencesFor_split image n.id cpu.machine.pending e here at'
  have queueRefs := pendingOwnedReferencesFor_insertEvents image n.id (dispatchResidue e r.supersededTimer cpu.machine.pending) stay
  rw [pendingOwnedReferencesFor_dispatchResidue] at queueRefs
  have kids := children_split (image := image) fun child inside away => (far child inside away).2
  have sentRefs : (ledgerEnvelopes image sent).map ownedEnvelopeReference = away.map (ownedEnvelopeEventReference image n.id) := by
    simp [ledger_map, sent, envelope_ref, Function.comp_def]
  have gone' := gone.1
  have new' := new
  unfold ReferenceIncrementsValid at new'
  rw [← roles n node] at gone' new'
  have counts : ∀ x, final.count x = (r.packetReferenceIncrements ++ childPacketReferences image n.id r.children).count x +
      (listBagDifference ((P ++ R) ++ O) r.packetReferenceConsumptions).count x ∧
      r.packetReferenceConsumptions.count x ≤ ((P ++ R) ++ O).count x ∧
      (childPacketReferences image n.id r.children).count x ≤ final.count x := by
    intro x
    have a := splitP.count_eq x
    have b := queueRefs.count_eq x
    have c := kids.count_eq x
    have g := gone'.count_eq x
    have k := new'.count_eq x
    simp only [stateReferenceConsumptions, stateReferenceIncrements, List.count_append, count_listBagDifference, stay] at a b c g k
    simp only [final, queue, stay, away, P, R, O, ledger_append, List.map_append, sentRefs, List.count_append, count_listBagDifference]
    omega
  have heldHere : PacketReferencesHeld r.packetReferenceConsumptions (cpu.machine.packetStore n) :=
    held_of_match (h.held n node) fun x => (counts x).2.1
  have genuineKids : ∀ x ∈ childPacketReferences image n.id r.children, Genuine image x := by
    intro x inside
    obtain ⟨child, _, rfl⟩ := List.mem_map.mp inside
    unfold ownedChildReferenceAtSource
    split <;> simp [Genuine, ownedEventReference, ownedEnvelopeEventReference, (oracle child.payload).1]
  have turned := store_turn (new := r.packetReferenceIncrements ++ childPacketReferences image n.id r.children) (h.coherent n node)
    (h.held n node) (fun x inside => by
      rcases List.mem_append.mp inside with inside | inside
      · exact machineOwnedReferencesFor_oracle image oracle cpu.machine n x inside
      · exact genuine_out oracle (fun v there => (h.out n node v there).2.1) x inside)
    genuineGone (fun x inside => (List.mem_append.mp inside).elim (genuineNew x) (genuineKids x)) heldHere
    (List.perm_iff_count.mpr fun x => (counts x).1.trans List.count_append.symm) onceFinal
  have store' : cpu'.machine.packetStore n =
      acquireAll (r.packetReferenceIncrements ++ childPacketReferences image n.id r.children)
        (releaseAll r.packetReferenceConsumptions (cpu.machine.packetStore n)) := by
    simp [cpu', holdEmittedChildReferences, applyPacketEffects, acquireAll, releaseAll, List.foldl_append]
  rw [← store'] at turned
  have outHere : cpu'.outboxes n.id = cpu.outboxes n.id ++ sent := by simp [cpu']
  have outOther : ∀ t : NodeDescriptor, t.id ≠ n.id → cpu'.outboxes t.id = cpu.outboxes t.id := fun t other => by simp [cpu', other]
  have storeOther : ∀ t : NodeDescriptor, t.id ≠ n.id → cpu'.machine.packetStore t = cpu.machine.packetStore t :=
    fun t other => by simp [cpu', other]
  have roleHere : cpu'.machine.localState n = r.nextState := state'
  have held' : RoundReferencesHeld image cpu' := by
    intro t mem
    by_cases same : t.id = n.id
    · obtain rfl := node_eq_of_unique_ids ids mem node same
      unfold machineOwnedReferencesFor
      rw [outHere, roleHere]
      exact turned.2
    · unfold machineOwnedReferencesFor
      rw [outOther t same, storeOther t same]
      have role : cpu'.machine.localState t = cpu.machine.localState t := (others t mem same).1.trans (roles t mem).symm
      rw [role]
      refine match_perm ((List.Perm.append_right _ ?_).append_right _) (h.held t mem)
      refine .symm ((pendingOwnedReferencesFor_insertEvents image t.id _ stay).trans ?_)
      rw [pendingOwnedReferencesFor_dispatchResidue, pendingOwnedReferencesFor_erase_irrelevant image t.id _ e
        (.inl fun eq => same (eq.symm.trans at'))]
      have none : pendingOwnedReferencesFor image t.id stay = [] := by
        unfold pendingOwnedReferencesFor
        rw [List.filter_eq_nil_iff.mpr, List.map_nil]
        intro child inside
        have := of_decide_eq_true (List.mem_filter.mp inside).2
        simp only [decide_eq_true_eq, not_and]
        exact fun eq => absurd (eq.symm.trans this) same
      rw [none, List.nil_append]
  have taken : LocalRoundStep image step bounds n cpu e cpu' := by
    refine ⟨node, ⟨here, ⟨at', below⟩, fun o other able => least o other able.1 able.2⟩, r, by rw [roles n node]; exact tr, ?_, ?_, ?_,
      turned.1, ?_, rfl, ?_, held', sent, ?_, outHere, fun t _ other => outOther t other, rfl⟩
    · exact fun child inside o other => fresh child inside o other
    · refine ⟨by rw [cursor]; exact sequence, childKeys, by rw [allocated]; exact childFresh, by rw [allocated]; exact allocated', ?_, ?_⟩
      · rw [cursor]; exact cursorHere
      · rw [cursor]; exact cursorOther
    · refine ⟨roleHere, by simp [cpu'], fun t mem other => ⟨(others t mem other).1.trans (roles t mem).symm, storeOther t other⟩,
        ⟨by rw [summary]; exact summary', by rw [packets]; exact packets', by rw [departures]; exact departures',
          by rw [arrivals]; exact arrivals'⟩, ⟨gone', heldHere⟩, new', ?_, ?_⟩
      · rw [roles n node]; exact timers.transfer cancelled.symm
      · rw [roles n node]; exact wire
    · exact held_of_match turned.2 fun x => (counts x).2.2
    · rw [edges]; exact emissions'
    · refine envelopes_built oracle fun child inside => ?_
      have inside' : ownedEnvelopeEventReference image n.id child ∈ final := by
        refine List.mem_append_right _ ?_
        rw [ledger_append, List.map_append, sentRefs]
        exact List.mem_append_right _ (List.mem_map_of_mem inside)
      rw [← turned.2.1 _ inside']
      exact List.count_pos_iff.mpr inside'
  refine ⟨cpu', taken, roundScalarProgress_step image step det ids bounds n cpu cpu' s s' e h.progress taken once wf', held',
    fun t mem => ?_, fun t mem v inside => ?_⟩
  · by_cases same : t.id = n.id
    · obtain rfl := node_eq_of_unique_ids ids mem node same
      exact turned.1
    · rw [storeOther t same]; exact h.coherent t mem
  · by_cases same : t.id = n.id
    · obtain rfl := node_eq_of_unique_ids ids mem node same
      rw [outHere] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact h.out t mem v inside
      · obtain ⟨child, made, rfl⟩ := List.mem_map.mp inside
        obtain ⟨made, other⟩ := List.mem_filter.mp made
        have := far child made (of_decide_eq_true other)
        exact ⟨rfl, rfl, this.1, this.2⟩
    · rw [outOther t same] at inside; exact h.out t mem v inside

/-! ## The exchange -/

private theorem fold_some {α β γ : Type} (take : α → Prop) [DecidablePred take] (part : α → β) (act : β → γ → γ) (items : List α) (start : γ) :
    items.foldl (fun current item => if take item then act (part item) current else current) start =
      ((items.filter fun item => decide (take item)).map part).foldl (fun current one => act one current) start := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih => by_cases yes : take item <;> simp [yes, ih]

/-- The envelopes of one source are those in its outbox. -/
private theorem from_source {nodes : List NodeDescriptor} {out : NodeId → List RemoteEnvelope} (once : (nodes.map NodeDescriptor.id).Nodup)
    (own : ∀ m ∈ nodes, ∀ v ∈ out m.id, v.source = m.id) (node : n ∈ nodes) :
    (nodes.flatMap fun m => out m.id).filter (fun v => decide (v.source = n.id)) = out n.id := by
  have none : ∀ rest : List NodeDescriptor, (∀ m ∈ rest, m ∈ nodes ∧ m.id ≠ n.id) →
      (rest.flatMap fun m => out m.id).filter (fun v => decide (v.source = n.id)) = [] := by
    intro rest other
    refine List.filter_eq_nil_iff.mpr fun v inside => ?_
    obtain ⟨m, mem, inside⟩ := List.mem_flatMap.mp inside
    rw [own m (other m mem).1 v inside, decide_eq_true_eq]
    exact (other m mem).2
  obtain ⟨front, back, rfl⟩ := List.append_of_mem node
  rw [List.map_append, List.map_cons] at once
  obtain ⟨_, behind, apart⟩ := List.nodup_append.mp once
  have front' := none front fun m mem => ⟨by simp [mem], apart _ (List.mem_map_of_mem mem) _ List.mem_cons_self⟩
  have back' := none back fun m mem => ⟨by simp [mem], fun eq => (List.nodup_cons.mp behind).1 (eq ▸ List.mem_map_of_mem mem)⟩
  rw [List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append, front', back', List.nil_append, List.append_nil]
  exact List.filter_eq_self.mpr fun v inside => decide_eq_true (own n (by simp) v inside)

/-- The order of the exchange, on envelopes with distinct keys. -/
private theorem in_order {vs : List RemoteEnvelope} (keys : (vs.map fun v => v.event.key).Nodup) :
    ∃ ordered, vs.Perm ordered ∧ ordered.Pairwise exchangeLT := by
  let le (a b : RemoteEnvelope) : Prop := a.event.target < b.event.target ∨ a.event.target = b.event.target ∧ a.event.key ≤ b.event.key
  have : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  have : Std.Total le := ⟨fun a b => by
    rcases Nat.lt_trichotomy a.event.target b.event.target with lt | eq | gt
    · exact .inl (.inl lt)
    · exact (EventKey.le_total a.event.key b.event.key).imp (fun le => .inr ⟨eq, le⟩) fun le => .inr ⟨eq.symm, le⟩
    · exact .inr (.inl gt)⟩
  have : IsTrans RemoteEnvelope le := ⟨fun a b c ab bc => by
    rcases ab with ab | ⟨ab, k⟩ <;> rcases bc with bc | ⟨bc, l⟩
    · exact .inl (Nat.lt_trans ab bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab ▸ bc)
    · exact .inr ⟨ab.trans bc, EventKey.le_trans k l⟩⟩
  have perm := (List.perm_insertionSort le vs).symm
  refine ⟨_, perm, ((List.pairwise_insertionSort le vs).and (List.pairwise_map.mp ((perm.map _).nodup_iff.mp keys))).imp ?_⟩
  rintro a b ⟨lt | ⟨eq, le⟩, ne⟩
  · exact .inl lt
  · refine .inr ⟨eq, ?_⟩
    rcases EventKey.lt_trichotomy a.event.key b.event.key with lt | same | gt
    · exact lt
    · exact absurd same ne
    · exact absurd (EventKey.le_antisymm le (EventKey.lt_implies_le gt)) ne

/-- **The exchange can be executed**, and it ends in a state from which the next round can start. -/
theorem Shadow.exchange (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) (h : Shadow image bounds cpu s) :
    ∃ finish, CompleteCanonicalExchange image cpu finish ∧ PostExchangeStart image finish := by
  have wf := h.wellFormed
  obtain ⟨ordered, perm, sorted⟩ := in_order h.outKeys
  obtain ⟨_, _, roles, _, packets, _, _, cover, cursor, allocated, _, canonical, _⟩ := h.progress
  have facts : ∀ v ∈ ordered, ∃ n ∈ image.nodes, v ∈ cpu.outboxes n.id := fun v inside => by
    obtain ⟨n, node, inside⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr inside)
    exact ⟨n, node, inside⟩
  have coherent : ∀ v ∈ ordered, v.Coherent image := fun v inside => by
    obtain ⟨n, node, inside⟩ := facts v inside
    exact (h.out n node v inside).2.1
  let events := ordered.map RemoteEnvelope.event
  have keys : (events.map Event.key).Nodup := by
    simpa [events, List.map_map, Function.comp_def] using (perm.map fun v => v.event.key).nodup_iff.mp h.outKeys
  let finish : RoundState S :=
    { machine := { cpu.machine with
        packetStore := fun t => installRemoteEnvelopesFor t.id (ledgerEnvelopes image ordered)
          (consumeRemoteEnvelopesFor t.id (ledgerEnvelopes image ordered) (cpu.machine.packetStore t))
        pending := insertEvents events cpu.machine.pending }
      outboxes := fun _ => []
      cancelled := cpu.cancelled }
  have pending : finish.machine.pending = s.pending := by
    refine canonicalPending_eq_of_mem_iff (canonicalPending_insertEvents _ _ canonical keys fun a ma b mb eq => ?_) wf.1 fun o => ?_
    · have once := h.progress.2.1
      have inA : a ∈ (flattenedOutboxes image cpu).map RemoteEnvelope.event := (perm.map _).mem_iff.mpr ma
      have same := event_eq_of_canonical_key_eq s.pending wf.1 ((cover a).mpr (List.mem_append_right _ inA))
        ((cover b).mpr (List.mem_append_left _ mb)) eq
      exact (List.nodup_append.mp once).2.2 b mb a inA same.symm
    · rw [cover o]
      refine (mem_insertEvents_iff o _ _).trans (or_comm.trans (Iff.trans ?_ List.mem_append.symm))
      exact or_congr_right (perm.map _).mem_iff.symm
  have stores : ∀ n ∈ image.nodes, DescriptorStoreCoherent image (finish.machine.packetStore n) ∧
      OwnedReferencesMatchStore (machineOwnedReferencesFor image finish.machine n) (finish.machine.packetStore n) ∧
      PacketReferencesHeld (((ledgerEnvelopes image ordered).filter fun v => v.source = n.id).map ownedEnvelopeReference) (cpu.machine.packetStore n) := by
    intro n node
    let sent := ((ledgerEnvelopes image ordered).filter fun v => decide (v.source = n.id)).map ownedEnvelopeReference
    let got := ((ledgerEnvelopes image ordered).filter fun v => decide (v.event.target = n.id)).map
      fun v => ({ descriptor := v.packet.identity, owner := .pendingEvent v.event.key } : OwnedPacketReference)
    have sent' : sent.Perm ((ledgerEnvelopes image (cpu.outboxes n.id)).map ownedEnvelopeReference) := by
      have p := perm.symm.filter fun v => decide (v.source = n.id)
      unfold flattenedOutboxes at p
      rw [from_source ids (fun m mem v inside => (h.out m mem v inside).1) node] at p
      simpa only [sent, ledger_map, List.filter_map, Function.comp_def, ledger_source] using
        (p.map (RemoteEnvelope.forLedger image)).map ownedEnvelopeReference
    have got' : got = pendingOwnedReferencesFor image n.id events := by
      have : ∀ vs : List RemoteEnvelope, (∀ v ∈ vs, v.Coherent image ∧ v.event.kind ≠ .retransmissionTimeout) →
          ((ledgerEnvelopes image vs).filter fun v => decide (v.event.target = n.id)).map
            (fun v => ({ descriptor := v.packet.identity, owner := .pendingEvent v.event.key } : OwnedPacketReference)) =
          pendingOwnedReferencesFor image n.id (vs.map RemoteEnvelope.event) := by
        intro vs all
        induction vs with
        | nil => simp [ledger_map, pendingOwnedReferencesFor]
        | cons v rest ih =>
          have ih := ih fun o mem => all o (List.mem_cons_of_mem _ mem)
          obtain ⟨same, packet⟩ := all v List.mem_cons_self
          unfold pendingOwnedReferencesFor at ih ⊢
          by_cases here : v.event.target = n.id <;>
            simp [ledger_map, here, packet, ledger_packet same, ownedEventReference] at ih ⊢ <;> exact ih
      refine this ordered fun v inside => ⟨coherent v inside, ?_⟩
      obtain ⟨m, node, inside⟩ := facts v inside
      exact (h.out m node v inside).2.2.2
    have genuineSent := genuine_out oracle (fun v there => (h.out n node v there).2.1)
    have heldSent : PacketReferencesHeld sent (cpu.machine.packetStore n) := held_of_match (h.held n node) fun x => by
      rw [sent'.count_eq, List.count_append]; omega
    have role : finish.machine.localState n = s.localState n := roles n node
    have turned := store_turn (gone := sent) (new := got) (final := machineOwnedReferencesFor image finish.machine n) (h.coherent n node)
      (h.held n node) (fun x inside => (List.mem_append.mp inside).elim (machineOwnedReferencesFor_oracle image oracle cpu.machine n x) (genuineSent x))
      (fun x inside => genuineSent x (sent'.mem_iff.mp inside)) (fun x inside => by
        rw [got'] at inside
        obtain ⟨o, _, rfl⟩ := List.mem_map.mp inside
        simp [Genuine, ownedEventReference, (oracle o.payload).1]) heldSent
      (List.perm_iff_count.mpr fun x => by
        have a := (pendingOwnedReferencesFor_insertEvents image n.id cpu.machine.pending events).count_eq x
        have b := sent'.count_eq x
        rw [← got'] at a
        rw [List.count_append, count_listBagDifference, List.count_append, b]
        have c : (machineOwnedReferencesFor image finish.machine n).count x =
            (pendingOwnedReferencesFor image n.id (insertEvents events cpu.machine.pending)).count x +
              (ownedRoleStateReferences image n (cpu.machine.localState n)).count x := List.count_append
        have e : (machineOwnedReferencesFor image cpu.machine n).count x = (pendingOwnedReferencesFor image n.id cpu.machine.pending).count x +
              (ownedRoleStateReferences image n (cpu.machine.localState n)).count x := List.count_append
        rw [List.count_append] at a
        omega)
      (by
        have := machineOwnedReferencesFor_nodup image s wf n node oracle
        unfold machineOwnedReferencesFor at this ⊢
        rwa [pending, role])
    have store : finish.machine.packetStore n = acquireAll got (releaseAll sent (cpu.machine.packetStore n)) := by
      simp only [finish, installRemoteEnvelopesFor, consumeRemoteEnvelopesFor]
      rw [fold_some (fun v : RemoteEnvelope => v.event.target = n.id)
          (fun v => ({ descriptor := v.packet.identity, owner := .pendingEvent v.event.key } : OwnedPacketReference)) acquireOwnedReference,
        fold_some (fun v : RemoteEnvelope => v.source = n.id) ownedEnvelopeReference releaseOwnedReference]
    rw [store]
    exact ⟨turned.1, turned.2, heldSent⟩
  have formed : MachineWellFormed image finish.machine := by
    refine ⟨by rw [pending]; exact wf.1, ?_, ?_, ?_, fun n node => (stores n node).1, fun n node => (stores n node).2.1, ?_⟩
    · show cpu.machine.allocatedKeys.Nodup
      rw [allocated]; exact wf.2.1
    · show ∀ key ∈ cpu.machine.allocatedKeys, key.originSeq < cpu.machine.nextOriginSeq key.originNode ∧ _
      rw [allocated, cursor]; exact wf.2.2.1
    · rw [pending]
      show ∀ o ∈ s.pending, o.key ∈ cpu.machine.allocatedKeys ∧ _
      rw [allocated]; exact wf.2.2.2.1
    · show ObservedListCoherent image cpu.machine.observedPackets
      rw [packets]; exact wf.2.2.2.2.2.2
  have empty : AllOutboxesEmpty image finish := fun _ _ => rfl
  have held : RoundReferencesHeld image finish := fun n node => by
    simpa [finish, ledger_map] using (stores n node).2.1
  exact ⟨finish, ⟨ordered, perm, sorted, coherent, fun n node => (stores n node).2.2, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    held, empty⟩, empty, formed, held⟩

end DispatchProof
