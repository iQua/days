import Proof.Dispatch.Original
import Proof.Dispatch.Egress

/-! # The packet still on the wire

The queued packet and its upstream transmission share a store entry.
When the queue has shortened that packet, only one completion can need
the old length. It runs before any further service can begin. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {S : StateFamily} {image : SimulationImage S} {s : MachineState S}
  {n : NodeDescriptor} {a b : Event} {r : TransitionResult S n.kind}
  {x y : Rust} {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- The last transmitter at a simultaneous cut. -/
structure Outstanding (s : MachineState S) (p : Nat) : Prop where
  pending : ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.payload = p ∧
    (∀ c ∈ s.pending, c.kind = .txComplete → c.payload = p → c = b) ∧
    ∀ t ∈ s.pending, b.key.timeNs ≤ t.key.timeNs

theorem Outstanding.step (held : Outstanding s p) (canonical : CanonicalPending s.pending)
    (live : a ∈ s.pending) (other : ¬(a.kind = .txComplete ∧ a.payload = p))
    (late : ∀ c ∈ r.children, a.key.timeNs ≤ c.key.timeNs)
    (fresh : ∀ c ∈ r.children, c.kind = .txComplete → c.payload ≠ p) :
    Outstanding (materializeScalarResult image n a r s) p := by
  obtain ⟨b, mem, done, id, alone, first⟩ := held.pending
  have ne : b ≠ a := by rintro rfl; exact other ⟨done, id⟩
  have after := @pending_after _ image s n a r canonical
  refine ⟨b, non_timer_stays mem ne (by rw [done]; decide), done, id, ?_, ?_⟩
  · intro c inside kind same
    rcases after c inside with child | ⟨old, _⟩
    · exact absurd same (fresh c child kind)
    · exact alone c old kind same
  · intro c inside
    rcases after c inside with child | ⟨old, _⟩
    · exact (first a live).trans (late c child)
    · exact first c old

def copyOf (p : Nat) (d : RustTime.image.PacketDescriptor) : PacketIdentity :=
  ⟨p, (factsOf d).flow.val, (factsOf d).size.val, (factsOf d).kind⟩

/-- The slot reads the copy at service. Imported headers have a switch
owner, as do the header copies downstream of an arrival cut. -/
structure SavedCopies (image : SimulationImage S) (x : Rust) (s : MachineState S) : Prop where
  single : ∀ p e, packets x p = some e → saved x.packets p ≠ 0#u32 →
    e.resident.transmitters = 1 ∧ (∃ h, e.descriptor.kind = .RoceTrimmed h) ∧ Outstanding s p
  serving : ∀ b ∈ s.pending, b.kind = .txComplete → ∀ e, packets x b.payload = some e →
    image.wirePacket b = copyOf b.payload (transmitted x b.payload e.descriptor)
  origin : ∀ b ∈ s.pending, b.kind = .txComplete → image.headerAt b.key.originNode b.payload = true →
    HasRole image b.key.originNode .switch
  header : ∀ p e, packets x p = some e → (factsOf e.descriptor).kind = .roceTrimmed →
    ∀ t, image.trimming = some t → (image.packetIdentity p).header t.sizeBytes = copyOf p e.descriptor

/-- An arriving or queued copy has the stored length. The upstream
completion, if still present, uses the separate snapshot above. -/
theorem SavedCopies.physical (copies : SavedCopies image x s) {i : Nat} {net : RustTime.image.SimulationImage}
    (stored : packets x p = some e) (form : image.headerAt i p = true ↔ IsHeader x p)
    (identity : image.packetIdentity p = let t := (factsOf e.descriptor).original net
      ⟨p, t.flow.val, t.size.val, t.kind⟩) : image.copyAt i p = copyOf p e.descriptor := by
  cases marked : image.headerAt i p with
  | false =>
    have plain : (factsOf e.descriptor).kind ≠ .roceTrimmed := fun h => by
      have := form.mpr ⟨e, stored, h⟩
      rw [marked] at this; cases this
    rw [whole_copy marked, identity, Facts.intact plain]
    rfl
  | true =>
    obtain ⟨_, atP, kind⟩ := form.mp marked
    obtain rfl := Option.some.inj (atP.symm.trans stored)
    unfold SimulationImage.copyAt
    cases setting : image.trimming with
    | none => simp [SimulationImage.headerAt, SimulationImage.cut, setting] at marked
    | some t =>
      simp only [marked, ite_true]
      exact copies.header _ _ stored kind t setting

theorem transmitted_zero (empty : saved x.packets p = 0#u32) (d : RustTime.image.PacketDescriptor) :
    transmitted x p d = d := by
  unfold transmitted
  cases h : StoreProof.storeView x.packets p with
  | none => rfl
  | some v => exact StoreProof.sent_plain v (by simpa [saved, h] using empty) d

theorem active_zero (empty : saved x.packets p = 0#u32) :
    active x p e = (resident e).seen := by
  rw [active, transmitted_zero empty]

theorem transmitted_same (eq : StoreProof.storeView y.packets p = StoreProof.storeView x.packets p)
    (d : RustTime.image.PacketDescriptor) : transmitted y p d = transmitted x p d := by
  rw [transmitted, transmitted, eq]

theorem active_same (eq : StoreProof.storeView y.packets p = StoreProof.storeView x.packets p) :
    (packets y p).map (active y p) = (packets x p).map (active x p) := by
  have agree : active y p = active x p := by
    funext v
    simp only [active, transmitted, eq]
  simp only [packets, StoreProof.specOf, agree, eq]

theorem SavedCopies.cleared (copies : SavedCopies image x s) (raw : FinishedAt x.packets y.packets p) :
    saved y.packets p = 0#u32 := by
  rcases raw.here with gone | ⟨v, z, old, now⟩
  · simp [saved, gone]
  by_cases empty : v.before_trim = 0#u32
  · simp only [saved, now, Option.map_some, Option.getD_some, StoreProof.finished]
    split <;> simp [empty]
  have stored : packets x p = some (StoreProof.entryOf v) := by simp [packets, StoreProof.specOf, old]
  obtain ⟨h, kind⟩ := (copies.single p _ stored (by simpa [saved, old] using empty)).2.1
  change v.descriptor.kind = _ at kind
  simp [saved, now, StoreProof.finished, kind]

theorem SavedCopies.no_other (copies : SavedCopies image x s)
    (live : a ∈ s.pending) (done : a.kind = .txComplete)
    (mem : b ∈ s.pending) (complete : b.kind = .txComplete)
    (eq : b.payload = a.payload) (other : b ≠ a)
    (stored : packets x a.payload = some e) : saved x.packets a.payload = 0#u32 := by
  by_contra nz
  obtain ⟨_, _, _, _, unique, _⟩ := (copies.single _ _ stored nz).2.2.pending
  exact other ((unique b mem complete eq).trans (unique a live done rfl).symm)

theorem SavedCopies.finish (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending)
    (live : a ∈ s.pending) (done : a.kind = .txComplete)
    (children : ∀ c ∈ r.children, c.kind = .txReady ∧ c.key.timeNs = a.key.timeNs)
    (raw : FinishedAt x.packets y.packets a.payload) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have old : ∀ b ∈ (materializeScalarResult image n a r s).pending, b.kind = .txComplete →
      b ∈ s.pending ∧ b ≠ a := by
    intro b inside kind
    rcases pending_after canonical b inside with child | kept
    · rw [(children b child).1] at kind; cases kind
    · exact kept
  refine ⟨fun p e now nz => ?_, fun b inside kind e now => ?_,
    fun b inside kind => copies.origin b (old b inside kind).1 kind, ?_⟩
  · have ne : p ≠ a.payload := by rintro rfl; exact nz (copies.cleared raw)
    have eq := raw.other p ne
    simp only [packets, StoreProof.specOf, saved, eq] at now nz
    obtain ⟨one, trimmed, held⟩ := copies.single p e now nz
    refine ⟨one, trimmed, held.step canonical live (fun h => ne h.2.symm)
      (fun c mem => (children c mem).2.ge) ?_⟩
    intro c mem complete
    rw [(children c mem).1] at complete; cases complete
  · obtain ⟨mem, ne⟩ := old b inside kind
    by_cases same : b.payload = a.payload
    · rw [same] at now ⊢
      rcases raw.here with gone | ⟨v, z, was, left⟩
      · simp [packets, StoreProof.specOf, gone] at now
      simp only [packets, StoreProof.specOf, left, Option.map_some, Option.some.injEq] at now
      subst e
      have stored : packets x a.payload = some (StoreProof.entryOf v) := by
        simp [packets, StoreProof.specOf, was]
      have zero := copies.no_other live done mem kind same ne stored
      have before := copies.serving b mem kind _ (show packets x b.payload = _ by rw [same]; exact stored)
      rw [same, transmitted_zero zero] at before
      rw [transmitted_zero (copies.cleared raw)]
      exact before
    · have eq := raw.other b.payload same
      simp only [packets, StoreProof.specOf, eq] at now
      rw [transmitted_same eq]
      exact copies.serving b mem kind e now
  · intro p e now
    by_cases same : p = a.payload
    · subst p
      rcases raw.here with gone | ⟨v, z, was, left⟩
      · simp [packets, StoreProof.specOf, gone] at now
      simp only [packets, StoreProof.specOf, left, Option.map_some, Option.some.injEq] at now
      subst e
      exact copies.header _ (StoreProof.entryOf v) (by simp [packets, StoreProof.specOf, was])
    · simp only [packets, StoreProof.specOf, raw.other p same] at now
      exact copies.header p e now

theorem queued_wake {header : Nat → Prop} {w : Event}
    (state : CutState image s header) (mem : n ∈ image.nodes)
    (live : a ∈ s.pending) (later : a.key < w.key)
    (wake : w.kind = .txReady) (source : w.key.originNode = n.id)
    (queued : w.payload ∈ (s.localState n).serviceQueue) :
    WakeOrder image (s.localState n).serviceQueue w := by
  cases atPort : image.headerAt w.key.originNode w.payload with
  | false => exact .intact wake atPort
  | true =>
    have seen := (state.queued _ mem _ queued).mp (source ▸ atPort)
    refine ⟨?_, fun _ => queued⟩
    unfold EventCopyValid
    cases atCut : image.cut w.payload with
    | none => trivial
    | some cut =>
      cases cut with
      | imported => exact .inl wake
      | arrival port key rest =>
        simp only [atPort, ite_true]
        exact ⟨EventKey.lt_trans ((state.active _ seen).2 _ _ _ atCut _ live) later, .inl wake⟩

theorem SavedCopies.completionOrder {course : Course} {source : Nat → Option CutSource}
    {header next known : Nat → Prop} {out : List Event} {a : Raw} {mark reserve : Bool}
    {seq token : U64} (copies : SavedCopies image x s) (ids : UniqueNodeIds image)
    (call : CutCall image course source s n (wire a mark) out header next known)
    (mem : n ∈ image.nodes) (done : (wire a mark).kind = .txComplete)
    (phase : a.key.phase.val = 1)
    (names : reserve = true → token.val ∈ (s.localState n).serviceQueue ∨
      n.kind = .host ∧ token = a.payload) :
    Egress.CompletionOrder image n a mark (s.localState n).serviceQueue seq reserve token := by
  have origin := call.flight.localOrigin _ call.pending done
  have fromHere : (wire a mark).key.originNode = n.id := origin.trans call.owner.symm
  refine ⟨call.valid (by rw [done]; decide), fun _ => fromHere, fun send => ?_⟩
  rcases names send with waits | ⟨host, rfl⟩
  · refine queued_wake call.state mem call.pending ?_ rfl call.owner.symm waits
    exact .inr ⟨rfl, .inl (show a.key.phase.val < 2 by omega)⟩
  · refine WakeOrder.intact rfl (Bool.eq_false_iff.mpr fun marked => ?_)
    change image.headerAt a.target.val a.payload.val = true at marked
    obtain ⟨m, member, home, sw⟩ := copies.origin _ call.pending done (by rw [origin]; exact marked)
    have eq := List.inj_on_of_nodup_map ids member mem (home.trans fromHere)
    subst m
    rw [host] at sw
    cases sw

/-- No new service can run while a saved upstream length is live. -/
theorem SavedCopies.ready {stop : Nat} {cut : Option Nat} (copies : SavedCopies image x s)
    (sound : Sound image s) (least : IsLeastEligible (FelSpec.Eligible stop cut) a s.pending)
    (ready : a.kind = .txReady) (p : Nat) : saved x.packets p = 0#u32 := by
  by_contra nz
  cases was : StoreProof.storeView x.packets p with
  | none => simp [saved, was] at nz
  | some v =>
    have stored : packets x p = some (StoreProof.entryOf v) := by simp [packets, StoreProof.specOf, was]
    obtain ⟨b, mem, done, _, _, first⟩ := (copies.single p _ stored nz).2.2.pending
    have le := first a least.1
    have order := least.2.2 b mem (due_before least.2.1 le)
    have early : b.key.phase = 1 := by rw [sound.phases b mem, done]; rfl
    have late : a.key.phase = 2 := by rw [sound.phases a least.1, ready]; rfl
    rcases order with lt | ⟨_, lt | ⟨eq, _⟩⟩ <;> omega

/-- A transition with no service, completion or packet write preserves
the pending snapshots, even if it cancels timers. -/
theorem SavedCopies.idle (copies : SavedCopies image x s) (canonical : CanonicalPending s.pending)
    (live : a ∈ s.pending) (idle : a.kind ≠ .txComplete)
    (late : ∀ c ∈ r.children, a.key.timeNs ≤ c.key.timeNs)
    (quiet : ∀ c ∈ r.children, c.kind ≠ .txComplete)
    (stored : y.packets = x.packets) :
    SavedCopies image y (materializeScalarResult image n a r s) := by
  have old : ∀ b ∈ (materializeScalarResult image n a r s).pending,
      b.kind = .txComplete → b ∈ s.pending := by
    intro b mem kind
    rcases pending_after canonical b mem with child | prev
    · exact absurd kind (quiet b child)
    · exact prev.1
  have table : packets y = packets x := by simp only [packets, stored]
  refine ⟨?_, ?_, fun b mem kind => copies.origin b (old b mem kind) kind,
    fun p e atP => copies.header p e (table ▸ atP)⟩
  · intro p e held nz
    obtain ⟨one, header, flight⟩ := copies.single p e (table ▸ held) (stored ▸ nz)
    exact ⟨one, header, flight.step canonical live (fun h => idle h.1) late
      (fun c mem done => absurd done (quiet c mem))⟩
  · intro b mem kind e held
    rw [transmitted_same (x := x) (by rw [stored])]
    exact copies.serving b (old b mem kind) kind e (table ▸ held)

end DispatchProof.SwitchArm
