import Proof.Dispatch.Host

/-! Local facts about copies. A service that starts upstream of a cut
uses the intact descriptor, even if its completion runs after the cut.
A later service of the same attempt uses the header. -/

namespace DispatchProof

open DaysExecutor EventProof ServiceProof
open Aeneas.Std (U64)

variable {S : StateFamily} {image : SimulationImage S} {n : NodeDescriptor}
  {e : Event} {before : RoleState S n.kind} {r : TransitionResult S n.kind}

theorem copy_id {p : Nat} (id : (image.packetIdentity p).id = p) (node : NodeId) :
    (image.copyAt node p).id = p := by
  unfold SimulationImage.copyAt
  split
  · exact id
  · split <;> exact id

theorem wire_id (id : (image.packetIdentity e.payload).id = e.payload) :
    (image.wirePacket e).id = e.payload :=
  copy_id id _

theorem uncut_copy {p : Nat} (none : image.cut p = Option.none) (node : NodeId) :
    image.copyAt node p = image.packetIdentity p := by
  unfold SimulationImage.copyAt
  split <;> simp [SimulationImage.headerAt, none]

theorem observed_wire (id : (image.packetIdentity e.payload).id = e.payload)
    (kind : e.kind = .remoteArrival ∨ e.kind = .txComplete) (bit : Bool) :
    ObservationAt image e ((image.wirePacket e).toDescriptor bit) := by
  simp only [ObservationAt, PacketIdentity.identity_toDescriptor, PacketIdentity.id_toDescriptor,
    wire_id id]
  split
  · exact uncut_copy (by assumption) _
  · simp [kind]

theorem snapshot_quiet (quiet : e.kind ≠ .txReady) :
    serviceSnapshot image n e before r = before := by
  unfold serviceSnapshot
  split
  · split
    · split
      · rename_i h
        exact absurd h.1.2.2.2.2.1 quiet
      · rfl
    · rfl
  · rfl

theorem snapshot_unchanged (noGain : ∀ p ∈ r.nextState.marked, p ∈ before.marked) :
    serviceSnapshot image n e before r = before := by
  unfold serviceSnapshot
  split
  · split
    · split
      · rename_i h
        exact absurd (noGain _ h.2.2) h.2.1
      · rfl
    · rfl
  · rfl

theorem no_arrival (quiet : e.kind ≠ .remoteArrival) (none : r.arrivals = []) :
    TrimArrivalValid image n e before r := by
  simp [TrimArrivalValid, none, quiet]

/-- Position of a service with respect to this attempt's single cut. -/
def ServiceOrder (image : SimulationImage S) (n : NodeDescriptor) (e : Event) (p : PayloadId) : Prop :=
  match image.cut p with
  | none => True
  | some cut =>
    if image.headerAt n.id p then
      n.kind = .switch ∧ match cut with
        | .imported => True
        | .arrival _ key _ => key < e.key
    else
      match cut with
      | .imported => False
      | .arrival _ key _ => e.key < key

theorem ServiceOrder.committed {p : PayloadId} (order : ServiceOrder image n e p)
    (start : image.cut p ≠ none → n.kind = .switch → StartsService image n e before r p) :
    CommittedCopyValid image n e before r p := by
  unfold ServiceOrder at order
  unfold CommittedCopyValid
  cases cut : image.cut p with
  | none => trivial
  | some c =>
    simp only [cut] at order
    dsimp only
    split
    · exact start (by simp [cut]) (by assumption)
    · rename_i host
      split at order
      · exact absurd order.1 host
      · exact ⟨by simpa using (by assumption : ¬image.headerAt n.id p = true), order⟩

theorem ServiceOrder.sent {child : Event} (order : ServiceOrder image n e child.payload)
    (origin : child.key.originNode = n.id)
    (kind : child.kind = .remoteArrival ∨ child.kind = .txComplete)
    (start : image.cut child.payload ≠ none → n.kind = .switch →
      StartsService image n e before r child.payload) :
    SentCopyValid image n e before r child := by
  unfold ServiceOrder at order
  unfold SentCopyValid
  cases cut : image.cut child.payload with
  | none => trivial
  | some c =>
    simp only [cut] at order
    refine ⟨origin, ?_⟩
    split
    · rename_i header
      rw [ite_eq_left header] at order
      exact ⟨order.1, start (by simp [cut]) order.1, kind, order.2⟩
    · rename_i plain
      rwa [ite_eq_right plain] at order

/-- A pending wake references a queue at its own LP when its token
is a header. The token need not be selected. -/
def WakeOrder (image : SimulationImage S) (q : List Nat) (w : Event) : Prop :=
  EventCopyValid image w ∧ (image.headerAt w.key.originNode w.payload = true → w.payload ∈ q)

theorem WakeOrder.intact {w : Event} {q : List Nat} (wake : w.kind = .txReady)
    (plain : image.headerAt w.key.originNode w.payload = false) : WakeOrder image q w := by
  refine ⟨?_, by simp [plain]⟩
  unfold EventCopyValid
  split <;> simp [wake, plain]

theorem WakeOrder.child {w : Event} (h : WakeOrder image r.nextState.serviceQueue w)
    (wake : w.kind = .txReady) (source : w.key.originNode = n.id) (target : w.target = n.id) :
    ChildCopyValid image n e before r w :=
  ⟨h.1, by simp [Event.carriesWire, wake], fun _ marked => ⟨source, target, h.2 marked⟩⟩

theorem service_copies {s : Service} {d a next : U64}
    (order : ServiceOrder image n e s.payload.val)
    (owner : n.id = s.parent.target.val)
    (start : image.cut s.payload.val ≠ none → n.kind = .switch →
      StartsService image n e before r s.payload.val)
    (valid : ∀ child ∈ (servicePair s d a next).map Recorded.wire, EventCopyValid image child) :
    ∀ child ∈ (servicePair s d a next).map Recorded.wire, ChildCopyValid image n e before r child := by
  intro child mem
  refine ⟨valid child mem, fun _ => ?_, ?_⟩
  · rcases List.mem_cons.mp mem with rfl | tail
    · exact ServiceOrder.sent order owner.symm (.inr rfl) start
    · obtain rfl := List.mem_singleton.mp tail
      exact ServiceOrder.sent order owner.symm (.inl rfl) start
  · rcases List.mem_cons.mp mem with rfl | tail
    · intro h; cases h
    · obtain rfl := List.mem_singleton.mp tail
      intro h; cases h

end DispatchProof
