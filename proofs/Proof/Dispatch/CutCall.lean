import Proof.Dispatch.BeforeCut

/-! The arm knows its own call and the already proved prefix. To
justify a new header it need only show the local change of the store,
the queue, and the original kind. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {S : StateFamily} {image : SimulationImage S} {course : Course}
  {source : Nat → Option CutSource} {s : MachineState S} {n : NodeDescriptor}
  {e : Event} {r : TransitionResult S n.kind} {p : Nat} {out : List Event}
  {x y known held : Nat → Prop}

structure CutCall (image : SimulationImage S) (course : Course) (source : Nat → Option CutSource)
    (s : MachineState S) (n : NodeDescriptor) (e : Event) (out : List Event) (x y known : Nat → Prop) : Prop where
  map : CutMap image course source
  state : CutState image s x
  flight : InFlight image s
  pending : e ∈ s.pending
  owner : n.id = e.target
  stored : Arrives e → known e.payload
  queued : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue, known p
  serves : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).committedService,
    ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.target = m.id ∧ b.payload = p
  before : ∀ p, known p → ¬x p → ¬y p → BeforeCut image e out p
  first : OnCourse image course s → n.kind = .switch → e.kind = .remoteArrival →
    (image.packetIdentity e.payload).kind = .data → image.trimming ≠ none → ¬x e.payload → y e.payload →
    image.cut e.payload = some (.arrival n.id e.key (CutMap.suffix image course e.payload n.id))
  later : OnCourse image course s → n.kind = .switch → e.kind = .remoteArrival →
    image.headerAt e.key.originNode e.payload = true → image.headerAt n.id e.payload = true

namespace CutCall

variable (call : CutCall image course source s n e out x y known)
include call

theorem valid (real : e.kind ≠ .retransmissionTimeout) : EventCopyValid image e :=
  call.state.valid e call.pending real

theorem intact (remote : e.kind = .remoteArrival) (whole : ¬x e.payload) :
    image.wirePacket e = image.packetIdentity e.payload :=
  whole_copy (Bool.eq_false_iff.mpr (mt (call.state.flying e call.pending (.inl remote)).mp whole))

theorem header (remote : e.kind = .remoteArrival) (seen : x e.payload) :
    (image.wirePacket e).kind = .roceTrimmed :=
  header_copy ((call.state.flying e call.pending (.inl remote)).mpr seen)

theorem shortened (on : OnCourse image course s) (member : n ∈ image.nodes)
    (sw : n.kind = .switch) (remote : e.kind = .remoteArrival)
    (data : (image.packetIdentity e.payload).kind = .data) (enabled : image.trimming ≠ none)
    (whole : ¬x e.payload) (seen : y e.payload) (waits : e.payload ∈ r.nextState.serviceQueue)
    (copies : r.nextState.wireCopies.Nodup) : CutsHere image n e (s.localState n) r := by
  have actual := call.first on sw remote data enabled whole seen
  refine ⟨sw, call.owner.symm, remote, fun holds =>
    ((on.flying _ call.pending (.inl remote)).2 _ member holds).ne call.owner,
    waits, List.disjoint_of_nodup_append copies waits, by rw [call.intact remote whole, data], ?_⟩
  cases ht : image.trimming with
  | none => contradiction
  | some t =>
    simp only [SimulationImage.cut, ht, Option.bind_some] at actual
    simp [actual]

theorem change (on : OnCourse image course s) (member : n ∈ image.nodes)
    (copies : r.nextState.wireCopies.Nodup)
    (kept : ∀ p, x p → held p → y p)
    (new : ∀ p, y p → x p ∨ p = e.payload ∧ n.kind = .switch ∧ e.kind = .remoteArrival ∧
      (image.packetIdentity p).kind = .data ∧ image.trimming ≠ none ∧ p ∈ r.nextState.serviceQueue) :
    CutChange image n e (s.localState n) r x y held := by
  refine ⟨kept, ?_, ?_⟩
  · intro p seen
    by_cases old : x p
    · exact .inl old
    obtain ⟨rfl, sw, remote, data, enabled, waiting⟩ := (new p seen).resolve_left old
    exact .inr ⟨rfl, call.shortened on member sw remote data enabled old seen waiting copies⟩
  · intro cut
    have remote := cut.2.2.1
    have whole : ¬ x e.payload := fun seen => by
      have wrong := call.header remote seen
      rw [cut.2.2.2.2.2.2.1] at wrong
      cases wrong
    exact Classical.byContradiction fun uncut =>
      (call.before _ (call.stored (.inl remote)) whole uncut).no_cut cut

end CutCall
end DispatchProof
