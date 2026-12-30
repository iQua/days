import Proof.Dispatch.CutCall

/-! # The copy a switch receives

There are three cases. Intact traffic can only queue before any future
cut. A new cut changes the copy at this port. An incoming header stays
a header, whether it is queued again or dropped. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily} {image : SimulationImage S} {n : NodeDescriptor}
  {s : MachineState S} {e : Event} {before : RoleState S n.kind}
  {r : TransitionResult S n.kind} {cut : Bool}

structure ArrivalCopy (image : SimulationImage S) (n : NodeDescriptor) (e : Event)
    (before : RoleState S n.kind) (r : TransitionResult S n.kind) (cut : Bool) : Prop where
  parent : EventCopyValid image e
  here : cut = true ↔ CutsHere image n e before r
  atPort : image.headerAt n.id e.payload = true ↔
    (image.wirePacket e).kind = .roceTrimmed ∨ cut = true
  slot : e.payload ∈ r.nextState.serviceQueue → NewCopyValid image n e before r e.payload

private theorem header_slot (sw : n.kind = .switch) (owner : n.id = e.target)
    (remote : e.kind = .remoteArrival) (copies : r.nextState.wireCopies.Nodup)
    (header : image.headerAt n.id e.payload = true)
    (form : (image.wirePacket e).kind = .roceTrimmed ∨ CutsHere image n e before r)
    (waits : e.payload ∈ r.nextState.serviceQueue) : NewCopyValid image n e before r e.payload := by
  unfold NewCopyValid
  cases image.cut e.payload with
  | none => trivial
  | some c =>
    simp only [header, ite_true]
    exact ⟨sw, owner.symm, remote, trivial, waits, List.disjoint_of_nodup_append copies waits, form⟩

theorem CutCall.arrival {course : Course} {source : Nat → Option CutSource}
    {out : List Event} {x y known : Nat → Prop}
    (call : CutCall image course source s n e out x y known) (on : OnCourse image course s)
    (mem : n ∈ image.nodes) (sw : n.kind = .switch) (remote : e.kind = .remoteArrival)
    (copies : r.nextState.wireCopies.Nodup) (original : (image.packetIdentity e.payload).kind ≠ .roceTrimmed)
    (changed : cut = true ↔ ¬x e.payload ∧ y e.payload)
    (shortened : cut = true → (image.packetIdentity e.payload).kind = .data ∧
      image.trimming ≠ none ∧ e.payload ∈ r.nextState.serviceQueue) :
    ArrivalCopy image n e (s.localState n) r cut := by
  have valid := call.valid (by rw [remote]; decide)
  by_cases old : x e.payload
  · have header := call.header remote old
    have atPort := call.later on sw remote ((call.state.flying _ call.pending (.inl remote)).mpr old)
    have no : cut ≠ true := fun h => (changed.mp h).1 old
    refine ⟨valid, ⟨fun h => absurd h no, fun h => ?_⟩, by simp [atPort, header],
      header_slot sw call.owner remote copies atPort (.inl header)⟩
    have data := h.2.2.2.2.2.2.1
    rw [header] at data; cases data
  have whole := call.intact remote old
  by_cases new : y e.payload
  · have yes := changed.mpr ⟨old, new⟩
    obtain ⟨data, enabled, waiting⟩ := shortened yes
    have here := call.shortened on mem sw remote data enabled old new waiting copies
    obtain ⟨rest, site⟩ := cut_here_key here
    have atPort : image.headerAt n.id e.payload = true := by simp [SimulationImage.headerAt, site]
    exact ⟨valid, iff_of_true yes here, by simp [yes, atPort],
      header_slot sw call.owner remote copies atPort (.inr here)⟩
  have no : cut ≠ true := fun h => new (changed.mp h).2
  have first := call.before _ (call.stored (.inl remote)) old new
  have plain : image.headerAt n.id e.payload = false := call.owner.symm ▸ first.arrival remote rfl
  refine ⟨valid, iff_of_false no first.no_cut,
    by simp [plain, whole, original, no], fun _ => ?_⟩
  by_cases has : image.cut e.payload = none
  · simp [NewCopyValid, has]
  · exact first.enqueued plain (fun _ _ => by rw [whole, call.map.data has])

/-- **The order of a wake that an arrival sends.** It names a packet of the queue after the call. -/
theorem CutCall.arrival_wake {course : Course} {source : Nat → Option CutSource}
    {out : List Event} {x y known : Nat → Prop} {w : Event} {q : List Nat}
    (call : CutCall image course source s n e out x y known) (on : OnCourse image course s)
    (mem : n ∈ image.nodes) (sw : n.kind = .switch) (remote : e.kind = .remoteArrival)
    (shortened : ¬x e.payload → y e.payload → (image.packetIdentity e.payload).kind = .data ∧ image.trimming ≠ none)
    (later : e.key < w.key) (wake : w.kind = .txReady) (origin : w.key.originNode = n.id)
    (names : (w.payload ∈ (s.localState n).serviceQueue ∨ w.payload = e.payload) ∧ w.payload ∈ q ∨
      (image.packetIdentity w.payload).kind ≠ .data) : WakeOrder image q w := by
  cases atPort : image.headerAt w.key.originNode w.payload with
  | false => exact .intact wake atPort
  | true =>
    have has : image.cut w.payload ≠ none := fun none' => by simp [SimulationImage.headerAt, none'] at atPort
    obtain ⟨which, there⟩ := names.resolve_right fun other => other (call.map.data has)
    refine ⟨?_, fun _ => there⟩
    have old : x w.payload → EventCopyValid image w := fun seen => by
      unfold EventCopyValid
      cases atCut : image.cut w.payload with
      | none => trivial
      | some cut =>
        cases cut with
        | imported => exact .inl wake
        | arrival port key rest =>
          simp only [atPort, ite_true]
          exact ⟨EventKey.lt_trans ((call.state.active _ seen).2 _ _ _ atCut _ call.pending) later, .inl wake⟩
    rcases which with waits | own
    · exact old ((call.state.queued _ mem _ waits).mp (origin ▸ atPort))
    by_cases seen : x e.payload
    · exact old (own ▸ seen)
    by_cases new : y e.payload
    · obtain ⟨data, enabled⟩ := shortened seen new
      have site := call.first on sw remote data enabled seen new
      unfold EventCopyValid
      rw [own] at atPort ⊢
      simp only [site, atPort, ite_true]
      exact ⟨later, .inl wake⟩
    · have first := call.before _ (call.stored (.inl remote)) seen new
      have plain : image.headerAt n.id e.payload = false := call.owner.symm ▸ first.arrival remote rfl
      rw [origin, own, plain] at atPort; cases atPort

end DispatchProof
