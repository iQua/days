import DaysExecutor.WireEffects

namespace DaysExecutor

/-! The dispatch key, ownership keys and attempt identity stay fixed.
The physical form travels from the LP that selected the packet. In
particular the payload of the wakeup need not be the selected payload. -/

variable {S : StateFamily}

/-- One actual start, with the completion and service arrival of that
decision. A control child, when present, is not a second service. -/
def StartsService (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) : Prop :=
  e.target = node.id ∧ e.kind = .txReady ∧
    r.decisions = [⟨node.id, e.key, p, true⟩] ∧
    p ∈ before.serviceQueue ∧ p ∉ before.committedService ∧
    p ∉ r.nextState.serviceQueue ∧ p ∈ r.nextState.committedService ∧
    ServiceDecisionChildrenMatch image r

instance (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) :
    Decidable (StartsService image node e before r p) := by
  unfold StartsService
  infer_instance

/-- The additional source of CE in switch::mark_leaving. The ramp and
draw are the protocol row's responsibility. -/
def MarkableDeparture (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) : Prop :=
  node.kind = .switch ∧ image.markAtDeparture node.id = true ∧
    (image.copyAt node.id p).kind = .data ∧ StartsService image node e before r p

instance (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) :
    Decidable (MarkableDeparture image node e before r p) := by
  unfold MarkableDeparture
  infer_instance

/-- The snapshot for emittedMark and WireEffectsValid.service_snapshot.
Only an actual newly marked selection is added, before either child reads
it. All tests of the queue and the decision use the real input state. -/
def serviceSnapshot (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) : RoleState S node.kind :=
  if image.markAtDeparture node.id then
    match r.decisions with
    | [d] =>
      if MarkableDeparture image node e before r d.packet ∧
          d.packet ∉ before.marked ∧ d.packet ∈ r.nextState.marked then
        { before with marked := d.packet :: before.marked }
      else before
    | _ => before
  else before

/-- A cut is an admission of the incoming intact attempt to this port.
There is one possible key per payload. An imported header has none. -/
def CutsHere (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) : Prop :=
  node.kind = .switch ∧ e.target = node.id ∧ e.kind = .remoteArrival ∧
    e.payload ∉ before.wireCopies ∧ e.payload ∈ r.nextState.serviceQueue ∧
    e.payload ∉ r.nextState.committedService ∧
    (image.wirePacket e).kind = .data ∧
    match image.trimming with
    | none => False
    | some t =>
      match t.cut e.payload with
      | some (.arrival port key _) => node.id = port ∧ e.key = key
      | _ => False

/-- New placements of an attempt must have the right form. A header
can enter a queue only from this same arrival. No subsequent injection
can recreate a whole packet with that ID. -/
def NewCopyValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) : Prop :=
  match image.cut p with
  | none => True
  | some cut =>
    if image.headerAt node.id p then
      node.kind = .switch ∧ e.target = node.id ∧ e.kind = .remoteArrival ∧ e.payload = p ∧
        p ∈ r.nextState.serviceQueue ∧ p ∉ r.nextState.committedService ∧
        ((image.wirePacket e).kind = .roceTrimmed ∨ CutsHere image node e before r)
    else
      (e.payload = p → e.kind = .remoteArrival → (image.wirePacket e).kind = .data) ∧
      match cut with
      | .imported => False
      | .arrival _ key _ => e.key < key

/-- Service copies the form of the selected packet to both children.
The old completion was emitted *before* the cut and keeps its old form
even when it executes at the same instant, after the remote arrival. -/
def SentCopyValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (child : Event) : Prop :=
  match image.cut child.payload with
  | none => True
  | some cut =>
    child.key.originNode = node.id ∧
    if image.headerAt node.id child.payload then
      node.kind = .switch ∧ StartsService image node e before r child.payload ∧
        (child.kind = .remoteArrival ∨ child.kind = .txComplete) ∧
        match cut with
        | .imported => True
        | .arrival _ key _ => key < e.key
    else
      match cut with
      | .imported => False
      | .arrival _ key _ => e.key < key

/-- A header wake is a reference to the copy waiting at this LP. It
neither selects the payload nor acquires its own place on the wire. -/
def ChildCopyValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (child : Event) : Prop :=
  EventCopyValid image child ∧
    (child.carriesWire = true → SentCopyValid image node e before r child) ∧
    (child.kind = .txReady → image.headerAt child.key.originNode child.payload = true →
      child.key.originNode = node.id ∧ child.target = node.id ∧ child.payload ∈ r.nextState.serviceQueue)

/-- A switch selects its queued copy. A host can build and commit a
frame within the same wake. That copy must still precede the cut. -/
def CommittedCopyValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) (p : PayloadId) : Prop :=
  match image.cut p with
  | none => True
  | some cut =>
    if node.kind = .switch then StartsService image node e before r p
    else
      image.headerAt node.id p = false ∧
        match cut with
        | .imported => False
        | .arrival _ key _ => e.key < key

/-- A completion releases the local slot, even after another LP has
shortened the packet. A new commitment only comes from a selection. -/
def CopySlotsValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) : Prop :=
  (e.kind = .txComplete → image.cut e.payload ≠ none →
    e.key.originNode = node.id ∧ e.payload ∈ before.committedService ∧
    e.payload ∉ r.nextState.wireCopies) ∧
  (∀ p ∈ r.nextState.serviceQueue, p ∉ before.serviceQueue →
    NewCopyValid image node e before r p) ∧
  (∀ p ∈ r.nextState.committedService, p ∉ before.committedService →
    CommittedCopyValid image node e before r p)

/-- At a receiving host the header is consumed. At a later switch it is
an ordinary high admission or drop. The cutting port alone charges the
shortened admission. Summary has no arrival rows. -/
def TrimArrivalValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) : Prop :=
  (∀ row ∈ r.arrivals, row.arrival.disposition = .trimmed →
    row.eventKey = e.key ∧ row.arrival.payload = e.payload ∧ row.arrival.timeNs = e.key.timeNs ∧
    (CutsHere image node e before r ∨
      (node.kind = .host ∧ e.kind = .remoteArrival ∧ e.target = node.id ∧
        (image.wirePacket e).kind = .roceTrimmed))) ∧
  (e.kind = .remoteArrival → (image.wirePacket e).kind = .roceTrimmed →
    (e.payload ∈ r.nextState.wireCopies →
      node.kind = .switch ∧ image.headerAt node.id e.payload = true) ∧
    ∀ row ∈ r.arrivals,
      if node.kind = .host then row.arrival.disposition = .trimmed
      else row.arrival.disposition = .admitted ∨ row.arrival.disposition = .dropped) ∧
  (CutsHere image node e before r → ∀ row ∈ r.arrivals, row.arrival.disposition = .trimmed)

/-- A raw contribution reports its own physical copy. Neither Full nor
Summary can supply a new mark on a header, or an admission mark on a
port that marks at departure. The same check excludes a header echo. -/
def WireStepValid (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind) : Prop :=
  WireEffectsValid image node e (serviceSnapshot image node e before r) r ∧
  TrimArrivalValid image node e before r ∧
  (e.kind = .remoteArrival →
    (image.headerAt e.key.originNode e.payload = true ∨
      (node.kind = .switch ∧ (image.markAtDeparture node.id = true ∨
        image.headerAt node.id e.payload = true))) →
    ∀ p ∈ r.nextState.marked, incomingMark e before p = true) ∧
  CopySlotsValid image node e before r ∧
  (e.kind ≠ .retransmissionTimeout → EventCopyValid image e) ∧
  (∀ child ∈ r.children, child.kind ≠ .retransmissionTimeout →
    ChildCopyValid image node e before r child)

section

variable (image : SimulationImage S) (node : NodeDescriptor) (e : Event)
    (before : RoleState S node.kind) (r : TransitionResult S node.kind)

instance : Decidable (EventCopyValid image e) := by
  unfold EventCopyValid
  split <;> first | infer_instance | split <;> infer_instance

instance : Decidable (CutsHere image node e before r) := by
  unfold CutsHere
  split
  · infer_instance
  · split <;> infer_instance

instance (p : PayloadId) : Decidable (NewCopyValid image node e before r p) := by
  unfold NewCopyValid
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

instance (child : Event) : Decidable (SentCopyValid image node e before r child) := by
  unfold SentCopyValid
  split
  · infer_instance
  · split <;> split <;> infer_instance

instance (child : Event) : Decidable (ChildCopyValid image node e before r child) := by
  unfold ChildCopyValid
  infer_instance

instance (p : PayloadId) : Decidable (CommittedCopyValid image node e before r p) := by
  unfold CommittedCopyValid
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

instance : Decidable (CopySlotsValid image node e before r) := by
  unfold CopySlotsValid
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

instance : Decidable (TrimArrivalValid image node e before r) := by
  unfold TrimArrivalValid
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

instance : Decidable (WireStepValid image node e before r) := by
  unfold WireStepValid
  infer_instance

end

/-- The old domain has neither the new packet kind nor the new row.
No restriction on CE, packet size, scheduler or wakeup payload. -/
def OrdinaryWireSteps (image : SimulationImage S) : Prop :=
  image.trimming = none → DescriptorOracleWellFormed image →
  ∀ node e before r, image.markAtDeparture node.id = false →
    (∀ row ∈ r.arrivals, row.arrival.disposition ≠ .trimmed) →
    (WireStepValid image node e before r ↔ WireEffectsValid image node e before r)

/-- The source of a new mark, and the exact bit of each outgoing
service copy, both stated against the actual input to the handler. -/
def ServiceMarks (image : SimulationImage S) : Prop :=
  ∀ node e before r, WireStepValid image node e before r →
    (∀ p ∈ r.nextState.marked, incomingMark e before p = false →
      MarkableAdmission image node e r p ∨ EchoedMark image node e before r p ∨
        MarkableDeparture image node e before r p) ∧
    ∀ child ∈ r.children, child.kind = .txComplete ∨ child.kind = .remoteArrival →
      (child.ecnMarked = true ↔ child.payload ∈ before.marked ∨
        MarkableDeparture image node e before r child.payload ∧
        child.payload ∈ r.nextState.marked)

/-- A new header in a queue is either received as a header or cut
here. A received header can never enter a service queue intact. -/
def HeaderAdmissions (image : SimulationImage S) : Prop :=
  DescriptorOracleWellFormed image →
  ∀ node e before r, WireStepValid image node e before r →
    (∀ p ∈ r.nextState.serviceQueue, p ∉ before.serviceQueue →
      (image.copyAt node.id p).kind = .roceTrimmed →
      e.kind = .remoteArrival ∧ e.payload = p ∧
        ((image.wirePacket e).kind = .roceTrimmed ∨ CutsHere image node e before r)) ∧
    (e.kind = .remoteArrival → (image.wirePacket e).kind = .roceTrimmed →
      ¬ CutsHere image node e before r ∧
      (e.payload ∈ r.nextState.wireCopies → image.copyAt node.id e.payload = image.wirePacket e))

theorem ordinaryWireSteps_proved (image : SimulationImage S) : OrdinaryWireSteps image := by
  intro ht ho n e before r hm hr
  have hk := (ho e.payload).2.2
  simp [WireStepValid, serviceSnapshot, hm, TrimArrivalValid, CutsHere, CopySlotsValid,
    NewCopyValid, CommittedCopyValid, ChildCopyValid, SentCopyValid, EventCopyValid,
    SimulationImage.wirePacket, SimulationImage.copyAt, SimulationImage.headerAt,
    SimulationImage.cut, ht, hk]
  exact fun _ => hr

section

variable {image : SimulationImage S} {n : NodeDescriptor} {e : Event}
  {b : RoleState S n.kind} {r : TransitionResult S n.kind}

private theorem serviceSnapshot_cases (image : SimulationImage S) (n : NodeDescriptor)
    (e : Event) (b : RoleState S n.kind) (r : TransitionResult S n.kind) :
    serviceSnapshot image n e b r = b ∨
    ∃ p, MarkableDeparture image n e b r p ∧ p ∈ r.nextState.marked ∧
      serviceSnapshot image n e b r = { b with marked := p :: b.marked } := by
  unfold serviceSnapshot
  split
  · split
    · split
      · rename_i h
        exact .inr ⟨_, h.1, h.2.2, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem serviceSnapshot_marked_iff (p : PayloadId) :
    p ∈ (serviceSnapshot image n e b r).marked ↔ p ∈ b.marked ∨
      MarkableDeparture image n e b r p ∧ p ∈ r.nextState.marked := by
  constructor
  · intro h
    rcases serviceSnapshot_cases image n e b r with hsame | ⟨q, hq, hm, hnew⟩
    · exact Or.inl (hsame ▸ h)
    · rw [hnew] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨hq, hm⟩
      · exact Or.inl h
  · rintro (h | ⟨h, hm⟩)
    · rcases serviceSnapshot_cases image n e b r with hs | ⟨q, _, _, hs⟩ <;> simp [hs, h]
    · have hs := h.2.2.2.2.2.1
      by_cases hp : p ∈ b.marked <;> simp [serviceSnapshot, h.2.1, hs, h, hp, hm]

theorem serviceMarks_proved (im : SimulationImage S) : ServiceMarks im := by
  intro node event before result valid
  constructor
  · intro p hm hc
    have no : p ∉ before.marked := by
      intro h
      simp [incomingMark, h] at hc
    rcases valid.1.2.2.2.2.2.1 p hm with hin | hadm | he
    · right
      right
      have hs : p ∈ (serviceSnapshot im node event before result).marked := by
        unfold incomingMark at hc hin
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hin
        exact hin.resolve_right (by
          intro h
          simp [h] at hc)
      exact ((serviceSnapshot_marked_iff p).mp hs |>.resolve_left no).1
    · exact .inl hadm
    · right
      left
      rcases serviceSnapshot_cases im node event before result with hs | ⟨q, _, _, hs⟩ <;>
        rw [hs] at he <;> exact he
  · intro child hc hk
    exact (valid.1.service_snapshot hc hk).trans (serviceSnapshot_marked_iff _)

theorem headerAt_of_kind (ho : DescriptorOracleWellFormed image) {node p : Nat}
    (kind : (image.copyAt node p).kind = .roceTrimmed) : image.headerAt node p = true := by
  by_cases h : image.headerAt node p = true
  · exact h
  have he : image.copyAt node p = image.packetIdentity p := by
    unfold SimulationImage.copyAt
    split <;> simp [h]
  exact False.elim ((ho p).2.2 (he ▸ kind))

theorem headerAdmissions_proved (im : SimulationImage S) : HeaderAdmissions im := by
  intro ho node event before result valid
  constructor
  · intro p hp hf hk
    have here := headerAt_of_kind ho hk
    have h := valid.2.2.2.1.2.1 p hp hf
    unfold NewCopyValid at h
    cases hc : im.cut p with
    | none => simp [SimulationImage.headerAt, hc] at here
    | some cut =>
      rw [hc] at h
      simp only [here, ↓reduceIte] at h
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  · intro he hk
    refine ⟨fun h => ?_, fun hm => ?_⟩
    · have hd := h.2.2.2.2.2.2.1
      rw [hk] at hd
      contradiction
    · have source := headerAt_of_kind ho (node := event.key.originNode) (p := event.payload) hk
      have target := (valid.2.1.2.1 he hk).1 hm
      unfold SimulationImage.wirePacket SimulationImage.copyAt
      simp only [target, source, ↓reduceIte]

end

end DaysExecutor
