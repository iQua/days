import Proof.Dispatch.Determinism

/-! # The dispatched body from one body per handler arm

`dispatch_selected` runs one arm per `model.TransitionHandler`. The
production body is the union that runs arm `h` on handler `h`. Every
obligation of `Protocol`, `Functional` and observation keys quantifies
over single transitions, so each distributes over the arms. A row can
therefore supply its arm independently of the others. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily} {image : SimulationImage S}
    {arms : model.TransitionHandler → Body S}

theorem Dispatched.returned {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {input : RoleState S n.kind} {r : TransitionResult S n.kind} {b : Reply}
    (ret : Returned (Dispatched arms) n a mark input r b) :
    Returned (arms b.handler) n a mark input r b :=
  ⟨ret.target, ret.selected, ret.called, ret.empty, ret.batch, ret.children, ret.request⟩

theorem Dispatched.arm {n : NodeDescriptor} {e : Event} {input : RoleState S n.kind}
    {r : TransitionResult S n.kind} (tr : graph (Dispatched arms) n e input r) :
    ∃ h, graph (arms h) n e input r := by
  obtain ⟨a, m, b, rfl, ret⟩ := tr
  exact ⟨b.handler, a, m, b, rfl, Dispatched.returned ret⟩

/-- Any per-transition obligation, such as out-of-band matching or
    channel certification, holds on the union if it holds on each arm. -/
theorem Dispatched.lift
    {P : (n : NodeDescriptor) → Event → RoleState S n.kind → TransitionResult S n.kind → Prop}
    (each : ∀ h n e input r, graph (arms h) n e input r → P n e input r) :
    ∀ n e input r, graph (Dispatched arms) n e input r → P n e input r := by
  intro n e input r tr
  obtain ⟨h, arm⟩ := Dispatched.arm tr
  exact each h n e input r arm

/-- The protocol obligations of the union follow from those of the arms. -/
theorem Protocol.dispatched (each : ∀ h, Protocol image (arms h)) :
    Protocol image (Dispatched arms) where
  laws :=
    { ids := (each .HostTxReady).laws.ids
      oracle := (each .HostTxReady).laws.oracle
      targets := fun n e input r tr => by
        obtain ⟨h, arm⟩ := Dispatched.arm tr
        exact (each h).laws.targets n e input r arm
      descriptors := fun n e input r tr => by
        obtain ⟨h, arm⟩ := Dispatched.arm tr
        exact (each h).laws.descriptors n e input r arm }
  emit := fun {h} _ _ _ _ _ _ _ _ call => by
    obtain ⟨blank, last, out, ret⟩ := (each h).emit call
    exact ⟨blank, last, out,
      ⟨ret.target, ret.selected, ret.called, ret.empty, ret.batch, ret.children, ret.request⟩⟩
  timers := fun tr => by
    obtain ⟨h, arm⟩ := Dispatched.arm tr
    exact (each h).timers arm
  effects := fun tr s wf mem input pending => by
    obtain ⟨h, arm⟩ := Dispatched.arm tr
    exact (each h).effects arm s wf mem input pending

theorem Functional.dispatched {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}
    (each : ∀ h, Functional (arms h) cursor) : Functional (Dispatched arms) cursor where
  start := fun {h} _ _ _ _ _ _ _ _ call => (each h).start call
  unique := fun {h} _ _ _ _ _ _ _ _ _ _ _ left right => (each h).unique left right

theorem Dispatched.observations
    (each : ∀ h, ∀ {n a mark input seq rows req r}, arms h h n a mark input seq rows req r →
      ObservationRecordsUseEventKey (wire a mark) r) :
    TransitionObservationsUseEventKey (graph (Dispatched arms)) :=
  graph_observations fun {h} _ _ _ _ _ _ _ _ call => each h call

/-- The projected FIFO host as a one-arm instance of the union. -/
theorem Plain.dispatched {image : SimulationImage Plain.Ports}
    (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Dispatched fun _ => Plain.Fired image) :=
  Protocol.dispatched fun _ => Plain.protocol ids oracle

end DispatchProof
