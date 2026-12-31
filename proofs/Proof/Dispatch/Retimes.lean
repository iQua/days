import Proof.Dispatch.Queues

/-! # A timer of a host that also withdraws a timer

A departure of a sender with BBR queues a packet and can replace the armed timeout of its flow. `Retimes` is the body `Queues` with the
withdrawn timer. The timer is part of what the protocol decides. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- What a protocol decides when it can withdraw a timer: a plan, and the request to remove the timer. -/
abbrev Retimer (R : NodeKind → Type) :=
  ∀ k, RoleState (family R) k → Raw → Plan (R k) → Option scalar.SupersededTimer → Prop

/-- The armed timer that a request of a TCP sender names. -/
def retired (req : Option scalar.SupersededTimer) : Option ArmedTimer := req.map fun t => ⟨.tcp t.payload.val, t.deadline_ns.val⟩

/-- **The body.** `Queues` says what the call does to the host, and `TimerAction` that the withdrawn timer is the one that the model withdraws. -/
def Retimes (image : SimulationImage (family R)) (moves : Retimer R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    a.kind = .PacingTimer ∧ ∃ r0, Queues image (fun k st b plan => moves k st b plan req) h n a mark input seq rows none r0 ∧
      r = { r0 with supersededTimer := retired req } ∧ (∀ s ∈ req, s.target = a.target) ∧
      TimerAction image n (wire a mark) input r

variable {image : SimulationImage (family R)} {moves : Retimer R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

theorem requested (home : n.id = a.target.val) (named : ∀ s ∈ req, s.target = a.target) :
    Request req (wire a mark) (retired req) := by
  cases req with
  | none => trivial
  | some s => exact ⟨congrArg UScalar.val (named s rfl).symm, rfl, rfl⟩

theorem Retimes.returned (call : Retimes image moves h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Retimes image moves) n a mark input r ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨_, r0, call, rfl, named, _⟩ := call
  obtain ⟨blank, last, out, ret⟩ := Queues.returned call
  exact ⟨blank, last, out, ret.target, ret.selected, keep, ret.empty, ret.batch, ret.children, requested ret.target named⟩

/-- The same call without the timer is a call of `Queues`. -/
private theorem plain {e : Event} (tr : graph (Retimes image moves) n e input r) :
    ∃ req r0, graph (Queues image fun k st b plan => moves k st b plan req) n e input r0 ∧ r = { r0 with supersededTimer := retired req } := by
  obtain ⟨a, mark, b, rfl, ret⟩ := tr
  obtain ⟨_, r0, call, rfl, _⟩ := ret.called
  obtain ⟨_, _, _, ret0⟩ := Queues.returned call
  exact ⟨_, r0, ⟨a, mark, _, rfl, ret0⟩, rfl⟩

/-- **The protocol half of `Arm`.** -/
theorem Retimes.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Retimes image moves) where
  laws := by
    refine ⟨ids, oracle, fun n e input r tr => ?_, fun n e input r tr => ?_⟩ <;> obtain ⟨_, r0, tr0, rfl⟩ := plain tr
    · exact (Queues.laws ids oracle).targets n e input r0 tr0
    · exact (Queues.laws ids oracle).descriptors n e input r0 tr0
  emit := Retimes.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact ret.called.2.choose_spec.2.2.2
  effects tr s _ _ _ update := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨_, r0, call, rfl, _⟩ := ret.called
    have old := Queues.effects call s
    exact ⟨old.release, old.acquire, old.owners, update, old.wire, old.channels⟩

/-- **What the scheduling results need of this arm.** It starts no service. -/
theorem Retimes.lawful {choice : Choice (family R)}
    (once : ∀ {k input a plan plan' req req'}, moves k input a plan req → moves k input a plan' req' → plan = plan' ∧ req = req')
    (machine : MachineState (family R)) : Lawful image choice (Retimes image moves) where
  determinate := by
    rintro h n a mark input seq rows rows' req req' r r' ⟨_, r0, one, rfl, _⟩ ⟨_, r0', two, rfl, _⟩
    obtain ⟨_, _, _, _, _, _, _, c1⟩ := one
    obtain ⟨_, _, _, _, _, _, _, c2⟩ := two
    obtain rfl := (once c1.does c2.does).2
    rw [Queues.determinate (image := image) (plans := fun k st b plan => moves k st b plan _) (fun x y => (once x y).1)
      ⟨_, _, _, _, _, _, _, c1⟩ ⟨_, _, _, _, _, _, _, c2⟩]
  keys := by
    rintro h n a mark input seq rows req r ⟨_, r0, call, rfl, _⟩
    have old := (Queues.lawful (choice := choice) (plans := fun k st b plan => moves k st b plan req) (fun x y => (once x y).1) machine).keys call
    exact old
  channels := by
    rintro h n a mark input seq rows req r ⟨_, r0, call, rfl, _⟩
    have old := (Queues.lawful (choice := choice) (plans := fun k st b plan => moves k st b plan req) (fun x y => (once x y).1) machine).channels call
    exact old
  starts := by
    rintro h n a mark input seq rows req r ⟨_, r0, call, rfl, _⟩
    have old := (Queues.lawful (choice := choice) (plans := fun k st b plan => moves k st b plan req) (fun x y => (once x y).1) machine).starts call
    exact ⟨old.ready, old.done, old.other, old.quiet⟩

end DispatchProof.Model
