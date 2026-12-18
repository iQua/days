import Proof.Event.Origin

namespace EventProof

open Aeneas.Std Result RustEvent.event RustEvent.model

def rustRole : DaysExecutor.NodeKind → NodeKind
  | .host => .Host
  | .switch => .Switch

def rustKind : DaysExecutor.EventKind → EventKind
  | .packetArrival => .PacketArrival
  | .txReady => .TxReady
  | .txComplete => .TxComplete
  | .remoteArrival => .RemoteArrival
  | .retransmissionTimeout => .RetransmissionTimeout
  | .pacingTimer => .PacingTimer

def hasHandler (n : DaysExecutor.NodeKind) (k : DaysExecutor.EventKind) : Prop :=
  ∃ h, resolve_transition (rustRole n) (rustKind k) = ok (some h)

theorem handler_correct (n : DaysExecutor.NodeKind) (k : DaysExecutor.EventKind) :
    hasHandler n k ↔ DaysExecutor.roleSupports n k := by
  rw [hasHandler, supported_iff]
  cases n <;> cases k <;> rfl

variable {S : DaysExecutor.StateFamily}

theorem initial_roles_iff (image : DaysExecutor.SimulationImage S) :
    DaysExecutor.InitialEventsRoleCorrect image ↔
    ∀ event ∈ image.initialEvents, ∃ node ∈ image.nodes,
      event.target = node.id ∧ hasHandler node.kind event.kind := by
  simp only [DaysExecutor.InitialEventsRoleCorrect, handler_correct]

theorem dispatch_roles_iff (step : DaysExecutor.TransitionRelation S) :
    DaysExecutor.TransitionRoleCorrect step ↔
    ∀ node event state result, step node event state result →
      event.target = node.id ∧ hasHandler node.kind event.kind := by
  simp only [DaysExecutor.TransitionRoleCorrect, handler_correct]

theorem child_roles_iff (image : DaysExecutor.SimulationImage S)
    (step : DaysExecutor.TransitionRelation S) :
    DaysExecutor.GeneratedEventsRoleCorrect image step ↔
    ∀ node event state result, step node event state result →
      ∀ child ∈ result.children, ∃ target ∈ image.nodes,
        child.target = target.id ∧ hasHandler target.kind child.kind := by
  simp only [DaysExecutor.GeneratedEventsRoleCorrect, handler_correct]

/-- Per-dispatch interface for lifting the local proof. The target lookup,
    actual handler call, and coverage of every returned child by the
    ordered sequence of emissions are obligations of the surrounding code.
    The initial buffer can be nonempty. Only this transition's suffix is
    exposed by the abstract result. No property of private state is used. -/
def Realized (step : DaysExecutor.TransitionRelation S) : Prop :=
  ∀ node event state result, step node event state result →
    ∃ n parent mark h seq before children last out,
      node.kind = role n ∧ node.id = parent.target.val ∧ event = wire parent mark ∧
      resolve_transition n parent.kind = ok (some h) ∧
      Batch parent seq before children last out ∧ result.children = children.map Recorded.wire

variable {step : DaysExecutor.TransitionRelation S}

theorem role_correct (runs : Realized step) : DaysExecutor.TransitionRoleCorrect step := by
  intro node event state result done
  obtain ⟨n, parent, mark, h, _, _, _, _, _, nodeKind, id, rfl, selected, _, _⟩ :=
    runs node event state result done
  rw [nodeKind, id]
  exact ⟨rfl, (supported_iff n parent.kind).mp ⟨h, selected⟩⟩

theorem child_headers (runs : Realized step)
    (node : DaysExecutor.NodeDescriptor) (event : DaysExecutor.Event)
    (state : DaysExecutor.RoleState S node.kind) (result : DaysExecutor.TransitionResult S node.kind)
    (done : step node event state result) (child : DaysExecutor.Event)
    (mem : child ∈ result.children) :
    event.key < child.key ∧ child.key.originNode = node.id ∧
      child.key.phase = DaysExecutor.eventPhase child.kind := by
  obtain ⟨_, parent, mark, _, _, _, _, _, _, _, id, rfl, _, batch, children⟩ :=
    runs node event state result done
  rw [children] at mem
  obtain ⟨r, found, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, _, origin, phase, later⟩ := keys_member (batch_result batch).1 r found
  exact ⟨later, origin.trans id.symm, phase⟩

theorem child_obligations (runs : Realized step) :
    DaysExecutor.ChildrenAdvanceParent step ∧
    DaysExecutor.ChildrenUseOwnerOrigin step ∧
    DaysExecutor.ChildrenUseCanonicalPhase step ∧
    DaysExecutor.TransitionChildrenHaveUniqueKeys step := by
  refine ⟨fun n e s r h c m => (child_headers runs n e s r h c m).1,
    fun n e s r h c m => (child_headers runs n e s r h c m).2.1,
    fun n e s r h c m => (child_headers runs n e s r h c m).2.2, ?_⟩
  intro node event state result done
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, batch, children⟩ := runs _ _ _ _ done
  rw [children]
  exact keys_unique (batch_result batch).1

end EventProof
