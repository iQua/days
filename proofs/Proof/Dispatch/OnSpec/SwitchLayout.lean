import Proof.Dispatch.Frames
import Proof.Dispatch.Occurs

/-! # The ports at both ends of a frame

The next state produced by a frame is either the next input at that LP
or its final state. This also places states of idle LPs in the image. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {H M A Y : Type} {S : StateFamily} {c : Containers H M A} {image : SimulationImage S}
    {body : Body S} {cut : Option Nat} {q last : Queue H M} {before after : MachineState S}
    {frames : List (Frame S)}

theorem Loop.outputs (loop : Loop c image body cut q before frames last after)
    (P : ∀ n : NodeDescriptor, RoleState S n.kind → Prop)
    (ends : ∀ n ∈ image.nodes, P n (after.localState n))
    (inputs : ∀ f ∈ frames, P f.node f.input) :
    (∀ f ∈ frames, P f.node f.result.nextState) ∧ ∀ n ∈ image.nodes, P n (before.localState n) := by
  induction loop with
  | stop => exact ⟨fun _ mem => absurd mem List.not_mem_nil, ends⟩
  | @next s before a popped b f mid out frames last after dispatch retire insert rest ih =>
    obtain ⟨every, inside⟩ := ih ends (fun g mem => inputs g (List.mem_cons_of_mem _ mem))
    constructor
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simpa [commit, materializeScalarResult] using inside _ dispatch.call.member
      · exact every g mem
    · intro n mem
      by_cases eq : n = f.node
      · subst n; rw [← dispatch.call.input]; exact inputs _ List.mem_cons_self
      · simpa [commit, materializeScalarResult, eq] using inside n mem

namespace OnSpec

variable {r : Setting H M A Y}

def portCount (net : RustTime.image.SimulationImage) (slot : Nat) : Nat :=
  ((HostArm.wires net.switch_states.val)[slot]?.map List.length).getD 0

def Layout (net : RustTime.image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, _ => True
  | ⟨_, .switch, slot⟩, input =>
    input.privateState.rest.net = net ∧ input.privateState.rest.queues.length = portCount net slot ∧
    (input.privateState.layout = none ↔ portCount net slot = 1)

theorem layout_of {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    (n : NodeDescriptor) (mem : n ∈ r.image.nodes) : Layout r.net n (s.localState n) := by
  obtain ⟨id, role, slot⟩ := n
  cases role with
  | host => trivial
  | switch =>
    obtain ⟨arena, _, _, _, inv⟩ := sync
    have during : r.During x s := inv.2.2.2.2.2.2.2
    have at' := arena _ mem
    change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
    obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
    change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
      x.switch_pfc_orders x.image))[slot]? = some R at row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp row
    have count : portCount r.net slot = w.queues.val.length := by
      rw [portCount, ← during.still.switches]
      simp [HostArm.wires, here, HostArm.wiresOf]
    rw [← eq]
    refine ⟨during.still.image, ?_, ?_⟩
    · change (w.queues.val.map SwitchArm.erase).length = _
      rw [count, List.length_map]
    · exact (Row.layout_length (SwitchArm.row r.values.sent x.switch_queue_bytes x.switch_pfc_orders
        x.image slot w)).trans (by simp only [SwitchArm.row, List.length_map, count])

theorem layouts {c : Containers H M A} {d : Driver A Rust Y} {body : Body Rows}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit H M Rust)}
    {frames : List (Frame Rows)}
    (run : Execution c d r.image body r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Layout r.net f.node f.result.nextState :=
  (run.loop.outputs (Layout r.net) (layout_of run.synced) fun f mem => by
    obtain ⟨_, _, sync, _, eq⟩ := run.shown f mem
    rw [eq]; exact layout_of sync _ (run.loop.called f mem).1).1

end OnSpec
end DispatchProof
