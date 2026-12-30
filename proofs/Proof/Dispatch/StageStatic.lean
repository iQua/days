import Proof.Dispatch.Selecting
import Proof.Dispatch.StageAnswer

/-! # Stages that start with spraying switched off

Some shipped handlers release the stages without the code that chooses paths. In a run with path tables this does the same, if
each TCP flow of the image has a static route (`Straight`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime EventProof FelProof.Live
open Completion

/-- **How a handler may release the stages in a run with the flag `SPRAY`**: with this flag, or with none if no TCP flow has a choice. -/
def Releasing (S SPRAY : Bool) (net : image.SimulationImage) : Prop := S = SPRAY ∨ S = false ∧ Straight net

/-- **The starts of a handler are those of the run.** -/
theorem EndStarts.released {S SPRAY : Bool} {net : image.SimulationImage} {x0 x y : Rust} {node : image.NodeDescriptor} {a : Raw} {s0 s : image.HostState}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun}
    {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64} {mid out : Children}
    (T : EndStarts S x y node a s i c ms q last mid out) (how : Releasing S SPRAY net) (still : Still net x0) {slot : Nat}
    (at' : (states x0.hosts)[slot]? = some s0) (fixed : s.generators.val.map fixedOf = s0.generators.val.map fixedOf)
    (choosing : Choosing x) (image : x.image = x0.image) : EndStarts SPRAY x y node a s i c ms q last mid out := by
  rcases how with rfl | ⟨rfl, straight⟩
  · exact T
  · refine { T with row := { T.row with injects := ?_ } }
    have none' : DrawsAll x y [] := T.row.injects
    cases SPRAY with
    | false => exact none'
    | true =>
      refine unsteered_all choosing (fun d mem => ?_) none'
      obtain ⟨_, _, g, inside, t, kind, _, flow, _⟩ := T.begins.windows d mem
      obtain ⟨g0, there, eq⟩ := List.mem_map.mp (fixed ▸ List.mem_map_of_mem (f := fixedOf) inside)
      have flow0 : g0.flow = g.flow := congrArg Prod.fst eq
      have eq := congrArg Prod.snd eq
      simp only [fixedOf, kind] at eq
      split at eq <;> try cases eq
      rw [image, still.image, flow, ← flow0]
      exact straight.now still at' there ‹_›

end DispatchProof.HostArm
