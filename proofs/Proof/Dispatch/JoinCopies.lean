import Proof.Dispatch.Joins
import Proof.Dispatch.CutCall

/-! # The packets of a host come before their cut

A host holds and builds whole packets. A switch may cut one of them later in the run. So each
packet that a call of a host names is still whole, and the call is before its cut. -/

namespace DispatchProof

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model

section Cut

variable {S : StateFamily} {image : SimulationImage S} {course : Course}
  {source : Nat → Option CutSource} {s : MachineState S} {n : NodeDescriptor}
  {e : Event} {p : Nat} {out : List Event} {x y known : Nat → Prop}

/-- Nothing orders a packet that is never cut. -/
theorem BeforeCut.uncut (never : image.cut p = none) : BeforeCut image e out p := by
  refine ⟨by simp [never], by simp [never], fun _ _ => ?_, fun b _ same _ => ?_⟩
  · simp [SimulationImage.headerAt, never]
  · simp [EventCopyValid, same, never, SimulationImage.headerAt]

namespace CutCall

variable (call : CutCall image course source s n e out x y known)
include call

/-- Only data is cut. A token, a stage notice and feedback stay as they are. -/
theorem other (kind : (image.packetIdentity p).kind ≠ .data) : BeforeCut image e out p :=
  .uncut (by_contra fun cut => kind (call.map.data cut))

/-- A packet in the queue of a host is whole. -/
theorem queued_whole (member : n ∈ image.nodes) (host : n.kind = .host)
    (waits : p ∈ (s.localState n).serviceQueue) : ¬x p := fun cut => by
  have sw := call.state.port n member p waits ((call.state.queued n member p waits).mpr cut)
  rw [host] at sw; cases sw

/-- So is a packet that has yet to join its first queue. -/
theorem early_whole (early : e.kind = .packetArrival ∨ e.kind = .pacingTimer) : ¬x e.payload := fun cut => by
  obtain ⟨some', later⟩ := call.state.active _ cut
  have valid := call.valid (by rcases early with k | k <;> rw [k] <;> decide)
  unfold EventCopyValid at valid
  cases chosen : image.cut e.payload with
  | none => exact some' chosen
  | some how =>
    rw [chosen] at valid
    cases how with
    | imported => rcases early with k | k <;> simp [k] at valid
    | arrival port key rest =>
      have less := later port key rest chosen e call.pending
      dsimp only at valid
      split at valid
      · rcases early with k | k <;> simp [k] at valid
      · rcases early with k | k <;> simp only [k, reduceCtorEq, false_and, false_or, or_false] at valid <;>
          exact EventKey.lt_irrefl _ (EventKey.lt_trans less valid)

end CutCall
end Cut

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {course : Course}
  {source : Nat → Option CutSource} {s : MachineState (family R)} {n : NodeDescriptor} {a : Raw} {mark : Bool}
  {counter : Counter (family R)} {x y known : Nat → Prop}
  {from' to' : Nat} {marks : List Nat} {busy : Option Nat} {j : Join} {rows : List Recorded}

/-- **A call that queues packets comes before the cut of each packet that it names.** `whole` says that
    the call cuts nothing, and `names` that a wake names a packet of the queue or a token. -/
theorem Model.JoinOrder.of_call
    (call : CutCall image course source s n (wire a mark) (rows.map Recorded.wire) x y known)
    (ids : UniqueNodeIds image) (member : n ∈ image.nodes) (host : n.kind = .host)
    (on : OnCourse image course s) (issued : Issued image counter s)
    (joins : Joins image n a mark from' to' (s.localState n).serviceQueue busy marks j rows)
    (whole : ∀ p, ¬x p → ¬y p) (fresh : ∀ p ∈ j.fresh ++ j.later, ¬x p ∧ ¬Below image counter s p ∧ known p)
    (stored : j.stays = true ∨ Books image (wire a false) → known a.payload.val)
    (origins : ∀ row ∈ rows, row.event.key.origin_node.val = n.id)
    (names : ∀ row ∈ rows, row.event.kind = .TxReady →
      row.event.payload.val ∈ j.queue ∨ (image.packetIdentity row.event.payload.val).kind ≠ .data) :
    JoinOrder image n a mark j rows := by
  have before : ∀ p, known p → ¬x p → BeforeCut image (wire a mark) (rows.map Recorded.wire) p :=
    fun p is plain => call.before p is plain (whole p plain)
  have own : j.stays = true ∨ Books image (wire a false) →
      BeforeCut image (wire a mark) (rows.map Recorded.wire) a.payload.val := fun how =>
    before _ (stored how) (call.early_whole (by
      rcases how with stays | books
      · rcases joins.stays stays with came | books
        · exact .inl (congrArg kind came)
        · exact .inr books.1
      · exact .inr books.1))
  have made : ∀ p ∈ j.fresh ++ j.later, BeforeCut image (wire a mark) (rows.map Recorded.wire) p :=
    fun p mem => before p (fresh p mem).2.2 (fresh p mem).1
  have added : ∀ p ∈ j.own a ++ j.fresh, BeforeCut image (wire a mark) (rows.map Recorded.wire) p := by
    intro p mem
    rcases List.mem_append.mp mem with mine | new
    · obtain ⟨stays, rfl⟩ := Join.of_own mine
      exact own (.inl stays)
    · exact made p (List.mem_append_left _ new)
  refine ⟨fun real => call.valid real, fun p mem => ⟨added p mem, (added p mem).host call.map ids member host⟩,
    fun remote waits => ?_, fun row mem real => ⟨origins row mem, ?_⟩⟩
  · rcases joins.mem.mp waits with waits | mine | new
    · exact (on.queued n member _ waits).2 _ call.pending (.inl remote) rfl
    · rcases joins.stays (Join.of_own mine).1 with came | books
      · exact absurd (remote.symm.trans (congrArg kind came)) (by decide)
      · exact absurd (remote.symm.trans books.1) (by decide)
    · exact (fresh _ (List.mem_append_left _ new)).2.1 (issued.flying _ call.pending (.inl remote))
  · change BeforeCut image (wire a mark) (rows.map Recorded.wire) row.event.payload.val
    rcases joins.children row mem with ⟨_, _, ready | ⟨_, token | ⟨_, new | ⟨_, books, same⟩⟩⟩ | timer | ⟨_, new⟩⟩ | leaves
    · rcases names row mem ready with waits | token
      · rcases joins.mem.mp waits with waits | mine | new
        · exact before _ (call.queued n member _ waits) (call.queued_whole member host waits)
        · exact added _ (List.mem_append_left _ mine)
        · exact made _ (List.mem_append_left _ new)
      · exact call.other token
    · exact call.other (by rw [token]; decide)
    · exact made _ (List.mem_append_right _ new)
    · rw [same]; exact own (.inr books)
    · exact absurd (congrArg kind timer) real
    · exact made _ (List.mem_append_right _ new)
    · rw [leaves.carries]; exact call.other (by rw [leaves.notice]; decide)

end DispatchProof
