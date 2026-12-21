import Proof.Dispatch.Production

/-! # The live suffix and the externally visible event order -/

namespace DispatchProof

open Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}
    {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)}

/-- Membership in physical storage. Bucket order, spare capacity and
    the choice of promotion buffer are unobservable. -/
def stored (c : Containers H M A) (q : Queue H M) (e : Event) : Prop :=
  match q with
  | .Small s => e ∈ (c.store.hs s.heap).map (project c.marks) ∨
      e ∈ (c.store.ts s.timers).map (project c.marks)
  | .Radix r => e ∈ (c.store.hs r.current).map (project c.marks) ∨
      e ∈ (c.store.ts r.timers).map (project c.marks) ∨
      ∃ (i : Nat) (h : i < r.buckets.val.length),
        e ∈ (r.buckets.val[i]'h).val.map (project c.marks)

theorem contains {pending : List Event} (model : c.store.models c.marks q pending) (e : Event) :
    stored c q e ↔ e ∈ pending := by
  obtain ⟨layout, view, valid⟩ := model
  rw [← valid.perm.mem_iff]
  cases q with
  | Small s =>
    change layout = c.store.small c.marks s at view
    simp [stored, view, Store.small, Layout.contents]
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    simp only [stored, Store.radix, Layout.contents, List.mem_append]
    apply or_congr_right
    apply or_congr_right
    constructor
    · rintro ⟨i, hi, hit⟩
      exact List.mem_map.mpr ⟨(i, e),
        (mem_bin xs i e).mp ((placed.bins i hi).mem_iff.mp hit), rfl⟩
    · intro hit
      obtain ⟨⟨i, x⟩, mem, rfl⟩ := List.mem_map.mp hit
      have lt : i < 64 := placed.bound mem
      have hi : i < r.buckets.val.length := by simpa using lt
      exact ⟨i, hi, (placed.bins i hi).mem_iff.mpr ((mem_bin xs i x).mpr mem)⟩

/-- Container interface of the final sorted export and shrink. It is
    stated over physical storage without mentioning the semantic state. -/
def Export (c : Containers H M A) (last : Queue H M) (out : List Raw) : Prop :=
  CanonicalPending (out.map (project c.marks)) ∧
    ∀ e, e ∈ out.map (project c.marks) ↔ stored c last e

theorem Execution.completed
    (execution : Execution c d image body v q before x y last final log frames after)
    (init : InitialMachine image before) {out : List Raw} (saved : Export c last out) :
    Completed image (graph body) d.cut before after
      (log.map (Visit.view c)) (out.map (project c.marks)) := by
  refine ⟨init, frames, execution.serial, execution.batches,
    canonicalPending_eq_of_mem_iff saved.1 execution.pending.machine.1 ?_⟩
  exact fun e => (saved.2 e).trans (contains execution.pending.model e)

/-- Read the edges directly from the callback batches, independently
    of the handler witnesses in the abstract trace. -/
def Visit.edges (c : Containers H M A) (visit : Visit H M X) : List (Event × Event) :=
  (visit.view c).2.map (fun child => ((visit.view c).1, child))

theorem Execution.edges
    (execution : Execution c d image body v q before x y last final log frames after) :
    log.flatMap (Visit.edges c) = frames.flatMap Frame.edges := by
  let pairs := fun o : Observation => o.2.map (fun child => (o.1, child))
  have eq := congrArg (List.flatMap pairs) execution.batches
  rw [List.flatMap_map, List.flatMap_map] at eq
  exact eq

end DispatchProof
