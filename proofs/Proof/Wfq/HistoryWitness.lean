import Proof.Wfq.History
import Proof.Wfq.ServiceWitness

/-! Both classes have a maximum still waiting at the unedited cut.
No previous departure is needed to explain either class. The pending
bypass of 54 occurs in the following service step. -/
namespace WfqWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open WfqProof WfqProof.History alloc.vec

private def desc (i : PayloadId) := (description i).1
private def flow (others : FlowId → FlowDescriptor) (i : PayloadId) : FlowDescriptor :=
  {others (desc i).flow with
    id := (desc i).flow
    priority := (description i).2
    feedback_priority := (description i).2}

private def read (others : FlowId → FlowDescriptor) (i : PayloadId) := do
  let priority ← (flow others i).packet_priority (desc i).kind
  ok (desc i, priority)
private def control (managed : Nat → Bool) (i : U8) := ok (managed i.val)

private def left := Slice.from waiting applies.length
private def right := Slice.from ([] : List PayloadId) (Nat.zero_le _)

private theorem noDebt {r : Reply} (h : project r = .ok none) : r = .Ok none := by
  cases r with
  | Err err => cases err <;> cases h
  | Ok v => cases v <;> first | rfl | cases h

/-- The result is independent of route control, departures so far
and fields of the flow descriptors not read at this boundary. -/
theorem history_applies (others : FlowId → FlowDescriptor) (managed : Nat → Bool)
    (departures : U64) :
    validate.wfq.bypassed_priorities arithmetic entries (BuiltinFn _ _) (BuiltinFn _ _)
      initialState (some 199#u64) (left, right) (read others) (control managed) departures =
      ok (.Ok none) := by
  have ids : left.val ++ right.val = waiting := by simp [left, right]
  obtain ⟨r, call, out⟩ := bypassed_priorities_refines
    (read := BuiltinFn _ _) (ctx := read others) (ctrl := BuiltinFn _ _) (links := control managed)
    (busy := some 199#u64) (s := initialState) (controlled := managed)
    arithmetic_exact table_exact left right (by rw [ids]; exact applies.live)
    desc (flow others) (by
      intro i _
      refine ⟨?_, rfl, ?_, rfl⟩ <;> simp [desc, flow, description] <;> split <;> simp)
    (by intro _ _; rfl) departures
  rw [call]
  apply congrArg Result.ok
  apply noDebt
  rw [ids] at out
  rw [out]
  let view := resident id initialState desc (flow others)
  have maxima : ∀ c, c ∈ ([0,1] : List Nat) →
      WfqSpec.skipped (some (view 199#u64)) (waiting.map view) c = 0 := by
    intro c hc
    simp at hc
    unfold WfqSpec.skipped
    apply ite_eq_left
    rw [List.any_eq_true]
    rcases hc with rfl | rfl
    · refine ⟨view 90#u64, List.mem_map.mpr ⟨90#u64, by decide, rfl⟩, ?_⟩
      simp only [view, resident, initialState, clock, tags, classId, weights, Vec.from_val]
      decide +kernel
    · refine ⟨view 253#u64, List.mem_map.mpr ⟨253#u64, by decide, rfl⟩, ?_⟩
      simp only [view, resident, initialState, clock, tags, classId, weights, Vec.from_val]
      decide +kernel
  have classes : List.range initialState.weights.val.length = [0,1] := by rfl
  simp [WfqSpec.history, classes, view, WfqSpec.outstanding,
    show WfqSpec.skipped (some (view 199#u64)) (waiting.map view) 0 = 0 from maxima _ (by simp),
    show WfqSpec.skipped (some (view 199#u64)) (waiting.map view) 1 = 0 from maxima _ (by simp)]
  rfl

theorem witnessed {c : Capture} (h : c = captured) :
    Realized c ∧ (∀ wake, Continued wake) ∧
    ∀ others managed departures,
      validate.wfq.bypassed_priorities arithmetic entries (BuiltinFn _ _) (BuiltinFn _ _)
        initialState (some 199#u64) (left, right) (read others) (control managed) departures =
        ok (.Ok none) :=
  ⟨h.symm ▸ applies, service_applies, history_applies⟩

end WfqWitness
