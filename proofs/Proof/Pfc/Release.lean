import Proof.Pfc.Traversal
import Proof.Pfc.Receive
import Proof.Pfc.Issue

/-! Relating the controller edge, the sender inventory and the ordered
child stream to the same host step. -/
namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.scalar
open EventProof (Children)
open LeanGuard.Days.Semantics

abbrev Generators := stage_index.ProbedTable FlowGeneratorState

def proposal (p : Port) (f : Frame) (stop : Nat) (pairs : List Pair) : Step :=
  step (.host stop (pairs.map Pair.parked)) p f

/-- Discharging a class removes only that class from the parked inventory.
The list of restart queries in the proposal agrees with the state and
trace specification, even for ticks past the inclusive stop. -/
theorem proposal_resumes (p : Port) (f : Frame) (stop : Nat) (pairs : List Pair) :
    (proposal p f stop pairs).resumes = (effects p f stop pairs).map Effect.restart := by
  simp [proposal, step, restartPairs, List.filter_map, effects, affected,
    Function.comp_def, Pair.resume]

theorem armed (rows : List Restart) :
    rows.filterMap scheduled =
      (rows.filter Restart.armed).map fun r => Request.timer r.tick r.pair.token := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases h : r.armed <;> simp [scheduled, h, ih]

theorem all_fit {es : List Effect} (h : (es.map Effect.restart).find?
    (fun r => decide (maxWord < r.tick)) = none) :
    es.takeWhile (fun e => decide (e.restart.tick ≤ maxWord)) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases fits : e.restart.tick ≤ maxWord
    · simp [Nat.not_lt_of_ge fits] at h
      simp [fits, ih (by simpa using h)]
    · simp [Nat.lt_of_not_ge fits] at h

/-- The host row, consumed descriptor and service opportunity survive a
failed restart. A grid error discards the pending rows and leaves the child
buffer intact. Origin exhaustion keeps the rows and the exact child prefix. -/
structure Output (parent : event.Event) (p : Port) (f : Frame) (stop : Nat) (pairs : List Pair)
    (table : Generators) (seq : U64) (children : Children) (actual : pfc.resume.HostStep)
    (final : Generators) (out : Children) : Prop where
  record : Switch.RecordView actual.record (proposal p f stop pairs).record
  terminal : actual.terminal.val = f.payload
  ready : actual.ready = (proposal p f stop pairs).port.ready
  drained : actual.drained = released p f
  result :
    let s := proposal p f stop pairs
    let done := (effects p f stop pairs).takeWhile fun e => decide (e.restart.tick ≤ maxWord)
    ∃ written, Applied parent table.items.val done written final.items.val ∧
      match s.resumes.find? (fun r => decide (maxWord < r.tick)) with
      | some bad => actual.records.val = [] ∧ out = children ∧ actual.cursor = seq ∧
          ∃ id : event.FlowId, id.val = bad.pair.flow ∧
            actual.result = .Err (.GeneratorTimeOverflow id)
      | none => actual.records.val = written ∧
          Issued parent seq children s.children actual.result actual.cursor out

variable {p : Port} {f : Frame} {stop : Nat} {pairs : List Pair}
  {parent : event.Event} {seq : U64} {children out : Children}
  {actual : pfc.resume.HostStep} {table final : Generators}

/-- Interpreting the physical clear of a single class gives exactly the
remaining inventory of the specification. -/
theorem Output.remaining (h : Output parent p f stop pairs table seq children actual final out) :
    (proposal p f stop pairs).owner = .host stop
      ((pairs.filter fun q => !(actual.drained && q.parked.priority == f.header.priority)).map
        Pair.parked) := by
  simp [proposal, step, restartPairs, h.drained, List.filter_map, Function.comp_def]

theorem Output.exit (h : Output parent p f stop pairs table seq children actual final out)
    (cursor : seq.val = p.cursor) :
    let s := proposal p f stop pairs
    match s.failure with
    | none => actual.result = .Ok () ∧ actual.cursor.val = s.port.cursor ∧
        ∃ suffix, out.val = children.val ++ suffix ∧
          suffix.map (fun e => EventProof.wire e false) = s.children
    | some .origin => actual.result = .Err (.OriginSequenceOverflow parent.target) ∧
        actual.cursor.val = maxWord ∧ ∃ suffix, out.val = children.val ++ suffix ∧
          suffix.map (fun e => EventProof.wire e false) = s.children.take (maxWord - p.cursor)
    | some (.tick id) => ∃ flow : event.FlowId, flow.val = id ∧
        actual.result = .Err (.GeneratorTimeOverflow flow) := by
  let s := proposal p f stop pairs
  have count : s.port.cursor = p.cursor + s.children.length := rfl
  obtain ⟨_, _, run⟩ := h.result
  dsimp only
  rw [Step.failure]
  split at run
  · rename_i _ bad
    rw [bad]
    exact run.2.2.2
  · rename_i good
    rw [good]
    have issued := run.2
    unfold Issued at issued
    rw [cursor] at issued
    split at issued
    · rename_i fits
      rw [ite_eq_right (Nat.not_lt_of_ge (count.symm ▸ fits))]
      exact issued
    · rename_i full
      rw [ite_eq_left (show maxWord < s.port.cursor by rw [count]; exact Nat.lt_of_not_ge full)]
      exact issued

end PfcControl.Host
