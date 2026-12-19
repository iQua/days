import Proof.Pfc.ReceptionEffects
import Proof.Pfc.Preservation

/-! Exact child and observation prefixes of a proposed control step,
including the two word exhaustion paths. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)

structure Numbered (p : Port) (s : Step) (children out : Children) (last : U64) : Prop where
  cursor : last.val = (committed p s).cursor
  children : ∃ suffix, out.val = children.val ++ suffix ∧
    suffix.map (fun e => wire e false) = emitted p s

def switchReceipt (x : pfc.Step) : pfc.reception.Receipt :=
  ⟨x.record, alloc.vec.Vec.new _, x.terminal, x.emission⟩

def hostReceipt (x : pfc.resume.HostStep) : pfc.reception.Receipt :=
  ⟨x.record, x.records, x.terminal, x.result⟩

variable {p : Port} {f : Frame} {parent : Event} {children out : Children}

theorem switch_prefix {q : pfc.Waiting} {actual : pfc.Step}
    (h : Switch.Output p f q children actual out) :
    Prepared (switchReceipt actual) (step .switch p f) [] ∧
      Numbered p (step .switch p f) children out actual.cursor := by
  let s := step .switch p f
  have count : s.port.cursor = p.cursor + s.children.length := rfl
  have one : s.children.length ≤ 1 := by
    simp only [s, step, issue_length, restartPairs, requests]
    cases wake p f <;> simp
  have run := h.emitted
  unfold Switch.Issued at run
  generalize failure : s.failure = fail
  change Prepared (switchReceipt actual) s [] ∧ Numbered p s children out actual.cursor
  cases fail with
  | none =>
    change (step .switch p f).failure = none at failure
    simp only [failure] at run
    obtain ⟨done, cursor, events⟩ := run
    refine ⟨⟨h.record, h.terminal, by simp [s, failure, switchReceipt, alloc.vec.Vec.new],
      by simpa only [s, failure, Option.map_none, Exit, switchReceipt] using done⟩,
      by simp only [s, committed, emitted, failure]; exact cursor,
      by simpa only [s, emitted, failure] using events⟩
  | some err =>
    change (step .switch p f).failure = some err at failure
    cases err with
    | tick => simp [failure] at run
    | origin =>
      simp only [failure] at run
      obtain ⟨error, cursor, unchanged⟩ := run
      have full : maxWord < s.port.cursor := by
        change s.failure = some .origin at failure
        unfold Step.failure at failure
        split at failure
        · contradiction
        · split at failure <;> simp_all only [reduceCtorEq]
      have len : maxWord - p.cursor = 0 := by omega
      have empty : emitted p s = [] := by simp [s, emitted, failure, len]
      refine ⟨⟨h.record, h.terminal, ?_, ?_⟩, ?_, [] , ?_, ?_⟩
      · simp [s, failure, switchReceipt, alloc.vec.Vec.new]
      · simp only [s, failure, Option.map_some, Exit, switchReceipt]
        exact error
      · simp [committed, empty, cursor]
      · simp [unchanged]
      · simp [empty]

private theorem applied_bound {before after : List FlowGeneratorState}
    {es : List Host.Effect} {written : List Row}
    (h : Host.Applied parent before es written after) :
    written.length ≤ 2 * es.length := by
  induction h with
  | nil => simp
  | @cons s e g t rows es rest final entry write tail ih =>
    obtain ⟨_, _, _, _, _, _, changes, _, _, _, _, _, _, _, _, _, _, _, _, _, rate, eq⟩ := write
    have bound : changes.length ≤ 1 := by
      unfold Host.RateRows at rate
      split at rate
      · obtain ⟨_, _, rfl⟩ := rate
        simp
      · simp [rate]
    rw [eq, List.length_append, List.length_append, List.length_singleton, List.length_cons]
    omega

variable {stop : Nat} {qs : List Host.Pair} {seq : U64} {table final : Host.Generators}
  {actual : pfc.resume.HostStep}

/-- A grid failure retains only the installed sender prefix and the control
row. An origin failure keeps all sender rows and the fitting child prefix. -/
theorem host_prefix
    (h : Host.Output parent p f stop qs table seq children actual final out)
    (cursor : seq.val = p.cursor) (node : parent.target.val = f.node) :
    let plan := Host.proposal p f stop qs
    let done := (Host.effects p f stop qs).takeWhile fun e => decide (e.restart.tick ≤ maxWord)
    ∃ written, Host.Applied parent table.items.val done written final.items.val ∧
      Prepared (hostReceipt actual) plan written ∧
      Numbered p plan children out actual.cursor ∧ actual.records.val.length ≤ 2 * qs.length := by
  let plan := Host.proposal p f stop qs
  let done := (Host.effects p f stop qs).takeWhile fun e => decide (e.restart.tick ≤ maxWord)
  have count : plan.port.cursor = p.cursor + plan.children.length := rfl
  have size : done.length ≤ qs.length := by
    unfold done
    apply (List.takeWhile_prefix _).length_le.trans
    simp only [Host.effects, List.length_map, Host.affected]
    exact List.length_filter_le _ _
  obtain ⟨written, applied, run⟩ := h.result
  have bound : written.length ≤ 2 * qs.length := (applied_bound applied).trans (Nat.mul_le_mul_left _ size)
  refine ⟨written, applied, ?_⟩
  change Prepared (hostReceipt actual) plan written ∧
    Numbered p plan children out actual.cursor ∧ actual.records.val.length ≤ _
  split at run
  · rename_i bad lookup
    obtain ⟨rows, unchanged, stayed, problem⟩ := run
    have failure : plan.failure = some (.tick bad.pair.flow) := by
      rw [Step.failure, show plan = Host.proposal p f stop qs from rfl, lookup]
    refine ⟨⟨h.record, h.terminal, ?_, ?_⟩, ⟨?_, [], ?_, ?_⟩, ?_⟩
    · simp [failure, hostReceipt, rows]
    · simpa only [failure, Option.map_some, Exit, hostReceipt] using problem
    · simp [committed, emitted, failure, stayed, cursor]
    · simp [unchanged]
    · simp [emitted, failure]
    · simp [rows]
  · rename_i lookup
    obtain ⟨rows, issued⟩ := run
    have failure : plan.failure = if p.cursor + plan.children.length > maxWord then
        some .origin else none := by
      rw [Step.failure, count, show plan = Host.proposal p f stop qs from rfl, lookup]
    unfold Host.Issued at issued
    rw [cursor] at issued
    split at issued
    · rename_i fits
      obtain ⟨done, advance, events⟩ := issued
      rw [ite_eq_right (Nat.not_lt_of_ge fits)] at failure
      refine ⟨⟨h.record, h.terminal, ?_, ?_⟩, ⟨?_, ?_⟩, rows.symm ▸ bound⟩
      · simp [failure, hostReceipt, rows]
      · simpa only [failure, Option.map_none, Exit, hostReceipt] using done
      · simpa only [committed, emitted, failure] using advance
      · simpa only [emitted, failure] using events
    · rename_i exhausted
      obtain ⟨error, advance, events⟩ := issued
      rw [ite_eq_left (Nat.lt_of_not_ge exhausted)] at failure
      have fits : p.cursor ≤ maxWord := cursor ▸ U64.le_max seq
      refine ⟨⟨h.record, h.terminal, ?_, ?_⟩, ⟨?_, ?_⟩, rows.symm ▸ bound⟩
      · simp [failure, hostReceipt, rows]
      · rw [failure]
        exact ⟨parent.target, node, error⟩
      · simp only [committed, emitted, failure, List.length_take, advance]
        change ¬p.cursor + plan.children.length ≤ maxWord at exhausted
        omega
      · simpa only [emitted, failure] using events

end PfcControl.Reception
