import Proof.Pfc.Control
import DaysExecutor.Execution

namespace PfcControl

open DaysExecutor

theorem failure_none_iff (s : Step) :
    s.failure = none ↔ (∀ r ∈ s.resumes, r.tick ≤ maxWord) ∧ s.port.cursor ≤ maxWord := by
  have fits : (s.resumes.find? fun r => maxWord < r.tick) = none ↔
      ∀ r ∈ s.resumes, r.tick ≤ maxWord := by
    simp [List.find?_eq_none]
  rw [← fits, Step.failure]
  split <;> simp_all

theorem issue_length (f : Frame) (seq : Nat) (rs : List Request) :
    (issue f seq rs).length = rs.length := by
  induction rs generalizing seq with
  | nil => rfl
  | cons r rs ih => simp [issue, ih]

/-- A stopped restart has a sender row but consumes no origin number. -/
theorem cursor_after (o : Owner) (p : Port) (f : Frame) :
    let s := step o p f
    s.port.cursor = p.cursor + (wake p f).toList.length +
      (s.resumes.filter Restart.armed).length := by
  simp [step, issue_length, requests, Nat.add_assoc]

/-- The ready event, if requested, is the first child, followed by
precisely the armed timers in the original row order. -/
theorem child_sequence (o : Owner) (p : Port) (f : Frame) :
    let s := step o p f
    s.children.map (fun e => (e.kind, e.payload, e.key.timeNs)) =
      (wake p f).toList.map (fun id => (EventKind.txReady, id, f.now)) ++
      (s.resumes.filter Restart.armed).map (fun r => (.pacingTimer, r.pair.token, r.tick)) := by
  let body := fun e : Event => (e.kind, e.payload, e.key.timeNs)
  let item : Request → EventKind × Nat × Nat
    | .ready id => (.txReady, id, f.now)
    | .timer t id => (.pacingTimer, id, t)
  have ordered (rs : List Request) (seq : Nat) :
      (issue f seq rs).map body = rs.map item := by
    induction rs generalizing seq with
    | nil => rfl
    | cons r rs ih => cases r <;> simp only [issue, List.map_cons, ih] <;> rfl
  change (issue f p.cursor (requests (wake p f) (step o p f).resumes)).map body = _
  rw [ordered, requests, List.map_append, List.map_map, List.map_map]
  rfl

/-- Invert membership without assuming that any timer is armed. -/
theorem child_source (o : Owner) (p : Port) (f : Frame) (e : Event)
    (he : e ∈ (step o p f).children) :
    (wake p f = some e.payload ∧ e.kind = .txReady ∧ e.key.timeNs = f.now) ∨
      ∃ r ∈ (step o p f).resumes, r.armed ∧ e.kind = .pacingTimer ∧
        e.payload = r.pair.token ∧ e.key.timeNs = r.tick := by
  have body := List.mem_map_of_mem
    (f := fun a : Event => (a.kind, a.payload, a.key.timeNs)) he
  rw [child_sequence, List.mem_append] at body
  simp only [List.mem_map, Option.mem_toList, Prod.mk.injEq, List.mem_filter] at body
  rcases body with ⟨id, ready, kind, token, now⟩ | ⟨r, ⟨mem, armed⟩, kind, token, tick⟩
  · exact .inl ⟨token ▸ ready, kind.symm, now.symm⟩
  · exact .inr ⟨r, mem, armed, kind.symm, token.symm, tick.symm⟩

private theorem issue_origin (f : Frame) (seq : Nat) (rs : List Request) :
    ChildrenUseOriginSequence f.node seq (issue f seq rs) := by
  induction rs generalizing seq with
  | nil => trivial
  | cons r rs ih =>
    rw [issue, ChildrenUseOriginSequence]
    exact ⟨by cases r <;> rfl, by cases r <;> rfl, ih _⟩

theorem step_origin (o : Owner) (p : Port) (f : Frame) :
    ChildrenUseOriginSequence f.node p.cursor (step o p f).children :=
  issue_origin f p.cursor (requests (wake p f) (step o p f).resumes)

end PfcControl
