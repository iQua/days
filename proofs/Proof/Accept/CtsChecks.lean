import Proof.Stage.Slots
import Proof.Dispatch.Evaluate
import Proof.Accept.Images.Cts

/-! # The check of the slots accepts a compiled image

The image is that of `configs/collective_rendezvous.toml`: a ring over three hosts, whose receivers grant each chunk (clear to send), keep four
slots and copy a chunk before they grant its slot again. The theorem is about each of the 36 chunks of the three connections, with the
dependencies that the compiler gave to the grant, the data and the copy. -/

open Aeneas Aeneas.Std Result RustTime RustTime.image
open StageProof.Window

namespace DispatchProof.Accept.Cts

deriving instance DecidableEq for StagePredecessors

/-- The stages of the image with their flows. -/
def stages : List (event.FlowId × CollectiveStage) :=
  compiled.host_states.val.flatMap fun h => (h.generators.val.zip h.stages.val).filterMap fun (g, s) => s.map fun s => (g.flow, s)

/-- The tasks of one kind of a connection, in the order of its chunks. -/
def tasks (kind : RendezvousTask → Bool) (connection : ℕ) : List (event.FlowId × StageDependencies) :=
  stages.filterMap fun (f, s) => match s.role with
    | .Collective c => match c.rendezvous with
      | some p => if kind p.task ∧ p.connection.val = connection then some (f, s.dependencies) else none
      | none => none
    | .Compute _ => none

def grants : ℕ → List (event.FlowId × StageDependencies) := tasks fun | .Cts => true | _ => false
def data : ℕ → List (event.FlowId × StageDependencies) := tasks fun | .Data => true | _ => false

/-- The copy of each chunk, which waits for its data. -/
def copies (connection : ℕ) : List event.FlowId :=
  (data connection).flatMap fun d => stages.filterMap fun (f, s) => match s.role with
    | .Compute _ => if s.dependencies.inbound = .One d.1 then some f else none
    | _ => none

/-- Decide what the check compares. -/
private def allowed (d c : StageDependencies) (joins grants data copies : List Id) (slots : ℕ) : Bool :=
  let keys : StagePredecessors → List Id | .None => [] | .One k => [k] | .Join a n => joins.slice a.val (a.val + n.val)
  let fits : StagePredecessors → Bool | .Join a n => a.val + n.val ≤ joins.length | _ => true
  let prev := data.take (grants.length - slots)
  fits d.inbound && fits d.local && fits c.inbound && 0 < slots && 0 < grants.length && grants.length ≤ data.length &&
    grants.length ≤ 4294967295 && data.length ≤ 4294967295 && copies.length = data.length && copies ≠ [] &&
    (lastWindow grants slots).isSublist (keys d.inbound) &&
    (grants.length ≤ slots || (c.inbound = .None && (match c.local with | .One k => copies[prev.length - 1]? = some k | _ => false) &&
      (lastWindow prev 1).isSublist (keys d.local)))

private theorem accepts {d c : StageDependencies} {joins : Table} {grants data copies : List Id} {slots : Usize}
    (yes : allowed d c joins.val grants data copies slots.val = true) :
    validate.rendezvous.window d c joins (Small.lit grants) (Small.lit data) (Small.lit copies) slots = ok true := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isSublist_iff_sublist, and_assoc] at yes
  obtain ⟨di, dl, ci, positive, some', size, small, small', same, copied, own, reuse⟩ := yes
  have gv := Small.lit_val grants (Nat.ble_eq_true_of_le small)
  have dv := Small.lit_val data (Nat.ble_eq_true_of_le small')
  have cv := Small.lit_val copies (Nat.ble_eq_true_of_le (same ▸ small'))
  have fits {p : StagePredecessors} (h : (match p with | .Join a n => decide (a.val + n.val ≤ joins.val.length) | _ => true) = true) : Fits joins p := by
    cases p <;> simp_all [Fits]
  obtain ⟨b, run, rule⟩ := window_spec d c joins (Small.lit grants) (Small.lit data) (Small.lit copies) slots (fits di) (fits dl) (fits ci) positive
    (by rw [gv]; exact some') (by rw [gv, dv]; exact size) (.inr (by rw [cv, dv]; exact same))
  rw [run]
  refine congrArg ok (rule.mpr ?_)
  rw [gv, dv, cv]
  have read (p : StagePredecessors) : (match p with | .None => [] | .One k => [k] | .Join a n => joins.val.slice a.val (a.val + n.val)) = keys joins p := by
    cases p <;> rfl
  rw [read] at own reuse
  refine ⟨own, fun late => ?_⟩
  rcases reuse with first | ⟨none', one, sent⟩
  · omega
  refine ⟨?_, sent⟩
  rw [released, ite_eq_right copied]
  refine ⟨none', ?_⟩
  cases is : c.local with
  | One k => rw [is] at one; exact ⟨k, rfl, by simpa using one⟩
  | None => rw [is] at one; simp at one
  | Join a n => rw [is] at one; simp at one

/-- **The validator accepts the waits of each chunk.** The grants up to the chunk are those that the loop of `fold` passes. -/
theorem windows : ∀ connection < 3, ∀ i < 12, ∀ d ∈ (data connection)[i]?, ∀ c ∈ (grants connection)[i]?,
    validate.rendezvous.window d.2 c.2 compiled.stage_joins.deref (Small.lit (((grants connection).map (·.1)).take (i + 1)))
      (Small.lit ((data connection).map (·.1))) (Small.lit (copies connection)) 4#usize = ok true := by
  have all : ∀ connection < 3, ∀ i < 12, ∀ d ∈ (data connection)[i]?, ∀ c ∈ (grants connection)[i]?,
    allowed d.2 c.2 compiled.stage_joins.deref.val (((grants connection).map (·.1)).take (i + 1)) ((data connection).map (·.1)) (copies connection) 4 = true := by
    decide +kernel
  exact fun connection a i b d x c y => accepts (all connection a i b d x c y)

/-- Each connection has twelve chunks, so `windows` is about 36 of them. -/
theorem chunks : ∀ connection < 3, (data connection).length = 12 ∧ (grants connection).length = 12 ∧ (copies connection).length = 12 := by decide +kernel

end DispatchProof.Accept.Cts
