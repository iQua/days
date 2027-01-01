import Proof.Dispatch.OnSpec.PfcRound

/-! # Availability and eligibility for all five disciplines

FIFO, strict priority and WFQ take the first open packet in their
respective physical orders. A successful round-robin selection gives
a position among the open packets. Both tests refer to the same list. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm SwitchReady
open AdaptivePfcSpec (State)
open RailSpec (Node)
open PfcControl.SwitchRole (Traffic)

variable {k : Kept} {q w : image.SwitchQueueState} {line : List Seen}
    {st : State} {n : Node} {v : View} {via : HostArm.Paths} {id : Nat}

theorem RoundAnswer.exists_choice (answer : RoundAnswer q k line) (one : k.queues = [q])
    (order : InOrder k line) (some' : (descriptors line).filter (unpaused k) ≠ []) :
    ∃ id after, Chosen q (unpaused k) line id after := by
  cases head : servesHead q with
  | true =>
    obtain ⟨d, ds, eq⟩ := List.exists_cons_of_ne_nil some'
    have picked := order.served one (unpaused k)
    rw [← List.head?_filter, eq] at picked
    exact ⟨d.id.val, _, chosen_head one head picked.symm⟩
  | false =>
    obtain ⟨state, round⟩ : ∃ state, roundOf q.scheduler = some state := by
      cases h : q.scheduler <;> first | exact ⟨_, rfl⟩ | simp [servesHead, h] at head
    obtain ⟨v, spec, _⟩ := answer state round (by simpa [candidates] using some')
    exact ⟨_, _, chosen_round head round spec⟩

theorem RoundAnswer.open_id (answer : RoundAnswer q k line) (one : k.queues = [q])
    (order : InOrder k line) (choice : Chosen q (unpaused k) line id w) :
    id ∈ ((descriptors line).filter (unpaused k)).map (·.id.val) := by
  cases head : servesHead q with
  | true =>
    have found : selects k (unpaused k) line = some id := by
      unfold Chosen at choice
      simp only [selects, one]
      cases kind : q.scheduler <;> simp only [kind] at choice ⊢ <;> first
        | exact choice.1
        | simp [servesHead, kind] at head
    rw [← order.served one, ← List.head?_filter, ← List.head?_map] at found
    exact List.mem_of_mem_head? found
  | false =>
    obtain ⟨state, s, round, step, rfl⟩ : ∃ state s, roundOf q.scheduler = some state ∧
        RoundSpec.choose state ((descriptors line).map RoundProof.packet) (candidates k line) =
          .ok (some s) ∧ s.selected.id = id := by
      unfold Chosen at choice
      cases kind : q.scheduler <;> simp only [kind] at choice <;> first
        | (obtain ⟨state, s, round, spec, is, _⟩ := choice; exact ⟨state, s, round, spec, is⟩)
        | simp [servesHead, kind] at head
    obtain ⟨result, success, inside⟩ := answer state round (by
      intro empty; rw [empty] at step; cases step)
    cases success.symm.trans step
    obtain ⟨d, mem, eq⟩ := List.mem_map.mp inside
    exact List.mem_map.mpr ⟨d, mem, congrArg (·.id) eq⟩

theorem Reads.no_contenders (read : Reads st via n q v) (one : v.privateState.rest.queues = [q])
    (names : Identified v) (order : InOrder v.privateState.rest v.privateState.waiting)
    (answer : RoundAnswer q v.privateState.rest v.privateState.waiting)
    (credit : onCredit v.privateState.rest = false)
    (no : (disciplined via).pick v.privateState.rest v.serviceQueue v.privateState.waiting = none) :
    st.contenders n = [] := by
  rw [read.contenders one names, List.map_eq_nil_iff]
  by_contra open'
  obtain ⟨_, _, chooses⟩ := answer.exists_choice one order open'
  exact Bool.false_ne_true (credit.symm.trans (picks_chosen one chooses no).1)

theorem Reads.chosen_id (read : Reads st via n q v) (one : v.privateState.rest.queues = [q])
    (names : Identified v) (order : InOrder v.privateState.rest v.privateState.waiting)
    (answer : RoundAnswer q v.privateState.rest v.privateState.waiting)
    (choice : Chosen q (unpaused v.privateState.rest) v.privateState.waiting id w) :
    id ∈ (st.contenders n).map Traffic.payload := by
  rw [read.contenders one names, List.map_map]
  exact answer.open_id one order choice

end DispatchProof.OnSpec.Adaptive.Pause
