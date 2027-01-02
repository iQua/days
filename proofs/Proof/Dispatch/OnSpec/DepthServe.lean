import Proof.Dispatch.OnSpec.DepthDebit
import Proof.Dispatch.OnSpec.DepthPfc
import Proof.Dispatch.OnSpec.PortReady
import Proof.Dispatch.OnSpec.PortEnds

/-! # A wake or a completion preserves port occupancy accounting -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly

variable {st : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {ps : List PortRow} {j : Nat} {a : Raw}

theorem BalancedPorts.ready (before : BalancedPorts st) (input : PortPairs st) (output : PortPairs res.nextState)
    (layout : st.privateState.layout = some ps) (beside : Neighbours st res.nextState ps j)
    (wake : PortReady a st res ps j) : BalancedPorts res.nextState := by
  apply before.update input output layout beside
  intro qs write w lookup
  obtain ⟨p, found, _, move⟩ := wake
  have here := before ps layout j p found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rcases move with ⟨_, _, done, waiting, rest, _⟩ |
      ⟨i, payload, bit, q, u, time, d, one, _, at', wait, done, waiting, start, _⟩
  · rw [Option.some.inj (write.symm.trans done)] at lookup ⊢
    rw [List.getElem?_set_self inside] at lookup
    cases Option.some.inj lookup
    rw [waiting, rest, same_interval (w := {p with wake := false}) found rfl]
    exact here
  · have update := Option.some.inj (write.symm.trans done)
    rw [update, List.getElem?_set_self inside] at lookup
    cases Option.some.inj lookup
    have fits := (List.getElem?_eq_some_iff.mp at').1
    rw [update, waiting, interval_erase found (input.bound layout j)
      (input.line layout found) (List.length_eraseIdx_of_lt fits) fits]
    rcases start with ⟨_, picked, rest⟩ | ⟨low, _, p0, p1, lane, _, _, which, _, _, rest⟩
    · rw [rest]; exact here.picked one picked wait
    · have empty : Completion.high q.pfc = [] := by
        simp only [SwitchArm.headers, one] at low
        exact List.length_eq_zero_iff.mp low
      obtain ⟨m, read, size⟩ := here.low one empty
      obtain ⟨left, debited, total⟩ := debit_data wait read size
      rw [rest]
      exact here.updated one which empty (after := u) (p' := p1) rfl left debited total

theorem BalancedPorts.completed (before : BalancedPorts st) (input : PortPairs st) (output : PortPairs res.nextState)
    (layout : st.privateState.layout = some ps) (beside : Neighbours st res.nextState ps j)
    (end_ : PortEnds a st res ps j) : BalancedPorts res.nextState := by
  apply before.update input output layout beside
  intro qs write w lookup
  obtain ⟨p, reserve, found, _, done, waiting, step⟩ := end_
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have update := Option.some.inj (write.symm.trans done)
  rw [update, List.getElem?_set_self inside] at lookup
  cases Option.some.inj lookup
  rw [update, waiting, same_interval (w := p.finish reserve) found rfl]
  have here := before ps layout j p found
  rcases step with ⟨q, _, after, _, _, one, _, _, change, _⟩ | ⟨_, change⟩
  · change res.nextState.privateState.rest.focus j =
      {st.privateState.rest.focus j with queues := [{q with scheduler := .WeightedFairQueue after}]} at change
    change (st.privateState.rest.focus j).queues = [q] at one
    obtain ⟨q', old, totals⟩ := here
    cases List.singleton_inj.mp (old.symm.trans one)
    rw [change]
    exact ⟨_, rfl, totals⟩
  · change res.nextState.privateState.rest.focus j = st.privateState.rest.focus j at change
    rw [change]
    exact here

end DispatchProof.OnSpec
