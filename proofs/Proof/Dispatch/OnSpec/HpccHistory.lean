import Proof.Dispatch.HpccFeedback

/-! # The telemetry that a host keeps for an HPCC sender

HPCC compares the telemetry of an acknowledgment with the telemetry that it read last. The host keeps the last one for each
flow (`Remembers`). The shipped look-up finds the entry of the flow and writes the new telemetry in its place. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The host keeps `old` as the last telemetry of the flow**, and `link'` is its link with `new` in the place of `old`. -/
def Remembers (link : Option image.HostPfcState) (flow : event.FlowId) (old new : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (link' : Option image.HostPfcState) : Prop :=
  ∃ (l : image.HostPfcState) (extra : image.HostLinkExtra) (s : hpcc.HostHpccState) (i : Usize) (e : hpcc.HpccSenderHistory),
    let s' := { s with histories := s.histories.set i { e with entries := new } }
    link = some l ∧ link' = some { l with extra := some extra } ∧
    (l.extra = some (.Hpcc s) ∧ extra = .Hpcc s' ∨ ∃ c, l.extra = some (.CreditHpcc c s) ∧ extra = .CreditHpcc c s') ∧
    s.histories.val[i.val]? = some e ∧ e.flow = flow ∧ e.entries = old

/-- The search for the entry of a flow finds an entry of this flow. -/
theorem history_found {histories : Slice hpcc.HpccSenderHistory} {flow : event.FlowId} :
    ∀ (n : Nat) (i : Usize), histories.val.length - i.val = n → ∀ j, hpcc.history_index_loop histories flow i = ok (some j) →
      ∃ e, histories.val[j.val]? = some e ∧ e.flow = flow := by
  intro n
  induction n with
  | zero =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_right (by omega)] at run
    cases same run
  | succ n ih =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_left (by omega)] at run
    obtain ⟨e, read, run⟩ := bound run
    have at' : histories.val[i.val]? = some e := by
      unfold Slice.index_usize at read
      rw [Slice.getElem?_Usize_eq] at read
      split at read
      · simp at read
      · rename_i x here; rw [same read] at here; exact here
    split at run
    · rename_i mine; cases same run; exact ⟨e, at', mine⟩
    · split at run
      · cases same run
      · obtain ⟨k, next, run⟩ := bound run
        have value : k.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [next] at this
          simpa using this.2.1
        exact ih k (by omega) j run

/-- **The shipped look-up** reads this entry, and what it gives back writes it. -/
theorem remembered {link : Option image.HostPfcState} {flow : event.FlowId} {old new : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {back} (run : scalar.host.hpcc_history link flow = ok (some old, back)) : Remembers link flow old new (back (some new)) := by
  unfold scalar.host.hpcc_history at run
  rcases link with _ | ⟨x, y, _ | (_ | s | ⟨c, s⟩)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals try cases (Prod.mk.inj (same run)).1
  all_goals
    obtain ⟨o, find, run⟩ := bound run
    cases o with
    | none => cases (Prod.mk.inj (same run)).1
    | some position =>
    obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
    unfold hpcc.history_index at find
    obtain ⟨e, at', mine⟩ := history_found _ 0#usize rfl position find
    rw [show s.histories.deref.val = s.histories.val from by simp [alloc.vec.Vec.deref]] at at'
    have ⟨here, write⟩ : entry = e ∧ ∀ v, put v = s.histories.set position v := by
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
      have this := same (take.symm.trans (StoreProof.vindex_mut s.histories position inside))
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.trans value, fun v => congrFun this.2 v⟩
    have done := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at done
    obtain ⟨kept, given⟩ := done
    subst here
    rw [← given]
    first
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inl ⟨rfl, rfl⟩, at', mine, kept⟩
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inr ⟨c, rfl, rfl⟩, at', mine, kept⟩

end DispatchProof.OnSpec
