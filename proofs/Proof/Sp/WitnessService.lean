import Proof.Sp.WitnessArrival
import Proof.Sp.Service
import Proof.Sp.Schedule
import Proof.Pfc.SwitchWitnessWake

/-! Both service cuts start with four departures and the same local
sequence number. Each completion emits a wake at that origin. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Sp.Semantics (SchedulerState)
open PfcControl PfcControl.Switch PfcControl.SwitchRole
open PfcControl.Switch.Witness (empty)

theorem wake {e : Event} {p : Port} {out : FinishResult} (id : PayloadId)
    (view : CompletionView e p (some e.payload) 4#u64 (.Ok ()) out)
    (phase : e.key.phase.val = DaysExecutor.eventPhase .txComplete)
    (selected : SwitchRole.completion p = some id.val) :
    out = (.Ok (some id), none, true, 5#u64) ∧
    ∃ after, pfc.egress.Suffix.emit (.Wake (some id)) e 15#u64 empty =
        ok (.Ok (), 16#u64, after) ∧
      Appended empty after ((Suffix.wake (some id.val)).events (EventProof.wire e false) 15) := by
  obtain ⟨status, busy, pending, n⟩ := out
  have actual := view
  simp only [CompletionView, ↓reduceIte, release, selected, Option.isSome_some, Bool.or_true,
    show (4#u64).val ≠ maxWord by decide, Option.map_eq_none_iff] at actual
  obtain ⟨rfl, rfl, token, rfl, value, next⟩ := actual
  have number : n = 5#u64 := UScalar.eq_of_val_eq next
  have same : token = some id := by
    cases token
    · cases value
    · exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj value))
  subst token n
  obtain ⟨result, cursor, after, emit, issued⟩ :=
    view.emit phase 15#u64 empty (by change 0 + 2 ≤ Usize.max; scalar_tac)
  rw [selected] at issued
  have done : result = .Ok () := issued.verdict
  have seq : cursor = 16#u64 := UScalar.eq_of_val_eq issued.cursor
  subst result cursor
  exact ⟨rfl, after, emit, issued.append⟩

theorem configured_pair (a b : Nat) {st : SchedulerState} (count : st.classCount = 2)
    (entries : st.priorities = ((∅ : Std.HashMap Nat Nat).insert 0 a).insert 1 b) :
    SpSpec.Config [a, b] st := by
  refine ⟨.inr count, ?_⟩
  intro k v h
  simp only [entries, Std.HashMap.getElem?_insert] at h
  by_cases zero : k = 0
  · subst k
    simpa using h
  by_cases one : k = 1
  · subst k
    simpa using h
  simp [Ne.symm zero, Ne.symm one] at h

theorem transmitted (l : LinkDescriptor) (start deadline : U64)
    (rate : (TimeProof.link l).rateBps ≠ 0)
    (serial : DaysExecutor.serializationTimeNs (1000#u64).val (TimeProof.link l).rateBps = 1000)
    (total : DaysExecutor.linkArrivalTimeNs (TimeProof.link l) start.val (1000#u64).val =
      deadline.val) :
    l.arrival_time_ns start 1000#u64 = ok (.Ok deadline) := by
  have h := TimeProof.arrival_time_ns_refines l start 1000#u64
  have fits : ¬ U64.max < 1000 := by scalar_tac
  have due : ¬ U64.max < deadline.val := by scalar_tac
  rw [serial, total, TimeProof.Refines, ite_eq_right rate, ite_eq_right fits, ite_eq_right due] at h
  obtain ⟨n, run, eq⟩ := h
  have t : n = deadline := UScalar.eq_of_val_eq eq
  exact t ▸ run

end SpProof.Witness
