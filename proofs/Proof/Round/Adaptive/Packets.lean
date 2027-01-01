import Proof.Round.Adaptive.Gather
import Proof.Round.Adaptive.Run
import Proof.Round.End.CaseResults

/-! # The pending events and packets of the two executions

The first leaf still serves packet 6. The two spines have the pending
arrivals of packets 6 and 0. The duplicate record of 6 has the same
descriptor at both places, so the unstable sort has a unique result. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v first₁ second₁ sorting distinctly sorting_to cuts)
open LocalCase (run_bind)
open EndCode (events_to)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev completing : event.Event := ⟨⟨250#u64, 1#u16, 2#u64, 4#u64⟩, 2#u64, .TxComplete, 6#u64⟩
abbrev via₅ : event.Event := ⟨⟨300#u64, 0#u16, 2#u64, 2#u64⟩, 5#u64, .RemoteArrival, 0#u64⟩
abbrev via₄ : event.Event := ⟨⟨350#u64, 0#u16, 2#u64, 5#u64⟩, 4#u64, .RemoteArrival, 6#u64⟩
abbrev timeout : event.Event := ⟨⟨1000000000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 6#u64⟩
abbrev waiting : List event.Event := [completing, via₅, via₄, timeout]

theorem events_order : waiting.Pairwise fun a b => EventProof.key a.key ≤ EventProof.key b.key := by decide +kernel
theorem events_one : ∀ a ∈ waiting, ∀ b ∈ waiting, EventProof.key a.key = EventProof.key b.key → a = b := by
  intro a ma b mb same
  simp only [waiting, List.mem_cons, List.not_mem_nil, or_false] at ma mb
  rcases ma with rfl | rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd same (by decide +kernel)

theorem sorted_to {l : List event.Event} (small : Nat.ble l.length 4294967295 = true) (perm : waiting.Perm l) :
    fel.sorted fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent ⟨lit l⟩ () =
      ok (.Ok ⟨lit waiting⟩) := by
  unfold fel.sorted
  apply run_bind (events_to small perm events_order events_one)
  evaluate [waiting, completing, via₅, via₄, timeout]

theorem pending : fel.sort_events gathered.2.1.pending_events = ok (.Ok ⟨lit waiting⟩) :=
  sorted_to (l := [timeout, completing, via₄, via₅]) rfl
    ((List.Perm.cons completing (.swap via₄ via₅ [timeout])).trans
      ((List.Perm.cons completing (.cons via₄ (.swap timeout via₅ []))).trans
        ((List.Perm.cons completing (.swap timeout via₄ [via₅])).trans (.swap timeout completing _))))

worker_call kept := distinctly (lit [first₁, second₁, second₁]) using [distinctly, first₁, second₁]

theorem residents : sorting gathered.2.1.resident_packets = ok (.Ok (), v [first₁, second₁]) :=
  sorting_to (l := [second₁, second₁, first₁]) (r := [first₁, second₁, second₁]) rfl
    ((List.Perm.swap second₁ first₁ [second₁]).trans (.cons second₁ (.swap second₁ first₁ [])))
    (by simp) (by simp) kept_eq (cuts rfl)

theorem ledger_sorted : sorting gathered.2.1.tcp_segment_ledger = ok (.Ok (), v [first₁, second₁]) :=
  sorting_to (l := [second₁, first₁]) (r := [first₁, second₁]) rfl (.swap ..) (by simp)
    Reno.Whole.either' Reno.Whole.kept₂_eq (cuts rfl)

worker_call left := (match ten.out with | .Small q => fel.FutureEvents.into_events heap timers q | _ => fail .panic)
  using [ten.out]

theorem left_is : left = ⟨lit waiting⟩ := rfl

theorem drained₁ : fel.ScalarFutureEvents.into_sorted_with heap timers Lists.storage
    fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent ten.out () = ok (.Ok ⟨lit waiting⟩) := by
  have run := left_eq
  unfold fel.ScalarFutureEvents.into_sorted_with
  simp only [ten.out] at run ⊢
  exact run_bind run (left_is ▸ sorted_to rfl (.refl _))

end DispatchProof.Accept.Adaptive.Whole
