import Proof.Dispatch.PortRun
import Proof.Dispatch.Sorted

/-! # The extracted export on the captured four-event run

The projected TCP port run of `PortRun.lean` (Full `tcp_loss_k4.toml`,
117 to 118 ns) ends with four pending events. The extracted export returns
them in key order, and the run with that suffix is complete. -/

namespace DispatchProof.Tcp

open Aeneas.Std Aeneas.Std.Result RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

theorem port_sorted (hot : Bool) :
    ∃ last after out, execute api (driver hot) (queue parent) active [] = ok (.Ok (), last, serving) ∧
      fel.ScalarFutureEvents.into_sorted_with api.store.heap api.store.map api.storage Lists.sort
        last () = ok (.Ok out) ∧ out.val.map (project api.marks) = saved.map (project api.marks) ∧
      Completed network (graph Fired) (some 118) firstState after observations
        (saved.map (project api.marks)) := by
  obtain ⟨last, log, frames, after, ran, init, ex, same, pending, _⟩ := port_run hot
  obtain ⟨out, run, sort⟩ := into_sorted Lists.sorts ex.pending.model ex.pending.size
  obtain ⟨⟨canonical, members⟩, _⟩ := export_of_sort ex.pending.model sort
  have eq : out.val.map (project api.marks) = saved.map (project api.marks) := by
    have wf := ex.pending.machine.1
    rw [pending]
    exact canonicalPending_eq_of_mem_iff canonical wf fun e =>
      (members e).trans (contains ex.pending.model e)
  have done := ex.completed init (export_of_sort ex.pending.model sort).1
  rw [same, eq] at done
  exact ⟨last, after, out, ran, run, eq, done⟩

end DispatchProof.Tcp
