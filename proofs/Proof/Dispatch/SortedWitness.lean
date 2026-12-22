import Proof.Dispatch.PortRun
import Proof.Dispatch.Sorted

/-! # The sort contract on the captured four-event export

The projected TCP port run of `PortRun.lean` (Full `tcp_loss_k4.toml`,
117 to 118 ns) meets the library sort contract on its actual final
queue, and the sorted export alone yields the completed run. -/

namespace DispatchProof.Tcp

open Aeneas.Std Aeneas.Std.Result RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

theorem port_sorted (hot : Bool) :
    ∃ last after, execute api (driver hot) (queue parent) active [] = ok (.Ok (), last, serving) ∧
      SortContract api last saved ∧
      Completed network (graph Fired) (some 118) firstState after observations
        (saved.map (project api.marks)) := by
  obtain ⟨last, log, frames, after, ran, init, ex, same, pending, _⟩ := port_run hot
  have sort : SortContract api last saved := sort_of_model ex.pending.model pending.symm
  have done := ex.sorted init sort
  rw [same] at done
  exact ⟨last, after, ran, sort, done⟩

end DispatchProof.Tcp
