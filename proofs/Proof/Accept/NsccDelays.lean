import Proof.Accept.Together
import Proof.Accept.Images.Nscc

/-! # Ports and delay notes of the mixed image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 4000000

def config : trim.TrimConfig := ⟨64#u64, 4096#u64, 4096#u64⟩

/-- `trim_config` reads the first port. -/
theorem trims : image.SimulationImage.trim_config compiled = ok (some config) := by
  unfold compiled; compute [config, core.slice.Slice.first, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem trimmed : ∃ config, Trimmed compiled config :=
  ⟨some config, .whole trims
    (by each []; all_goals compute [config])
    (by rintro _ h; cases h; compute [config, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, core.num.U64.MAX])
    (by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]) (by look [])⟩

/-- The high queues are empty. -/
theorem queued : Queued compiled := by
  unfold Queued
  each []
  all_goals
    intro port is
    simp only [image.SwitchQueueState.trim_state, ok.injEq, Option.some.injEq] at is
    subst is
    compute

/-- Sender hops require a channel in each direction. Shortened packets
lower the delay after the first link of each forward route. -/
def written : Notes where
  possible := [((6#u64, 11#u64), 506#u64), ((7#u64, 2#u64), 506#u64), ((11#u64, 7#u64), 506#u64), ((4#u64, 11#u64), 506#u64),
    ((6#u64, 11#u64), 820#u64), ((1#u64, 6#u64), 820#u64), ((5#u64, 1#u64), 506#u64), ((10#u64, 5#u64), 506#u64),
    ((8#u64, 10#u64), 506#u64), ((7#u64, 2#u64), 820#u64), ((11#u64, 7#u64), 820#u64), ((4#u64, 11#u64), 820#u64),
    ((0#u64, 4#u64), 820#u64), ((3#u64, 0#u64), 506#u64), ((9#u64, 3#u64), 506#u64), ((8#u64, 9#u64), 506#u64),
    ((2#u64, 8#u64), 506#u64)]
  required := [(7#u64, 2#u64), (11#u64, 7#u64), (6#u64, 11#u64), (1#u64, 6#u64), (5#u64, 1#u64), (10#u64, 5#u64), (8#u64, 10#u64),
    (2#u64, 8#u64), (7#u64, 2#u64), (11#u64, 7#u64), (4#u64, 11#u64), (0#u64, 4#u64), (3#u64, 0#u64), (9#u64, 3#u64), (8#u64, 9#u64),
    (2#u64, 8#u64)]

/-- The third loop notes the hops of a cut packet. -/
theorem noted_at : Noted compiled written := by
  refine ⟨Unit, Unit, Unit, answers _ _ (.Ok ()), answers _ _ (alloc.vec.Vec.new _), (), (), ?first, ?second, some config, by simp [compiled], ?one, ?two, trims, ?three⟩
  note_loops
  case three =>
    compute [answers, noting, Notes.put, note, leastAt, config]
    rfl

end DispatchProof.Accept.Nscc
