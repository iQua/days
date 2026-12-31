import Proof.Accept.Bbr
import Proof.Accept.BbrRoutes
import Proof.Accept.BbrStarted
import Proof.Accept.BbrBooks

/-! # The theorem about BBR for every run of the image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The sender of flow 1 at host 1. -/
def source : BbrSource compiled where
  node := nodes[1]
  host := hosts[1]
  index := 0
  generator := generator
  tcp := tcp
  member := by simp [compiled, vec_val]
  role := rfl
  slot := rfl
  atIndex := rfl
  kind := rfl
  paced := HostArm.paced_row.mpr ⟨_, _, row, rfl, rfl, by exact List.mem_singleton.mpr rfl⟩

theorem fresh : source.Unsent := rfl

/-- The flow in the specification: 4 segments of 1000 octets, and no known RTT. -/
def paced : OnSpec.Bbr.Flow := ⟨⟨1, .host, 1⟩, 0, 1#u64, 13#u64, 1000, 4000, 17, 1254336023250597623, none⟩

theorem is_paced {board rows} (is : source.Found board rows) : source.flow rows = paced := by
  obtain rfl : row = rows := Option.some.inj ((show OnSpec.Bbr.rowOf (HostArm.scores hosts[1].tcp_receivers) 1#u64 = some row from rfl).symm.trans is.row)
  rfl

/-- The checks of the compiled image suffice at every horizon. The only input is the driver's calls. If the causes `causes` of the log lead to a
    book, then the history of the flow ends in this book. -/
theorem on_spec {horizon : U64} {log : List (Visit L L State)} {last : Pending} {final : State}
    (steps : ∀ marks, Ran (TRIM := true) false compiled horizon marks start.out start.state
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log last final) :
    let r := (launch (TRIM := true) false compiled horizon start.state log).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state log)) (driver (TRIM := true) false compiled horizon)
        r.image (pinned (Dispatched (ranBodies false r)) origin) r.shape
        start.out before start.state () last final log frames after ∧ frames.length = log.length ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) ∧
      OnSpec.Bbr.Whole r false paced before .asleep frames after ∧
      ∀ causes book, OnSpec.Bbr.Heard paced start.state log causes → OnSpec.Bbr.lastBook paced causes .asleep = some book →
        (OnSpec.Bbr.history r paced).Trace before .asleep frames after book := by
  obtain ⟨start', before, frames, after, init, run, sees⟩ :=
    checks.realized image_accepted start.state_eq start.out_eq steps
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  have long : frames.length = log.length := by simpa using (congrArg List.length run.batches).symm
  obtain ⟨board, rows, is, whole⟩ := accepted_bbr_on_spec image_accepted start' (checks.driven image_accepted) (checks.agree image_accepted)
    rfl init run source fresh
  have place := image_accepted.bbr_position (log := log) start' (checks.driven (horizon := horizon) image_accepted) source is
  rw [is_paced is] at whole place
  refine ⟨before, frames, after, run, long, sees, whole, fun causes book heard ends => ?_⟩
  obtain ⟨last, trace⟩ := whole.trace
  exact heard.computed (OnSpec.Bbr.along_of run (Into.takes rfl)) long place.member place.host place.single place.pin trace ends ▸ trace

end DispatchProof.Accept.Bbr
