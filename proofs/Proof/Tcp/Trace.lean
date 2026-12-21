import Proof.Tcp.Continuous

/-! End-to-end replay of canonical TCP records from a fresh start,
including LeanGuard's observational coverage pass. -/

namespace TcpProof.Log

open Host LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 850000

def rows (rs : Rows) := rs.map (fun (r,i) => observed r i)

inductive Trace : State → Option CanonicalEventKey → Rows → State → Prop
  | nil (s : State) (k : Option CanonicalEventKey) : Trace s k [] s
  | cons {s t : State} {k : Option CanonicalEventKey} {rs : Rows} {r : Record} {line : ℕ}
      (step : Recorded r line) (continuous : Continues s r)
      (ordered : ∀ j, k = some j → eventKeyLt j (key (observed r line)))
      (tail : Trace (save s r) (some (key (observed r line))) rs t) :
      Trace s k ((r,line) :: rs) t

theorem replay {s t : State} {k : Option CanonicalEventKey} {rs : Rows}
    (h : Trace s k rs t) (p : ReplayState) (a : Aligned s p) (last : p.lastKey = k) :
    TraceSpec.replayM traceSpec p (rows rs) = .ok ((rows rs).foldl Guard.extend p) ∧
    Aligned t ((rows rs).foldl Guard.extend p) ∧
    ∀ x ∈ rs, Guard.Floor (controlOf x.1.before) ∧ Guard.Floor (controlOf x.1.after) := by
  induction h generalizing p with
  | nil => exact ⟨rfl,a,by simp⟩
  | @cons s t k rs r line step continuous ordered tail ih =>
    obtain ⟨prefixOk,floor⟩ := prefix_of_continuity a continuous step (by rw [last]; exact ordered)
    obtain ⟨call,next⟩ := replay_record r line p step.positive step.event step.before step.after
      step.mss step.effect floor prefixOk
    have rest := ih _ (save_aligned a step next) rfl
    change traceSpec.step p (observed r line) = _ at call
    simp only [rows,List.map_cons,List.foldl_cons,TraceSpec.replayM,call]
    exact ⟨rest.1,rest.2.1,List.forall_mem_cons.mpr ⟨⟨floor,next⟩,rest.2.2⟩⟩

private theorem initial_aligned : Aligned (fun _ => none) {} :=
  ⟨fun _ => by simp, fun _ _ h => by cases h⟩

/-- The v1 parser rejects the DCTCP label. Independently, the typed replay
theorem covers no DCTCP record, even when flows are interleaved. -/
theorem dctcp_excluded :
    (∃ err, parseAlgorithm "DCTCP" = .error err) ∧
    ∀ {t : State} {rs : Rows}, Trace (fun _ => none) none rs t →
      ∀ x ∈ rs, ∀ s : TcpSpec.Dctcp.State,
        controlOf x.1.before ≠ .dctcp s ∧ controlOf x.1.after ≠ .dctcp s := by
  refine ⟨⟨_,rfl⟩, ?_⟩
  intro t rs h x mem s
  obtain ⟨before,after⟩ := (replay h {} initial_aligned rfl).2.2 x mem
  constructor
  · intro eq
    rw [eq] at before
    exact before
  · intro eq
    rw [eq] at after
    exact after

theorem fresh_replay {t : State} {rs : Rows} (h : Trace (fun _ => none) none rs t)
    (cov : CoverageState) :
    let final := (rows rs).foldl Guard.extend {}
    (∃ stats, replayCanonicalRowsWithCoverage (rows rs) cov = .ok (final,stats)) ∧
      (∀ f, final.flows.get? f = (t f).map view) := by
  obtain ⟨run,matchState,_⟩ := replay h {} initial_aligned rfl
  have agrees := replayCanonicalRowsWithCoverage_agrees (rows rs) cov
  change TraceSpec.replayM traceSpec traceSpec.init (rows rs) = _ at run
  rw [run] at agrees
  refine ⟨?_,matchState.projected⟩
  cases output : replayCanonicalRowsWithCoverage (rows rs) cov with
  | error e => rw [output] at agrees; cases agrees
  | ok pair =>
    obtain ⟨state,stats⟩ := pair
    rw [output] at agrees
    exact ⟨stats,congrArg (fun s => Except.ok (s,stats)) (Except.ok.inj agrees)⟩

end TcpProof.Log
