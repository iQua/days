import Proof.Stage.Frame
import Proof.Recursive.Notify

/-! Observation of the mechanism buffer at the end of the parent event,
before CSV enrichment or sorting with records from other LPs. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.image RustTime.mechanism_trace

abbrev ProgressRow := (Cause × Bool) × Nat

def rowOf : MechanismTransitionRecord → Option ProgressRow
  | .Collective r =>
    some ((⟨r.flow, r.cause, r.cause_flow, r.arrival_bytes, r.before_local_completed,
      r.before_inbound_complete, r.before_inbound_bytes, r.segment_sequence, r.segment_bytes,
      ⟨r.ack_number, r.cause_origin_ns, r.cause_delay_ns⟩⟩, r.activated), r.ordinal.val)
  | _ => none

def logRows (rows : Records) : List ProgressRow := rows.val.filterMap rowOf

/-- Admission supplies the duration bound even for a blocked notification
on an imported cut with no scheduled deadline. -/
theorem admitted_notify_record (ctx : CollectiveProgressContext) (cause : Cause)
    (g : FlowGeneratorState) (s : CollectiveStage) (c : ConstantGenerator)
    (i : CollectiveStageIdentity) (kind : g.kind = .Constant c) (role : s.role = .Collective i)
    (valid : RustRecursive.validate.notify_duration_fits c.interval_ns c.first_departure_ns =
      ok true) :
    Recorded ctx cause g s (StageSpec.columns 0 0 (.timer (timer (.Notify c)))) := by
  obtain ⟨n, _, total⟩ := StageBounds.notify_exact valid
  exact notify_record ctx cause g s c i kind role (by rw [← total]; exact bounded n)

/-- The S1 observation projects back to the complete pending cause. -/
theorem observed_row {ctx : CollectiveProgressContext} {c : Cause} {g : FlowGeneratorState}
    {d : StageDependencies} {r : CollectiveProgressRecord}
    (flow : g.flow = c.flow) (obs : Observed ctx c g d r) :
    rowOf (.Collective r) = some ((c, ctx.activated), ctx.ordinal.val) := by
  obtain ⟨metadata, cause, prior, _, _⟩ := obs
  simp only [Prod.mk.injEq] at metadata cause prior
  rcases metadata with ⟨_, ordinal, _, _, flag, id⟩
  rcases cause with ⟨kind, parent, arrive, seq, len, ack, orig, delay⟩
  rcases prior with ⟨_, localCount, ready, received⟩
  simp only [rowOf, id, flow, ordinal, flag, kind, parent, arrive, seq, len, ack, orig, delay,
    localCount, ready, received]

/-- In Summary the wrapper returns before the table lookup. In Full, the
host supplies the S1 observation of the generator and the extracted write. -/
def RecordedAt (full : Bool) (rows out : Records) (c : Cause) (n : U64) (active : Bool) : Prop :=
  if full then
    ∃ ctx g d r, ctx.ordinal = n ∧ ctx.activated = active ∧ g.flow = c.flow ∧
      Observed ctx c g d r ∧ rows.val.length < Usize.max ∧
      stage.append_progress rows (some r) = ok (some (), out)
  else out = rows

theorem logged {full : Bool} {rows out : Records} {c : Cause} {n : U64} {active : Bool}
    (step : RecordedAt full rows out c n active) :
    logRows out = logRows rows ++ (if full then [((c, active), n.val)] else []) := by
  unfold RecordedAt at step
  split at step
  next yes =>
    obtain ⟨ctx, g, d, r, rfl, rfl, flow, obs, space, ran⟩ := step
    obtain ⟨v, write, append⟩ := append_progress rows r space
    rw [ran, ok.injEq, Prod.mk.injEq] at write
    rw [write.2, logRows, append, List.filterMap_append, ite_eq_left yes]
    simp [observed_row flow obs, logRows]
  next no => simp [step, no]

end StageProof
