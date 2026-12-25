import Proof.Dispatch.OnSpec.Path
import Proof.Dcqcn.Admission
import Proof.Dcqcn.Preserve

/-! # The state of a DCQCN source in a run

`DcqcnProof.Admitted` is what a step of a DCQCN source assumes of it. It asks that a pending tick is not after a limit.
A flow can start after the stop, so `Fed` lets the limit be later than the stop. A tick that runs is not after the stop,
and then the source is admitted up to the stop. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly DcqcnProof

/-- **The source is admitted**, up to a limit that is not before the stop. -/
def Fed (stop : U64) (g : image.FlowGeneratorState) (d : image.DcqcnGenerator) : Prop :=
  ∃ limit : U64, stop.val ≤ limit.val ∧ Admitted g d limit

/-- The checks of the validator accept the source at the start. -/
theorem Fed.start {P T : Type} {read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor)}
    {count : core.ops.function.Fn T (event.PayloadId × U64) Usize} {packets : P} {ticks : T} {active : Bool}
    {g : image.FlowGeneratorState} {d : image.DcqcnGenerator} {stop : U64} (kind : g.kind = .Dcqcn d)
    (check : validate.dcqcn.sender read count g d stop packets ticks = ok (.Ok active)) : Fed stop g d := by
  rcases le_total g.next_emission.departure_time_ns.val stop.val with le | le
  · exact ⟨stop, le_rfl, (sender_admitted_until read count packets ticks g d stop stop active kind (max_eq_left le).symm check).1⟩
  · exact ⟨_, le, (sender_admitted_until read count packets ticks g d stop _ active kind (max_eq_right le).symm check).1⟩

/-- A source whose tick is not after the stop is admitted up to the stop. -/
theorem Fed.now {g : image.FlowGeneratorState} {d : image.DcqcnGenerator} {stop : U64} (fed : Fed stop g d)
    (due : g.next_emission.departure_time_ns.val ≤ stop.val) : Admitted g d stop := by
  obtain ⟨limit, le, h⟩ := fed
  refine { h with window := fun _ => due, room := ?_ }
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (future_mono _ _ le)) _).trans h.room

/-- **A tick that returns was due.** -/
theorem due {node : event.NodeId} {count stop : U64} {full : Bool} {a : Raw} {packet : image.PacketDescriptor}
    {g g' : image.FlowGeneratorState} {next sourced seq total : U64} {record record' : Option dcqcn.DcqcnTransitionRecord}
    {t : scalar.dcqcn.Tick}
    (run : scalar.dcqcn.tick node count stop full a packet g next sourced record = ok (.Ok t, g', seq, total, record')) :
    ∃ d, TickDue g d a := by
  have all : Sizes.Holds (scalar.dcqcn.tick node count stop full a packet g next sourced record)
      fun res => ∀ t, res.1 = .Ok t → ∃ d, TickDue g d a := by
    unfold scalar.dcqcn.tick
    simp only [bind_ok, SourceProof.ne_status, SourceProof.ne_payload]
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | (refine ⟨_, ‹g.kind = .Dcqcn _›, ?_⟩
         cases status : g.next_emission.status <;> simp_all [SourceProof.status] <;>
           exact ⟨UScalar.eq_of_val_eq ‹_›, UScalar.eq_of_val_eq ‹_›⟩)
  exact all _ run _ rfl

/-- A notification is served only by a DCQCN source. -/
theorem noticed {node : event.NodeId} {a : Raw} {flow : event.FlowId} {g g' : image.FlowGeneratorState} {o}
    (step : scalar.dcqcn.feedback a node flow g = ok (.Ok o, g')) : ∃ d, g.kind = .Dcqcn d := by
  have all : Sizes.Holds (scalar.dcqcn.feedback a node flow g) fun res => ∀ t, res.1 = .Ok t → ∃ s, g.kind = .Dcqcn s := by
    unfold scalar.dcqcn.feedback
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Dcqcn _›⟩
  exact all _ step _ rfl

end DispatchProof.OnSpec
