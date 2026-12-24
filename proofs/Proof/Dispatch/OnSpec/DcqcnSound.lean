import Proof.Dispatch.HostMoves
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

section
variable {g g' : image.FlowGeneratorState} {d : image.DcqcnGenerator}

/-- The calls for the other sources refuse a DCQCN source. -/
theorem constantless' {a : Raw} {p : image.PacketDescriptor} {next next' nodes stop : U64} {o} (kind : g.kind = .Dcqcn d)
    (step : scalar.source.constant a.target nodes stop a p g next = ok (.Ok o, g', next')) : False := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a p g next) fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.source.constant
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

theorem rateless {a : Raw} {p : image.PacketDescriptor} {next sourced seq total nodes stop : U64} {o} (kind : g.kind = .Dcqcn d)
    (step : scalar.source.rate a.target nodes stop a p g next sourced = ok (.Ok o, g', seq, total)) : False := by
  have all : Sizes.Holds (scalar.source.rate a.target nodes stop a p g next sourced) fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.source.rate
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

end

/-- **Each listed call that writes a DCQCN source keeps it admitted**, on a host without stages, at an event that is not
    after the stop. -/
theorem Fed.moved {k : HostArm.Kept} {a : Raw} {g g' : image.FlowGeneratorState} {d : image.DcqcnGenerator}
    (move : Moved k a g g') (alone : ¬Staged k.state.stages.val) (time : a.key.time_ns.val ≤ k.net.stop_time_ns.val)
    (kind : g.kind = .Dcqcn d) (fed : Fed k.net.stop_time_ns g d) :
    ∃ d', g'.kind = .Dcqcn d' ∧ Fed k.net.stop_time_ns g' d' := by
  cases move with
  | start staged _ => exact absurd staged alone
  | pair was => rcases was with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases kind.symm.trans is
  | tallied one =>
    obtain ⟨limit, le, h⟩ := fed
    exact ⟨d, kind, limit, le, kind, h.config, h.valid, h.den, h.mirror, h.bytes, h.predicted, h.interval, h.window, h.room⟩
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant count step => exact (constantless' kind step).elim
  | @source _ _ _ _ _ _ _ _ source step =>
    cases source with
    | Compute => exact step.elim
    | Dcqcn =>
      obtain ⟨count, t, _, run, _⟩ := step
      obtain ⟨d1, is⟩ := due run
      cases kind.symm.trans is.1
      have admitted := fed.now (by rw [is.2.2.2]; exact time)
      obtain ⟨d', h⟩ := tick_preserves _ _ _ _ _ _ _ _ _ is admitted _ _ _ _ run
      exact ⟨d', h.kind, _, le_rfl, h⟩
    | Rate =>
      obtain ⟨_, _, _, step, _⟩ := step
      exact (rateless kind step).elim
  | cnp step =>
    obtain ⟨limit, le, h⟩ := fed
    obtain ⟨d', h'⟩ := feedback_preserves _ _ _ h _ step
    exact ⟨d', h'.kind, limit, le, h'⟩
  | @ends message _ stage _ _ _ _ staged step =>
    cases message with
    | true => unfold StageEnds scalar.stage.notify at step; simp [kind] at step
    | false =>
      obtain ⟨s, _, is, _⟩ := step.computes
      exact absurd (staged s is) alone

end DispatchProof.OnSpec
