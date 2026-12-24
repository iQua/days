import Proof.Dispatch.SourceTurn
import Proof.Dispatch.Vouched
import Proof.Source.Bucket
import Proof.Source.Admit
import Proof.Source.Preserve
import Proof.Source.RateAdmitted

/-! # A constant source and a rate source between two events

`SourceSpec.Constant.Consistent` says that a constant source counted its packets and bytes, and that its next emission is the one of
the specification. Each packet that the source makes keeps it so (`constant_emits`).

A source with a fixed rate has a bucket of credit. Each tick adds the credit of one interval, and the next packet leaves if the bucket pays
for it (`SourceSpec.Rate.tick`). The compiler makes no rate source, but the validator accepts one and the engine runs it.
`RateStands` is what the host keeps of it between two events: the credit and the next tick are consistent. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The constant source `g` keeps to its specification.** `stop` is the end of the run. -/
def Emits (stop : U64) (g : image.FlowGeneratorState) (c : image.ConstantGenerator) : Prop :=
  (SourceProof.spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission)

section
variable {g g' : image.FlowGeneratorState} {c : image.ConstantGenerator}

/-- **A step of the source that returns was due.** -/
theorem constant_due {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) : ∃ c, g.kind = .Constant c ∧
      g.next_emission.status = .Scheduled ∧ g.next_emission.departure_time_ns = a.key.time_ns ∧ g.next_emission.payload = a.payload := by
  obtain ⟨_, c, kind, _⟩ | ⟨c, kind⟩ : (∃ _ : Unit, ∃ c, g.kind = .Constant c ∧ True) ∨ ∃ c, g.kind = .Constant c := by
    have all : Sizes.Holds (scalar.source.constant node nodes stop a packet g seq) fun res => ∀ t, res.1 = .Ok t → ∃ c, g.kind = .Constant c := by
      unfold scalar.source.constant
      unwind
      all_goals intro t eq
      all_goals first
        | (simp at eq; done)
        | exact ⟨_, ‹g.kind = .Constant _›⟩
    exact .inr (all _ step _ rfl)
  all_goals
    refine ⟨c, kind, ?_⟩
    unfold scalar.source.constant at step
    simp only [SourceProof.ne_status, SourceProof.ne_payload, bind_ok] at step
    by_cases status : g.next_emission.status = .Scheduled
    case neg => cases is : g.next_emission.status <;> simp_all [SourceProof.status]
    by_cases time : g.next_emission.departure_time_ns = a.key.time_ns
    case neg => simp [status, time] at step
    by_cases token : g.next_emission.payload = a.payload
    case neg => simp [status, time, token] at step
    exact ⟨status, time, token⟩

/-- **The step of a constant source is the one of the specification**, and it keeps the source consistent. -/
theorem constant_emits {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) (kind : g.kind = .Constant c)
    (size : packet.size_bytes = c.packet_size_bytes)
    (good : Emits stop g c) :
    SourceProof.Emitted c stop node nodes seq packet g g' out seq' ∧ g'.kind = .Constant c ∧
      Emits stop g' c := by
  obtain ⟨_, _, due⟩ := constant_due step
  obtain ⟨_, _, _, run, spec⟩ := SourceProof.constant_refines node nodes stop a packet g c seq kind due size good
  have eq := Completion.same (step.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have spec : SourceProof.Emitted c stop node nodes seq packet g g' out seq' := spec
  have ⟨counted, sent, next, _, _, _, kind', _⟩ := spec
  refine ⟨spec, kind'.trans kind, ?_⟩
  unfold Emits
  rw [counted, sent, next]
  exact SourceSpec.Constant.emit_consistent _ _ _

/-- The checks of the validator are about each constant source without a stage. -/
theorem ConstantsAll.start {net : image.SimulationImage} (check : ConstantsAll net) {s : image.HostState} (inS : s ∈ net.host_states.val) {i : Nat}
    (at' : s.generators.val[i]? = some g) (kind : g.kind = .Constant c) (free : Ungated s.stages.val i) : Emits net.stop_time_ns g c := by
  obtain ⟨shape, left, remains, _, _, _, _, _, _, _, emission⟩ := check.checked s inS i g at' free c kind
  exact (SourceProof.constant_admitted _ _ _ _ g c left net.stop_time_ns _ shape remains emission).1

end

/-! ## The rate sources -/

/-- What the validator checks of the numbers of a rate source: the rate is a fraction, one tick pays at most one full packet, and the
    credit below a full packet has room for one more tick. -/
def Payable (r : image.RateGenerator) : Prop := 0 < r.rate_denominator.val ∧
  r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000) ∧
  r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000) - 1 +
    r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ U128.max

/-- **The rate source `g` keeps to its specification.** `stop` is the end of the run. -/
structure RateStands (stop : U64) (g : image.FlowGeneratorState) (r : image.RateGenerator) : Prop where
  pays : Payable r
  good : (SourceProof.rspec r).Consistent stop.val (SourceProof.sender g r) (SourceProof.next g.next_emission)

/-- The checks of the validator are about each rate source of the image. -/
theorem RatesAll.start {net : image.SimulationImage} (check : RatesAll net) :
    ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Rate r → RateStands net.stop_time_ns g r := by
  intro s inS g inG r kind
  obtain ⟨_, _, read, count, packets, ticks, active, admits⟩ := check s inS g inG r kind
  obtain ⟨⟨left, remains⟩, _⟩ := SourceProof.rate_counted read count packets ticks admits
  have ⟨den, good, _⟩ := SourceProof.rate_admitted read count packets ticks g r net.stop_time_ns active left admits remains
  refine ⟨⟨den, ?_⟩, good⟩
  unfold validate.source.rate at admits
  obtain ⟨shape, checked, admits⟩ := Completion.bound admits
  cases shape with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at admits
  | Ok credit =>
    obtain ⟨_, _, _, _, _, _, scale, tick, cheap, space⟩ := SourceProof.rate_shape_ok r g.bytes_emitted credit checked
    rw [scale, tick] at cheap space
    exact ⟨cheap, space⟩

variable {net : image.SimulationImage} {g g' : image.FlowGeneratorState} {r : image.RateGenerator}

/-- **A tick that returns was due.** -/
theorem rate_due {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' sourced sourced' : U64} {t}
    (step : scalar.source.rate node nodes stop a packet g seq sourced = ok (.Ok t, g', seq', sourced')) : ∃ r, SourceProof.Due g r a := by
  have all : Sizes.Holds (scalar.source.rate node nodes stop a packet g seq sourced) fun res => ∀ t, res.1 = .Ok t → ∃ r, g.kind = .Rate r := by
    unfold scalar.source.rate
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Rate _›⟩
  obtain ⟨r, kind⟩ := all _ step _ rfl
  refine ⟨r, kind, ?_⟩
  unfold scalar.source.rate at step
  simp only [kind, SourceProof.ne_status, SourceProof.ne_payload, bind_ok] at step
  cases status : g.next_emission.status with
  | Finished => simp [status, SourceProof.status] at step
  | Stopped => simp [status, SourceProof.status] at step
  | _ =>
    by_cases token : g.next_emission.payload = a.payload
    case neg => simp [status, SourceProof.status, token] at step
    by_cases time : g.next_emission.departure_time_ns = a.key.time_ns
    case neg => simp [status, SourceProof.status, token, time] at step
    exact ⟨by simp, token, time⟩

/-- **The tick is the one of the specification**, and it keeps the source consistent. -/
theorem rate_ticks {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' sourced sourced' : U64} {t}
    (step : scalar.source.rate node nodes stop a packet g seq sourced = ok (.Ok t, g', seq', sourced')) (kind : g.kind = .Rate r)
    (pays : Payable r) (good : (SourceProof.rspec r).Consistent stop.val (SourceProof.sender g r) (SourceProof.next g.next_emission)) :
    SourceProof.Refines node nodes stop a packet g r seq sourced t g' seq' sourced' ∧ ∃ r', g'.kind = .Rate r' ∧
      r' = { r with credit_quanta := r'.credit_quanta } ∧
      (SourceProof.rspec r').Consistent stop.val (SourceProof.sender g' r') (SourceProof.next g'.next_emission) := by
  obtain ⟨r1, due⟩ := rate_due step
  cases kind.symm.trans due.1
  obtain ⟨_, _, _, _, run, spec⟩ := SourceProof.rate_refines node nodes stop a packet g r seq sourced due pays.1 pays.2.1 pays.2.2
  have eq := Completion.same (step.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have spec : SourceProof.Refines node nodes stop a packet g r seq sourced t g' seq' sourced' := spec
  have ⟨r', kind', keeps, _, now, next, _⟩ := spec
  refine ⟨spec, r', kind', keeps, ?_⟩
  have alike : SourceProof.rspec r' = SourceProof.rspec r := by rw [keeps]; rfl
  rw [now, next, alike]
  refine SourceSpec.Rate.tick_consistent _ _ _ _ _ good ?_ (congrArg UScalar.val due.2.2.2) ?_
  · rcases due.2.1 with is | is <;> simp [SourceProof.next, is, SourceProof.status]
  · rw [SourceProof.gain_eq r pays.1]; unfold SourceProof.quanta; positivity

/-- The tick of a rate source leaves a rate source. -/
theorem rate_ticked {next sourced seq total nodes stop : U64} {o}
    {a : Raw} {d : image.PacketDescriptor} (run : scalar.source.rate a.target nodes stop a d g next sourced = ok (.Ok o, g', seq, total)) : ∃ r, g'.kind = .Rate r := by
  have all : Sizes.Holds (scalar.source.rate a.target nodes stop a d g next sourced) fun res => ∀ t, res.1 = .Ok t → ∃ r, res.2.1.kind = .Rate r := by
    unfold scalar.source.rate
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, rfl⟩
  exact all _ run _ rfl

/-- **Each tick keeps it.** -/
theorem RateStands.ticked {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' sourced sourced' : U64} {t}
    (step : scalar.source.rate node nodes stop a packet g seq sourced = ok (.Ok t, g', seq', sourced')) (kind : g.kind = .Rate r)
    (old : RateStands stop g r) : ∃ r', g'.kind = .Rate r' ∧ RateStands stop g' r' := by
  obtain ⟨_, r', kind', keeps, good⟩ := rate_ticks step kind old.pays old.good
  exact ⟨r', kind', by rw [keeps]; exact old.pays, good⟩

end DispatchProof.OnSpec
