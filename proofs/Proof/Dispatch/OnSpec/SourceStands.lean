import Proof.Dispatch.Sizes
import Proof.Dispatch.Vouched
import Proof.Source.Admit
import Proof.Source.Preserve

/-! # A constant source between two events

`SourceSpec.Constant.Consistent` says that a constant source counted its packets and bytes, and that its next emission is the one of
the specification. Each packet that the source makes keeps it so (`constant_emits`). -/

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

end DispatchProof.OnSpec
