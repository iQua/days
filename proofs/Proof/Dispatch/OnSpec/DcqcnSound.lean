import Proof.Dispatch.OnSpec.RoceSound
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
    (late : stop.val < g.next_emission.departure_time_ns.val →
      d.rate.credit_quanta.val + d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val ≤ 2 ^ 128 - 1)
    (check : validate.dcqcn.sender read count g d stop packets ticks = ok (.Ok active)) : Fed stop g d := by
  by_cases inside : g.next_emission.departure_time_ns.val ≤ stop.val
  · exact ⟨stop, le_rfl, (sender_admitted read count packets ticks g d stop active kind (fun _ => inside) check).1⟩
  · have after := Nat.lt_of_not_le inside
    refine ⟨g.next_emission.departure_time_ns, after.le,
      (sender_admitted_until read count packets ticks g d stop _ active kind (fun _ => le_rfl) (fun _ => ?_) check).1⟩
    have one : DcqcnHostSpec.future (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val
        g.next_emission.departure_time_ns.val ≤ 1 := by
      unfold DcqcnHostSpec.future
      split
      · have : (SourceProof.next g.next_emission).time = g.next_emission.departure_time_ns.val := rfl
        rw [this, Nat.sub_self, Nat.zero_div]
      · exact Nat.zero_le _
    exact (Nat.add_le_add_left ((Nat.mul_le_mul_right _ one).trans_eq (Nat.one_mul _)) _).trans (late after)

/-- A source whose tick is not after the stop is admitted up to the stop. -/
theorem Fed.now {g : image.FlowGeneratorState} {d : image.DcqcnGenerator} {stop : U64} (fed : Fed stop g d)
    (due : g.next_emission.departure_time_ns.val ≤ stop.val) : Admitted g d stop := by
  obtain ⟨limit, le, h⟩ := fed
  refine { h with window := fun _ => due, room := ?_ }
  have fewer : DcqcnHostSpec.future (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val stop.val ≤
      DcqcnHostSpec.future (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val limit.val := by
    unfold DcqcnHostSpec.future
    split
    · rename_i is
      rw [ite_eq_left ⟨is.1, is.2.trans le⟩]
      exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right le _))
    · exact Nat.zero_le _
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ fewer) _).trans h.room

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

section
variable {g g' : image.FlowGeneratorState} {d : image.DcqcnGenerator}

/-- The restart after a pause serves only queue pairs. -/
theorem pairless {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {pairs records o records'} (kind : g.kind = .Dcqcn d)
    (step : scalar.pfc.resume.restart_one read a stop g pairs ctx records = ok (.Ok o, g', records')) : False := by
  have all : Sizes.Holds (scalar.pfc.resume.restart_one read a stop g pairs ctx records)
      fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.pfc.resume.restart_one scalar.selective.resume_one
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

/-- The pacing tick of a queue pair refuses a DCQCN source. -/
theorem tickless {HPCC some : Bool} {c next sourced pfc sel rows t seq total pfc' sel' rows'} (kind : g.kind = .Dcqcn d)
    (step : scalar.host.pair.tick (transportOf g.kind some) HPCC c g next sourced pfc sel rows =
      ok (.Ok t, g', seq, total, pfc', sel', rows')) : False := by
  rw [kind] at step
  cases some with
  | false =>
    have all : Sizes.Holds (scalar.host.pair.go_back_n HPCC c g next sourced pfc rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.go_back_n
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := bound step
    cases same done
    exact all _ step _ rfl
  | true =>
    have all : Sizes.Holds (scalar.host.pair.selective_repeat c g next sourced pfc sel rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.selective_repeat
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N, scalar.host.pair.SELECTIVE]), ite_eq_left rfl] at step
    exact all _ step _ rfl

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
theorem Fed.moved {HPCC : Bool} {k : HostArm.Kept} {a : Raw} {g g' : image.FlowGeneratorState} {d : image.DcqcnGenerator}
    (move : Moved HPCC k a g g') (alone : ¬Staged k.state.stages.val) (time : a.key.time_ns.val ≤ k.net.stop_time_ns.val)
    (kind : g.kind = .Dcqcn d) (fed : Fed k.net.stop_time_ns g d) :
    ∃ d', g'.kind = .Dcqcn d' ∧ Fed k.net.stop_time_ns g' d' := by
  cases move with
  | start staged _ => exact absurd staged alone
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step => exact (pairless kind step).elim
  | tallied one =>
    obtain ⟨limit, le, h⟩ := fed
    exact ⟨d, kind, limit, le, kind, h.config, h.valid, h.den, h.mirror, h.bytes, h.predicted, h.interval, h.window, h.room⟩
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
  | pairTick here own which size step => exact (tickless kind step).elim
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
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
