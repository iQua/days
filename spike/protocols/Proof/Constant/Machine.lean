import Proof.Constant.Install

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar

structure Output where
  generator : FlowGeneratorState
  sequence : U64
  sourced : U64
  packet : Option PacketDescriptor

def update (g : FlowGeneratorState) (packets bytes sourced : U64) (a : Installation) : Output :=
  ⟨{g with packets_emitted := packets, bytes_emitted := bytes, next_emission := a.emission},
    a.sequence, sourced, a.packet⟩

/-- Manual assembly of the constant arm at scalar.rs:2128–2215. The
    caller has already selected the generator, descriptor and constant
    parameters. Error results forget earlier writes, with no rollback claim. -/
def assembled (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) :
    Result (Except ExecutionError Output) := do
  let valid ← accepts g.next_emission i.trigger
  if !valid then
    ok (.error (.UnexpectedGeneratorEmission i.node i.packet.flow i.trigger.payload))
  else
    match U64.checked_add g.packets_emitted 1#u64 with
    | none => ok (.error (.CounterOverflow i.node))
    | some packets =>
      match U64.checked_add g.bytes_emitted i.packet.size_bytes with
      | none => ok (.error (.CounterOverflow i.node))
      | some bytes =>
        let chosen ← timing c i.trigger.key.time_ns bytes
        match chosen with
        | none => ok (.error (.GeneratorTimeOverflow i.packet.flow))
        | some candidate =>
          let result ← install i c g.next_emission candidate
          match result with
          | .error err => ok (.error err)
          | .ok a =>
            match U64.checked_add i.sourced 1#u64 with
            | none => ok (.error (.CounterOverflow i.node))
            | some sourced => ok (.ok (update g packets bytes sourced a))

def total (i : Input) (g : FlowGeneratorState) : Nat :=
  g.bytes_emitted.val + i.packet.size_bytes.val

def live (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) : Bool :=
  more c i.trigger.key.time_ns.val (total i g)

def clockFits (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) : Bool :=
  timeFits c i.trigger.key.time_ns.val (total i g)

def expected (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) : Output :=
  update g (word (g.packets_emitted.val + 1)) (word (total i g)) (word (i.sourced.val + 1))
    (planned i c g.next_emission (live i g c))

/-- All five bounds are conditional on reaching the relevant operation.
    In particular a finished byte source need not fit a further timestamp. -/
structure Fits (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) : Prop where
  packets : g.packets_emitted.val + 1 ≤ U64.max
  bytes : total i g ≤ U64.max
  clock : clockFits i g c
  allocation : due i c (live i g c) → space i
  sourced : i.sourced.val + 1 ≤ U64.max

theorem rejected (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    (h : ¬ matched g.next_emission i.trigger) :
    assembled i g c = ok (.error (.UnexpectedGeneratorEmission i.node i.packet.flow i.trigger.payload)) := by
  simp only [assembled, (accepts_iff _ _).2.mpr h, bind_ok, Bool.not_false, ite_true]

/-- Error precedence and exact result over arbitrary inputs after the guard. -/
theorem checked (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    (h : matched g.next_emission i.trigger) :
    assembled i g c =
      ok (if g.packets_emitted.val + 1 ≤ U64.max then
          if total i g ≤ U64.max then
            if clockFits i g c then
              if due i c (live i g c) && !space i then .error (.PayloadSequenceOverflow i.node)
              else if i.sourced.val + 1 ≤ U64.max then .ok (expected i g c)
              else .error (.CounterOverflow i.node)
            else .error (.GeneratorTimeOverflow i.packet.flow)
          else .error (.CounterOverflow i.node)
        else .error (.CounterOverflow i.node)) := by
  simp only [assembled, (accepts_iff _ _).1.mpr h, bind_ok, Bool.not_true,
    Bool.false_eq_true, ite_false, added, show (1#u64).val = 1 from rfl,
    show g.bytes_emitted.val + i.packet.size_bytes.val = total i g from rfl]
  by_cases count : g.packets_emitted.val + 1 ≤ U64.max
  case neg => simp only [count, ite_false]
  simp only [count, ite_true]
  by_cases bytes : total i g ≤ U64.max
  case neg => simp only [bytes, ite_false]
  simp only [bytes, ite_true, timing_refines, word_eq bytes, bind_ok,
    show timeFits c i.trigger.key.time_ns.val (total i g) = clockFits i g c from rfl,
    show more c i.trigger.key.time_ns.val (total i g) = live i g c from rfl]
  by_cases clock : clockFits i g c
  · have fit : live i g c → deadline i c ≤ U64.max :=
      fun h' => next_fits c _ _ clock h'
    simp only [clock, ite_true,
      show i.trigger.key.time_ns.val + c.interval_ns.val = deadline i c from rfl,
      install_refines i c g.next_emission _ fit, bind_ok]
    split_ifs <;> rfl
  · simp only [clock, Bool.false_eq_true, ite_false]

theorem assembled_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output) :
    assembled i g c = ok (.ok out) ↔
      matched g.next_emission i.trigger ∧ Fits i g c ∧ out = expected i g c := by
  by_cases h : matched g.next_emission i.trigger
  · rw [checked i g c h]
    constructor
    · intro run
      split_ifs at run <;> simp at run
      rename_i count byte clock payloadOk source
      have enough : due i c (live i g c) → space i := by
        intro active
        simpa [active] using payloadOk
      exact ⟨h, ⟨count, byte, clock, enough, source⟩, run.symm⟩
    · rintro ⟨_, fits, rfl⟩
      have alloc : ¬ (due i c (live i g c) && !space i) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and]
        exact fun active => by simp [fits.allocation active]
      rw [ite_eq_left fits.packets, ite_eq_left fits.bytes, ite_eq_left fits.clock,
        ite_eq_right alloc, ite_eq_left fits.sourced]
  · simp [rejected i g c h, h]

end ConstantProof
