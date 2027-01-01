import Proof.Accept.Flags

/-! # The handlers that a run takes

`scalar::handlers` reads from an image whether it has Swift, HPCC and a spray plan, and `scalar::port_options` whether a port trims, marks at
departure or an ACK has SACK options. `run_scalar_event_loop` takes the flags of `ScalarRun` from both. `spray::plan` and `hpcc::alone` say which
of these an image cannot have together. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image bound same)

variable {im : Image}

/-- The two checks of a present plan in `validate_spray_image`. -/
def Planned (im : Image) : Prop := ∀ plan, im.spray = some plan →
  validate.spray.plan im plan = ok (.Ok ()) ∧ validate.adaptive.refusal im plan = ok none

/-- **An accepted spray plan** is in an image without HPCC. With Swift the image has PLB, and then it has no credits. Without PLB its mode is not the
    static one. The plan has a valid configuration, a size that the tables hold, a valid shape, and an entry for each host and each flow. -/
theorem plan_checked {plan : spray.SprayImage} (run : validate.spray.plan im plan = ok (.Ok ())) :
    (∃ labels, image.SimulationImage.has_plb im = ok labels ∧ (labels = false → scalar.image_has_swift im = ok false ∧ plan.config.mode ≠ .Static) ∧
        (labels = true → device_pfc.image_has_credit im = ok false)) ∧
      scalar.image_has_hpcc im = ok false ∧ spray.config_valid plan.config = ok true ∧
      validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true ∧ spray.fabric_shape_valid plan.fabric = ok true ∧
      plan.fabric.host_switch.val.length = im.host_states.val.length ∧ plan.flows.val.length = im.flows.val.length := by
  unfold validate.spray.plan at run
  obtain ⟨labels, has, run⟩ := bound run
  cases labels with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨credit, one, run⟩ := bound run
    cases credit with
    | true => simp at run
    | false =>
    obtain ⟨hpcc, two, run⟩ := bound run
    cases hpcc with
    | true => simp at run
    | false =>
    obtain ⟨valid, three, run⟩ := bound run
    exact ⟨⟨true, has, nofun, fun _ => one⟩, two, rest three run⟩
  | false =>
    obtain ⟨⟨mode, fixed⟩, is, run⟩ := bound run
    have kept : mode = plan.config.mode ∧ (fixed = false → plan.config.mode ≠ .Static) := by
      cases m : plan.config.mode <;> rw [m] at is <;> cases same is <;> simp
    obtain ⟨rfl, moves⟩ := kept
    cases fixed with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨swift, one, run⟩ := bound run
    cases swift with
    | true =>
      obtain ⟨falcon, _, run⟩ := bound run
      cases falcon <;> simp at run
    | false =>
    obtain ⟨hpcc, two, run⟩ := bound run
    cases hpcc with
    | true => simp at run
    | false =>
    obtain ⟨valid, three, run⟩ := bound run
    exact ⟨⟨false, has, fun _ => ⟨one, moves rfl⟩, nofun⟩, two, rest three run⟩
where
  /-- The part after the mechanisms is the same with and without PLB. -/
  rest {plan : spray.SprayImage} {valid : Bool} {a b c d e : Str} (three : spray.config_valid plan.config = ok valid)
      (run : (if valid then do
          let fits ← validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len
          if fits then do
            let shape ← spray.fabric_shape_valid plan.fabric
            if shape then
              if plan.fabric.host_switch.len != im.host_states.len then ok (.Err a)
              else if plan.flows.len != im.flows.len then ok (.Err b) else ok (.Ok ())
            else ok (.Err c)
          else ok (.Err d)
        else ok (.Err e) : Result (core.result.Result Unit Str)) = ok (.Ok ())) :
      spray.config_valid plan.config = ok true ∧
        validate.spray.plan_fits plan.fabric.param_b plan.packet_choices.len = ok true ∧ spray.fabric_shape_valid plan.fabric = ok true ∧
        plan.fabric.host_switch.val.length = im.host_states.val.length ∧ plan.flows.val.length = im.flows.val.length := by
    cases valid with
    | false => simp at run
    | true =>
    simp only [↓reduceIte] at run
    obtain ⟨fits, four, run⟩ := bound run
    cases fits with
    | false => simp at run
    | true =>
    simp only [↓reduceIte] at run
    obtain ⟨shape, five, run⟩ := bound run
    cases shape with
    | false => simp at run
    | true =>
    refine ⟨three, four, five, ?_⟩
    by_cases hosts : plan.fabric.host_switch.val.length = im.host_states.val.length <;>
      by_cases flows : plan.flows.val.length = im.flows.val.length <;>
        simp_all

/-- **An image that `hpcc::alone` accepted** has no selective recovery and no Swift, if it has HPCC. -/
theorem alone_checked {used : Bool} (run : validate.hpcc.alone im = ok (.Ok used)) (on : scalar.image_has_hpcc im = ok true) :
    im.host_states.val.any (·.roce_selective.isSome) = false ∧ scalar.image_has_swift im = ok false := by
  unfold validate.hpcc.alone at run
  simp only [on, bind_ok, ↓reduceIte] at run
  obtain ⟨nscc, _, run⟩ := bound run
  cases nscc with
  | true => simp at run
  | false =>
  obtain ⟨selective, one, run⟩ := bound run
  cases selective with
  | true => simp at run
  | false =>
  obtain ⟨swift, two, run⟩ := bound run
  cases swift with
  | true => simp at run
  | false => exact ⟨selective_none one, two⟩

/-! ## The flags -/

/-- The flags of `ScalarRun` that `run_scalar_event_loop` takes for each choice of `scalar::handlers`: HPCC, spraying, Swift and the options of a port.
    `options` is the answer of `scalar::port_options`. The handlers of PLB have the options also without it. -/
def flagsOf (options : Bool) : scalar.Handlers → Bool × Bool × Bool × Bool
  | .Static => (false, false, false, options)
  | .Swift => (false, false, true, options)
  | .Plb => (false, true, true, true)
  | .Hpcc => (true, false, false, options)
  | .Spray => (false, true, false, options)

/-- **What an image cannot have together** (`hpcc::alone`, `spray::plan`): HPCC with Swift, and a spray plan with HPCC. Swift with a spray plan has PLB,
    and PLB has no credits beside it. -/
structure Unmixed (im : Image) : Prop where
  swift : scalar.image_has_swift im = ok true → scalar.image_has_hpcc im = ok false
  spray : im.spray.isSome = true → scalar.image_has_hpcc im = ok false
  labels : im.spray.isSome = true → scalar.image_has_swift im = ok true →
    image.SimulationImage.has_plb im = ok true ∧ device_pfc.image_has_credit im = ok false

theorem unmixed_of {used : Bool} (alone : validate.hpcc.alone im = ok (.Ok used)) (planned : Planned im) : Unmixed im := by
  refine ⟨fun swift => ?_, fun on => ?_, fun on swift => ?_⟩
  · obtain ⟨hpcc, is⟩ : ∃ b, scalar.image_has_hpcc im = ok b := by
      unfold validate.hpcc.alone at alone
      obtain ⟨b, is, _⟩ := bound alone
      exact ⟨b, is⟩
    cases hpcc with
    | false => exact is
    | true => exact nomatch same (swift.symm.trans (alone_checked alone is).2)
  · obtain ⟨plan, is⟩ := Option.isSome_iff_exists.mp on
    exact (plan_checked (planned plan is).1).2.1
  · obtain ⟨plan, is⟩ := Option.isSome_iff_exists.mp on
    obtain ⟨⟨labels, has, none', credit⟩, _⟩ := plan_checked (planned plan is).1
    cases labels with
    | true => exact ⟨has, credit rfl⟩
    | false => exact nomatch same (swift.symm.trans (none' rfl).1)

/-- What the flags of a run say about its image. -/
structure Driven (HPCC SPRAY SWIFT TRIM : Bool) (im : Image) : Prop where
  hpcc : scalar.image_has_hpcc im = ok HPCC
  spray : SPRAY = im.spray.isSome
  swift : scalar.image_has_swift im = ok SWIFT
  /-- HPCC runs alone. -/
  alone : HPCC = true → SPRAY = false ∧ SWIFT = false
  /-- Swift under a spray plan is PLB. -/
  labels : SPRAY = true → SWIFT = true → TRIM = true ∧ image.SimulationImage.has_plb im = ok true ∧ device_pfc.image_has_credit im = ok false
  /-- Without the flag no port has an option. `PortRows.flag` says what this means. -/
  plain : TRIM = false → scalar.port_options im = ok false
  options : TRIM = true → scalar.port_options im = ok true ∨ SPRAY = true ∧ SWIFT = true

/-- **The choice of the driver says which handlers the image needs.** -/
theorem flags_of {HPCC SPRAY SWIFT TRIM : Bool}
    (driven : ∃ h options, scalar.handlers im = ok h ∧ scalar.port_options im = ok options ∧ flagsOf options h = (HPCC, SPRAY, SWIFT, TRIM))
    (unmixed : Unmixed im) : Driven HPCC SPRAY SWIFT TRIM im := by
  obtain ⟨h, options, run, ports, is⟩ := driven
  unfold scalar.handlers at run
  obtain ⟨swift, one, run⟩ := bound run
  cases swift with
  | true =>
    have two := unmixed.swift one
    cases on : im.spray.isSome with
    | true =>
      simp only [core.option.Option.is_some, on, ↓reduceIte] at run
      cases same run; cases is
      exact ⟨two, on.symm, one, nofun, fun _ _ => ⟨rfl, unmixed.labels on one⟩, nofun, fun _ => .inr ⟨rfl, rfl⟩⟩
    | false =>
      simp only [core.option.Option.is_some, on, Bool.false_eq_true, ↓reduceIte] at run
      cases same run; cases is
      exact ⟨two, on.symm, one, nofun, nofun, fun off => off ▸ ports, fun on => .inl (on ▸ ports)⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨hpcc, two, run⟩ := bound run
  cases hpcc with
  | true =>
    cases same run; cases is
    have off : im.spray.isSome = false := by
      cases on : im.spray.isSome with
      | false => rfl
      | true => exact nomatch same (two.symm.trans (unmixed.spray on))
    exact ⟨two, off.symm, one, fun _ => ⟨rfl, rfl⟩, nofun, fun off => off ▸ ports, fun on => .inl (on ▸ ports)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases on : im.spray.isSome with
    | true =>
      simp only [core.option.Option.is_some, on, ↓reduceIte] at run
      cases same run; cases is
      exact ⟨two, on.symm, one, nofun, nofun, fun off => off ▸ ports, fun on => .inl (on ▸ ports)⟩
    | false =>
      simp only [core.option.Option.is_some, on, Bool.false_eq_true, ↓reduceIte] at run
      cases same run; cases is
      exact ⟨two, on.symm, one, nofun, nofun, fun off => off ▸ ports, fun on => .inl (on ▸ ports)⟩

end DispatchProof.Accept
