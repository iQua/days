import Proof.Dispatch.OnSpec.SprayRoutes
import Proof.Dispatch.OnSpec.SprayOrder

/-! # The choices of a sprayed run

The engine draws a choice when a packet is injected. `injections_selected` says that a call that injects the packets `ps` gives each
of them the choice of the specification, `selectRandom`, `selectPermute` or `selectEcmp`, for the next ordinal of its flow, and the
path of this choice. `DrawsAll x y ps` is what the arms of the engine prove of their calls. For the calls of a run, `InOrder`
([SprayOrder.lean](SprayOrder.lean)) says the same of the packets that the model records. A packet of a flow with PLB gets the label
that the flow has at the start of the call, and counts no ordinal. The flows without PLB in the mode `feedback` are not part of it:
their choice also depends on the penalties of the flow. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Start SpraySpec
open HostArm (kindOf forward decodes sprays)
open SprayProof (decodedLinks fabricOf modeToSpec)

variable {im : Image} {plan : spray.SprayImage} {f g : spray.SprayFlowState}

theorem Routes.aimed {data : Bool} {value : U32} {way : spray.DecodedPath} (is : Routes im plan f value data way) (eq : aim g = aim f) : Routes im plan g value data way := by
  have inputs : labelInputs g = labelInputs f := congrArg (·.2.1) eq
  obtain ⟨_, key, src, dst⟩ := aim_fields eq
  unfold Routes at *
  rw [key, src, dst]
  obtain ⟨a, b, one, two, is⟩ := is
  refine ⟨a, b, one, two, ?_⟩
  unfold labelInputs at inputs
  cases rowF : f.plb <;> cases rowG : g.plb <;> rw [rowF, rowG] at inputs <;> try cases inputs
  · rw [rowF] at is; exact is
  · rw [rowF] at is
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at inputs
    simp only [inputs.2.2.2] at is ⊢; exact is

/-- **The ordinal and the row of PLB of `f` fix the choice**: the flow has PLB, or the mode is not `Feedback`. -/
def Fixes (plan : spray.SprayImage) (f : spray.SprayFlowState) : Prop := plan.config.mode ≠ .Feedback ∨ f.plb ≠ none

/-- **The packet `d` has the choice of the specification for the ordinal `j` of its flow, whose entry is now `f`, and its path.** -/
def GivenChoice (im : Image) (plan : spray.SprayImage) (y : Rust) (d : image.PacketDescriptor) (f : spray.SprayFlowState) (j : Nat) : Prop :=
  ∃ g value way, entryOf plan d.flow = some g ∧ Selects im plan f j value.val ∧
    decodes true y d = ok (some way) ∧ Routes im plan g value (HostArm.forward d.kind) way

/-- The packets of `ps` for the flow `flow`. The engine finds the entry of a flow by this number. -/
def ofFlow (flow : event.FlowId) (ps : List image.PacketDescriptor) : List image.PacketDescriptor :=
  ps.filter fun e => UScalar.cast .Usize e.flow = UScalar.cast .Usize flow

/-- **One injection.** -/
private theorem injection_selected {x y : Rust} {d : image.PacketDescriptor} (steers : Steers true x) (at' : x.image = im) (woven : Woven im plan)
    (has : im.spray = some plan) (draws : Draws true x y d) (fresh : ¬SwitchArm.Noted x d.id.val) :
    (sprays im d = true → ∃ f, entryNow x d.flow = some f ∧ (Fixes plan f → GivenChoice im plan y d f f.send_ordinal.val)) ∧
    ∀ flow f, entryNow x flow = some f → usesPaths f = true → ∃ f', entryNow y flow = some f' ∧ aim f' = aim f ∧ f'.plb = f.plb ∧
      (Fixes plan f → f'.send_ordinal.val = f.send_ordinal.val + (ofFlow flow [d]).length * ordinals plan f) := by
  have D := steers.drawn draws fresh
  have after := D.adds.choosing steers.choosing
  obtain ⟨net, w, z, now, netW, sprayW, run, sprayY⟩ := draws
  have before : Choosing w := steers.choosing.of netW sprayW
  have imW : w.image = im := netW.trans at'
  have I := injected before (fun p is => steers.charted rfl p (netW ▸ is)) (by
    by_contra drawn
    exact fresh ⟨d.id, rfl, by simpa only [drawnFor, sprayW] using drawn⟩) run
  have readX : ∀ flow, entryNow w flow = entryNow x flow := fun _ => by unfold entryNow; rw [sprayW]
  have readY : ∀ flow, entryNow y flow = entryNow z flow := fun _ => by unfold entryNow; rw [sprayY]
  have seats : ∀ {flow f}, entryNow x flow = some f → usesPaths f = true →
      f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length := by
    intro flow f here on
    obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (steers.on rfl)
    obtain ⟨flows, caches, dense, _, aims, _⟩ := steers.choosing.steered plan runtime (at' ▸ has) is
    simp only [entryNow, is, Option.bind_some, dense] at here
    obtain ⟨g, atG, eq⟩ := (aimed aims _).2 f here
    obtain ⟨routed, _, src, dst⟩ := aim_fields eq
    rw [← src, ← dst]
    exact woven.charted.slots g (List.mem_of_getElem? atG) (routed.trans on)
  constructor
  · intro sprayed
    obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
    cases has.symm.trans has'
    obtain ⟨f, here, eq⟩ := entry_aimed steers.choosing at' has (steers.on rfl) entry
    have on : usesPaths f = true := (aim_fields eq).1.trans routed
    obtain ⟨value, next, f', picks, drawn, _, _, _⟩ := I.drew plan f (imW ▸ has) ((readX _).trans here) on
    refine ⟨f, here, fun mode => ?_⟩
    obtain ⟨selects, _⟩ := Picks.selects ⟨_, woven.joined.wired⟩ (seats here on) mode (imW ▸ picks)
    have drawnY : drawnFor y d.id = some value := by simpa only [drawnFor, sprayY] using drawn
    obtain ⟨way, run⟩ := D.path (by rw [Bool.true_and, at']; exact sprayed)
    obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (D.adds.sprays.trans (steers.on rfl))
    have netY : y.image = im := net.trans at'
    have leads' := run
    rw [decodes_choice after (by rw [netY]; exact has) is data entry routed] at leads'
    have noted : choiceAt runtime d.id = some value := by simpa only [drawnFor, is, Option.bind_some] using drawnY
    rw [noted, netY] at leads'
    exact ⟨g, value, way, entry, selects, run,
      OnSpec.routed woven (woven.charted.slots g (List.mem_of_getElem? entry) routed) leads'⟩
  · intro flow f here on
    by_cases own : UScalar.cast .Usize d.flow = UScalar.cast .Usize flow
    · have here' : entryNow x d.flow = some f := by unfold entryNow at here ⊢; rw [own]; exact here
      obtain ⟨value, next, f', picks, _, there, ordinal, eq, kept⟩ := I.drew plan f (imW ▸ has) ((readX _).trans here') on
      refine ⟨f', ?_, eq, kept.1, fun mode => by
        obtain ⟨_, step⟩ := Picks.selects ⟨_, woven.joined.wired⟩ (seats here on) mode (imW ▸ picks)
        simp [ofFlow, own, ordinal, step]⟩
      rw [readY]; unfold entryNow at there ⊢; rw [← own]; exact there
    · exact ⟨f, by rw [readY, I.others flow (fun eq => own eq.symm), readX]; exact here, rfl, rfl, by simp [ofFlow, own]⟩

private theorem selected_all (woven : Woven im plan) (has : im.spray = some plan)
    {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup) {y : Rust} : ∀ {x : Rust}, Steers true x → x.image = im →
      DrawsAll x y ps → (∀ d ∈ ps, ¬SwitchArm.Noted x d.id.val) →
      (∀ e path, decodes true x e = ok (some path) → decodes true y e = ok (some path)) ∧
      ∀ i d, ps[i]? = some d → sprays im d = true →
        ∃ f, entryNow x d.flow = some f ∧ (Fixes plan f → GivenChoice im plan y d f (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length)) := by
  induction ps with
  | nil =>
    rintro x steers _ ⟨net, same'⟩ _
    exact ⟨fun e _ is => (path_congr net steers.choosing (steers.choosing.of net same') (by rw [same'])).trans is, fun _ _ none' => by simp at none'⟩
  | cons d ps more =>
    rintro x steers at' ⟨z, draws, rest⟩ fresh
    simp only [List.map_cons, List.nodup_cons] at distinct
    have D := steers.drawn draws (fresh d List.mem_cons_self)
    obtain ⟨first, steps⟩ := injection_selected steers at' woven has draws (fresh d List.mem_cons_self)
    have steers' : Steers true z := ⟨D.adds.choosing steers.choosing, fun on => D.adds.sprays.trans (steers.on on),
      fun on plan is => steers.charted on plan (draws.1 ▸ is)⟩
    obtain ⟨stays, later⟩ := more distinct.2 steers' (draws.1.trans at') rest fun e mem now => (D.noted _ now).elim
      (fresh e (List.mem_cons_of_mem _ mem)) fun eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
    refine ⟨fun e path is => stays e path (D.stays e path is), fun i e there sprayed => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj there
      obtain ⟨f, here, given⟩ := first sprayed
      refine ⟨f, here, fun mode => ?_⟩
      obtain ⟨g, value, way, entry, selects, run, routes⟩ := given mode
      exact ⟨g, value, way, entry, selects, stays _ _ run, routes⟩
    | succ i =>
      obtain ⟨_, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
      cases has.symm.trans has'
      obtain ⟨f, here, eq⟩ := entry_aimed steers.choosing at' has (steers.on rfl) entry
      obtain ⟨f', now, aims, row, ordinal⟩ := steps e.flow f here ((aim_fields eq).1.trans routed)
      obtain ⟨f2, now2, chosen⟩ := later i e there sprayed
      obtain rfl := Option.some.inj (now.symm.trans now2)
      refine ⟨f, here, fun mode => ?_⟩
      obtain ⟨g', value, way, entry', selects, run, routes⟩ := chosen (by unfold Fixes; rw [row]; exact mode)
      refine ⟨g', value, way, entry', ?_, run, routes⟩
      have selects := selects.aimed aims.symm row.symm
      cases plb : f.plb with
      | some label => unfold Selects at selects ⊢; rw [plb] at selects ⊢; exact selects
      | none =>
      by_cases on : plan.config.mode = .Adaptive
      · simpa only [Selects, plb, on] using selects
      rw [ordinal mode, ordinals_plain plb on, Nat.mul_one, Nat.add_assoc, ← List.length_append] at selects
      rw [List.take_succ_cons]
      exact (show ofFlow e.flow [d] ++ ofFlow e.flow (ps.take i) = ofFlow e.flow (d :: ps.take i) by
        simp only [ofFlow, ← List.filter_append]; rfl) ▸ selects

/-- **Each injection is a step of the specification.** The call injects the packets `ps`, in this order. Then the packet at the place `i`
    gets the choice of the specification for the ordinal of its flow at the start of the call, plus the number of earlier packets of `ps`
    for the same flow, and the path of this choice. -/
theorem injections_selected (woven : Woven im plan) (has : im.spray = some plan)
    {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup) {y : Rust} : ∀ {x : Rust}, HostArm.Still im x → DrawsAll x y ps →
      (∀ d ∈ ps, ¬SwitchArm.Noted x d.id.val) → ∀ i d, ps[i]? = some d → sprays im d = true →
        ∃ f, entryNow x d.flow = some f ∧ (Fixes plan f → GivenChoice im plan y d f (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length)) := by
  intro x still draws fresh
  exact (selected_all woven has distinct ⟨still.choosing, fun _ => still.sprays.trans (by rw [has]; rfl), fun _ p is => by
    rw [still.image] at is; cases has.symm.trans is; exact woven.charted⟩ still.image draws fresh).2

end DispatchProof.OnSpec
