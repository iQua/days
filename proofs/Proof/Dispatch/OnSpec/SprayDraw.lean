import Proof.Dispatch.OnSpec.SprayPath

/-! # The choices of a sprayed run

The engine draws a choice when a packet is injected. `injections_selected` says that a call that injects the packets `ps` gives each
of them the choice of the specification, `selectRandom`, `selectPermute` or `selectEcmp`, for the next ordinal of its flow, and the
path of this choice. `DrawsAll x y ps` is what the arms of the engine prove of their calls. For the calls of a run, `InOrder`
([SprayOrder.lean](SprayOrder.lean)) says the same of the packets that the model records. The mode `feedback` is not part of it: its
choice also depends on the penalties of the flow. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly Start SpraySpec
open HostArm (kindOf forward decodes sprays)
open SprayProof (decodedLinks fabricOf modeToSpec)

/-- The number of shortest paths between the hosts of the entry `f`. -/
def pathCount (plan : spray.SprayImage) (f : spray.SprayFlowState) : Option Nat := do
  let src ← plan.fabric.host_switch.val[f.src_slot.val]?
  let dst ← plan.fabric.host_switch.val[f.dst_slot.val]?
  some ((fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val).candidateCount src.val dst.val)

/-- **The specification draws the choice `value` for the packet with the ordinal `j`** of the flow of the entry `f`. -/
def Selects (im : Image) (plan : spray.SprayImage) (f : spray.SprayFlowState) (j value : Nat) : Prop := match plan.config.mode with
  | .Random => ∃ m, pathCount plan f = some m ∧ selectRandom im.seed.val f.flow_key.val m j = some (value, j + 1)
  | .Permute => ∃ m, pathCount plan f = some m ∧ selectPermute im.seed.val f.flow_key.val m j = some (value, j + 1)
  | .Ecmp => selectEcmp im.seed.val f.flow_key.val plan.config.entropy_count.val j = some (value, j + 1)
  | .Feedback => False

variable {im : Image} {plan : spray.SprayImage} {f g : spray.SprayFlowState}

theorem aim_parts (eq : aim g = aim f) : g.routed = f.routed ∧ g.flow_key = f.flow_key ∧ g.src_slot = f.src_slot ∧ g.dst_slot = f.dst_slot := by
  simpa [aim] using eq

/-- Only the constant part of an entry matters. -/
theorem Selects.aimed {j value : Nat} (is : Selects im plan f j value) (eq : aim g = aim f) : Selects im plan g j value := by
  obtain ⟨_, key, src, dst⟩ := aim_parts eq
  unfold Selects pathCount at *
  rw [key, src, dst]; exact is

theorem Routes.aimed {data : Bool} {value : U32} {way : spray.DecodedPath} (is : Routes im plan f value data way) (eq : aim g = aim f) : Routes im plan g value data way := by
  obtain ⟨_, key, src, dst⟩ := aim_parts eq
  unfold Routes at *
  rw [key, src, dst]; exact is

/-- The shipped count of the paths of a flow is the one of the specification. -/
theorem ways_counted {ep} (wired : SprayProof.FabricWired plan.fabric ep)
    (inside : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length) {m : U32}
    (count : ways plan f = ok m) : pathCount plan f = some m.val := by
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := SprayProof.u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := SprayProof.u32_to_usize_val _
  have here : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ inside.1
  have there : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ inside.2
  unfold ways at count
  rw [StoreProof.vindex _ _ here, StoreProof.vindex _ _ there, bind_ok, bind_ok] at count
  obtain ⟨r, ran, eq⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b _ _ wired.params_match
  obtain rfl := Completion.same (ran.symm.trans count)
  simp only [pathCount, List.getElem?_eq_getElem inside.1, List.getElem?_eq_getElem inside.2, Option.bind_eq_bind, Option.bind_some, eq, srcVal, dstVal]

/-- What the shipped selection returns is the choice of the specification. -/
theorem Picks.selects (wired : ∃ ep, SprayProof.FabricWired plan.fabric ep)
    (inside : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length)
    (mode : plan.config.mode ≠ .Feedback) {value : U32} {next : U64} (picks : Picks plan im.seed f value next) :
    Selects im plan f f.send_ordinal.val value.val ∧ next.val = f.send_ordinal.val + 1 := by
  obtain ⟨ep, wired⟩ := wired
  obtain ⟨m, count, picks⟩ := picks
  have counted : pathCount plan f = some m.val := ways_counted wired inside count
  unfold Selects
  cases kind : plan.config.mode with
  | Feedback => exact absurd kind mode
  | Random =>
    rw [kind] at picks
    have : next.val = f.send_ordinal.val + 1 := by
      dsimp only at picks; unfold selectRandom at picks; split at picks <;> [cases picks; exact (congrArg Prod.snd (Option.some.inj picks)).symm]
    exact ⟨⟨_, counted, this ▸ picks⟩, this⟩
  | Permute =>
    rw [kind] at picks
    have : next.val = f.send_ordinal.val + 1 := by
      dsimp only at picks; unfold selectPermute at picks; split at picks <;> [cases picks; exact (congrArg Prod.snd (Option.some.inj picks)).symm]
    exact ⟨⟨_, counted, this ▸ picks⟩, this⟩
  | Ecmp =>
    rw [kind] at picks
    have : next.val = f.send_ordinal.val + 1 := by
      dsimp only at picks; unfold selectEcmp at picks; split at picks <;> [cases picks; exact (congrArg Prod.snd (Option.some.inj picks)).symm]
    exact ⟨this ▸ picks, this⟩

/-- The entry of a sprayed flow in the sprayer's table has the constant part of the image's entry. -/
theorem entry_aimed {x : Rust} (choosing : Choosing x) (net : x.image = im) (has : im.spray = some plan) (on : x.spray.isSome = true)
    {flow : event.FlowId} (at' : entryOf plan flow = some g) : ∃ f, entryNow x flow = some f ∧ aim f = aim g := by
  obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp on
  obtain ⟨flows, caches, dense, _, aims, _⟩ := choosing.steered plan runtime (net ▸ has) is
  have here := congrArg (·[(UScalar.cast .Usize flow).val]?) aims
  simp only [List.getElem?_map] at here
  unfold entryOf at at'
  rw [at'] at here
  obtain ⟨f, found, eq⟩ := Option.map_eq_some_iff.mp here
  exact ⟨f, by simp only [entryNow, is, Option.bind_some, dense, found], eq⟩

/-- **The packet `d` has the choice of the specification for the ordinal `j` of its flow, and its path.** -/
def GivenChoice (im : Image) (plan : spray.SprayImage) (y : Rust) (d : image.PacketDescriptor) (j : Nat) : Prop :=
  ∃ f value way, entryOf plan d.flow = some f ∧ Selects im plan f j value.val ∧
    decodes true y d = ok (some way) ∧ Routes im plan f value (HostArm.forward d.kind) way

/-- The packets of `ps` for the flow `flow`. The engine finds the entry of a flow by this number. -/
def ofFlow (flow : event.FlowId) (ps : List image.PacketDescriptor) : List image.PacketDescriptor :=
  ps.filter fun e => UScalar.cast .Usize e.flow = UScalar.cast .Usize flow

/-- **One injection.** -/
private theorem injection_selected {x y : Rust} {d : image.PacketDescriptor} (steers : Steers true x) (at' : x.image = im) (woven : Woven im plan)
    (has : im.spray = some plan) (mode : plan.config.mode ≠ .Feedback) (draws : Draws true x y d) (fresh : ¬SwitchArm.Noted x d.id.val) :
    (sprays im d = true → ∃ f, entryNow x d.flow = some f ∧ GivenChoice im plan y d f.send_ordinal.val) ∧
    ∀ flow f, entryNow x flow = some f → f.routed = true → ∃ f', entryNow y flow = some f' ∧ aim f' = aim f ∧
      f'.send_ordinal.val = f.send_ordinal.val + (ofFlow flow [d]).length := by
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
  have seats : ∀ {flow f}, entryNow x flow = some f → f.routed = true →
      f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length := by
    intro flow f here on
    obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (steers.on rfl)
    obtain ⟨flows, caches, dense, _, aims, _⟩ := steers.choosing.steered plan runtime (at' ▸ has) is
    simp only [entryNow, is, Option.bind_some, dense] at here
    obtain ⟨g, atG, eq⟩ := (aimed aims _).2 f here
    obtain ⟨routed, _, src, dst⟩ := aim_parts eq
    rw [← src, ← dst]
    exact woven.charted.slots g (List.mem_of_getElem? atG) (routed.trans on)
  constructor
  · intro sprayed
    obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
    cases has.symm.trans has'
    obtain ⟨f, here, eq⟩ := entry_aimed steers.choosing at' has (steers.on rfl) entry
    have on : f.routed = true := (aim_parts eq).1.trans routed
    obtain ⟨value, next, f', picks, drawn, _, _, _⟩ := I.drew plan f (imW ▸ has) ((readX _).trans here) on
    obtain ⟨selects, _⟩ := Picks.selects ⟨_, woven.joined.wired⟩ (seats here on) mode (imW ▸ picks)
    have drawnY : drawnFor y d.id = some value := by simpa only [drawnFor, sprayY] using drawn
    obtain ⟨way, run⟩ := D.path (by rw [Bool.true_and, at']; exact sprayed)
    obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (D.adds.sprays.trans (steers.on rfl))
    have netY : y.image = im := net.trans at'
    have leads' := run
    rw [decodes_choice after (by rw [netY]; exact has) is data entry routed] at leads'
    have noted : choiceAt runtime d.id = some value := by simpa only [drawnFor, is, Option.bind_some] using drawnY
    rw [noted, netY] at leads'
    exact ⟨f, here, g, value, way, entry, selects.aimed eq.symm, run,
      OnSpec.routed woven (woven.charted.slots g (List.mem_of_getElem? entry) routed) leads'⟩
  · intro flow f here on
    by_cases own : UScalar.cast .Usize d.flow = UScalar.cast .Usize flow
    · have here' : entryNow x d.flow = some f := by unfold entryNow at here ⊢; rw [own]; exact here
      obtain ⟨value, next, f', picks, _, there, ordinal, eq⟩ := I.drew plan f (imW ▸ has) ((readX _).trans here') on
      obtain ⟨_, step⟩ := Picks.selects ⟨_, woven.joined.wired⟩ (seats here on) mode (imW ▸ picks)
      refine ⟨f', ?_, eq, by simp [ofFlow, own, ordinal, step]⟩
      rw [readY]; unfold entryNow at there ⊢; rw [← own]; exact there
    · exact ⟨f, by rw [readY, I.others flow (fun eq => own eq.symm), readX]; exact here, rfl, by simp [ofFlow, own]⟩

private theorem selected_all (woven : Woven im plan) (has : im.spray = some plan) (mode : plan.config.mode ≠ .Feedback)
    {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup) {y : Rust} : ∀ {x : Rust}, Steers true x → x.image = im →
      DrawsAll x y ps → (∀ d ∈ ps, ¬SwitchArm.Noted x d.id.val) →
      (∀ e path, decodes true x e = ok (some path) → decodes true y e = ok (some path)) ∧
      ∀ i d, ps[i]? = some d → sprays im d = true →
        ∃ f, entryNow x d.flow = some f ∧ GivenChoice im plan y d (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length) := by
  induction ps with
  | nil =>
    rintro x steers _ ⟨net, same'⟩ _
    exact ⟨fun e _ is => (path_congr net steers.choosing (steers.choosing.of net same') (by rw [same'])).trans is, fun _ _ none' => by simp at none'⟩
  | cons d ps more =>
    rintro x steers at' ⟨z, draws, rest⟩ fresh
    simp only [List.map_cons, List.nodup_cons] at distinct
    have D := steers.drawn draws (fresh d List.mem_cons_self)
    obtain ⟨first, steps⟩ := injection_selected steers at' woven has mode draws (fresh d List.mem_cons_self)
    have steers' : Steers true z := ⟨D.adds.choosing steers.choosing, fun on => D.adds.sprays.trans (steers.on on),
      fun on plan is => steers.charted on plan (draws.1 ▸ is)⟩
    obtain ⟨stays, later⟩ := more distinct.2 steers' (draws.1.trans at') rest fun e mem now => (D.noted _ now).elim
      (fresh e (List.mem_cons_of_mem _ mem)) fun eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
    refine ⟨fun e path is => stays e path (D.stays e path is), fun i e there sprayed => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj there
      obtain ⟨f, here, g, value, way, entry, selects, run, routes⟩ := first sprayed
      exact ⟨f, here, g, value, way, entry, selects, stays _ _ run, routes⟩
    | succ i =>
      obtain ⟨_, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
      cases has.symm.trans has'
      obtain ⟨f, here, eq⟩ := entry_aimed steers.choosing at' has (steers.on rfl) entry
      obtain ⟨f', now, _, ordinal⟩ := steps e.flow f here ((aim_parts eq).1.trans routed)
      obtain ⟨f2, now2, chosen⟩ := later i e there sprayed
      obtain rfl := Option.some.inj (now.symm.trans now2)
      refine ⟨f, here, ?_⟩
      rw [ordinal, Nat.add_assoc, ← List.length_append] at chosen
      rw [List.take_succ_cons]
      exact (show ofFlow e.flow [d] ++ ofFlow e.flow (ps.take i) = ofFlow e.flow (d :: ps.take i) by
        simp only [ofFlow, ← List.filter_append]; rfl) ▸ chosen

/-- **Each injection is a step of the specification.** The call injects the packets `ps`, in this order. Then the packet at the place `i`
    gets the choice of the specification for the ordinal of its flow at the start of the call, plus the number of earlier packets of `ps`
    for the same flow, and the path of this choice. -/
theorem injections_selected (woven : Woven im plan) (has : im.spray = some plan) (mode : plan.config.mode ≠ .Feedback)
    {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup) {y : Rust} : ∀ {x : Rust}, HostArm.Still im x → DrawsAll x y ps →
      (∀ d ∈ ps, ¬SwitchArm.Noted x d.id.val) → ∀ i d, ps[i]? = some d → sprays im d = true →
        ∃ f, entryNow x d.flow = some f ∧ GivenChoice im plan y d (f.send_ordinal.val + (ofFlow d.flow (ps.take i)).length) := by
  intro x still draws fresh
  exact (selected_all woven has mode distinct ⟨still.choosing, fun _ => still.sprays.trans (by rw [has]; rfl), fun _ p is => by
    rw [still.image] at is; cases has.symm.trans is; exact woven.charted⟩ still.image draws fresh).2

end DispatchProof.OnSpec
