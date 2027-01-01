import Proof.Dispatch.Draws
import Proof.Dispatch.SwitchState
import Proof.Dispatch.OnSpec.SprayStep

/-! # Which packets of a call draw a choice, and in which order

`InOrder` is a rule of the specification for one call: the packets that the call sends for the first time draw their choices one after the other, in the
order of the model's record, and nothing else draws. `drew_in_order` gets it from what the run records of the call (`SwitchArm.Drew`).

In the modes `Random`, `Permute` and `Ecmp` the ordinal of a flow fixes the choice, so each packet has the choice of its own place (`Drawing.place`). A flow
with PLB counts no ordinal: each of its packets gets the label that the flow has when the draws begin. In
the mode `Feedback` the choice also depends on the penalties at the time of the event. There the rule fixes the number and the order of the draws, and
not the value of each one. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec SpraySpec
open Model Completion SwitchArm
open Start (entryOf)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {x y z w : Rust}

/-- **The specification draws the choice `value` for the packet with the ordinal `j`** of the flow of the entry `f`. A flow with PLB gives its current label. -/
def Selects (im : image.SimulationImage) (plan : spray.SprayImage) (f : spray.SprayFlowState) (j value : Nat) : Prop := match f.plb with
  | some row => value = PlbSpec.labelOf im.seed.val f.flow_key.val row.state.moves.val
  | none => match plan.config.mode with
    | .Random => ∃ m, pathCount plan f = some m ∧ selectRandom im.seed.val f.flow_key.val m j = some (value, j + 1)
    | .Permute => ∃ m, pathCount plan f = some m ∧ selectPermute im.seed.val f.flow_key.val m j = some (value, j + 1)
    | .Ecmp => selectEcmp im.seed.val f.flow_key.val plan.config.entropy_count.val j = some (value, j + 1)
    | .Adaptive => value = 0
    | .Feedback | .Static => False

/-- The number of ordinals that a draw of the flow counts: PLB and adaptive routing count none. -/
def ordinals (plan : spray.SprayImage) (f : spray.SprayFlowState) : Nat :=
  if f.plb.isSome = true then 0 else match plan.config.mode with
    | .Adaptive => 0
    | _ => 1

variable {f g : spray.SprayFlowState}

/-- Whether a flow has PLB is in the constant part of its entry. -/
theorem plain_aimed (aims : aim g = aim f) : g.plb = none ↔ f.plb = none := by
  have eq : labelInputs g = labelInputs f := congrArg (·.2.1) aims
  unfold labelInputs at eq
  constructor <;> intro is <;> rw [is] at eq
  · exact Option.map_eq_none_iff.mp eq.symm
  · exact Option.map_eq_none_iff.mp eq

theorem ordinals_aimed (aims : aim g = aim f) : ordinals plan g = ordinals plan f := by
  have := plain_aimed aims
  unfold ordinals
  cases one : g.plb <;> cases two : f.plb <;> simp_all

theorem ordinals_plain (plain : f.plb = none) (mode : plan.config.mode ≠ .Adaptive) : ordinals plan f = 1 := by
  unfold ordinals
  rw [plain]
  cases h : plan.config.mode <;> first | rfl | exact (mode h).elim

theorem ordinals_adaptive (on : plan.config.mode = .Adaptive) : ordinals plan f = 0 := by
  simp [ordinals, on]

/-- Only the constant part of an entry and its row of PLB matter. -/
theorem Selects.aimed {j value : Nat} (is : Selects im plan f j value) (eq : aim g = aim f) (row : g.plb = f.plb) : Selects im plan g j value := by
  obtain ⟨_, key, src, dst⟩ := aim_fields eq
  unfold Selects pathCount at *
  rw [row, key, src, dst]; exact is

/-- What the shipped selection returns is the choice of the specification. -/
theorem Picks.selects (wired : ∃ ep, SprayProof.FabricWired plan.fabric ep)
    (inside : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length)
    (mode : plan.config.mode ≠ .Feedback ∨ f.plb ≠ none) {value : U32} {next : U64} (picks : Picks plan im.seed f value next) :
    Selects im plan f f.send_ordinal.val value.val ∧ next.val = f.send_ordinal.val + ordinals plan f := by
  obtain ⟨ep, wired⟩ := wired
  unfold Picks at picks
  unfold ordinals
  cases row : f.plb with
  | some labelled =>
    rw [row] at picks
    exact ⟨by unfold Selects; rw [row]; exact picks.1, by simp [picks.2.2]⟩
  | none =>
  rw [row] at picks
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  obtain ⟨m, count, picks⟩ := picks
  have counted : pathCount plan f = some m.val := ways_counted wired inside count
  unfold Selects
  rw [row]
  cases kind : plan.config.mode with
  | Adaptive =>
    rw [kind] at picks
    obtain ⟨rfl, rfl⟩ := picks
    exact ⟨rfl, rfl⟩
  | Feedback => exact absurd kind (mode.resolve_right fun off => off row)
  | Static => rw [kind] at picks; exact picks.elim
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

/-- **The turn of the packet `d`.** The packet has no choice yet. If its flow is sprayed, the packet gets a choice, and the flow counts one ordinal, or none
    if it uses PLB or adaptive routing. In the modes other than `Feedback`, and for each flow with PLB, it is the choice of the specification for the ordinal that the flow had. No other packet and no other flow changes. If the
    flow is not sprayed, nothing changes. -/
inductive NextDraw (im : image.SimulationImage) (plan : spray.SprayImage) (x y : Rust) (d : image.PacketDescriptor) : Prop
  | plain (off : ∀ f, entryNow x d.flow = some f → usesPaths f ≠ true) (flows : ∀ flow, entryNow y flow = entryNow x flow)
      (choices : ∀ p, drawnFor y p = drawnFor x p)
  | draws (f f' : spray.SprayFlowState) (value : U32) (fresh : drawnFor x d.id = none) (was : entryNow x d.flow = some f) (routed : usesPaths f = true)
      (is : entryNow y d.flow = some f') (aims : aim f' = aim f) (row : f'.plb = f.plb)
      (counts : f'.send_ordinal.val = f.send_ordinal.val + ordinals plan f)
      (has : drawnFor y d.id = some value) (spec : plan.config.mode ≠ .Feedback ∨ f.plb ≠ none → Selects im plan f f.send_ordinal.val value.val)
      (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize d.flow → entryNow y other = entryNow x other)
      (choices : ∀ p, p ≠ d.id → drawnFor y p = drawnFor x p)

/-- The packets `ps` have their turns, in this order, and nothing else changes the sprayer. -/
def Drawing (im : image.SimulationImage) (plan : spray.SprayImage) : Rust → Rust → List image.PacketDescriptor → Prop
  | x, y, [] => y.spray = x.spray
  | x, y, d :: ps => ∃ z, NextDraw im plan x z d ∧ Drawing im plan z y ps

/-- Each flow has the same ordinal in both states, and the same key, route and ends. -/
def SameOrdinals (x y : Rust) : Prop :=
  ∀ flow, (entryNow y flow).map (fun f => (f.send_ordinal, aim f)) = (entryNow x flow).map fun f => (f.send_ordinal, aim f)

theorem SameOrdinals.entry (h : SameOrdinals x y) {flow : event.FlowId} {f : spray.SprayFlowState} (here : entryNow x flow = some f) :
    ∃ g, entryNow y flow = some g ∧ g.send_ordinal = f.send_ordinal ∧ aim g = aim f := by
  have := h flow
  rw [here, Option.map_some] at this
  obtain ⟨g, there, eq⟩ := Option.map_eq_some_iff.mp this
  exact ⟨g, there, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- **The draws of one call**, from `z` to `y`. `seen` is what the model records for the event `e`. First, from `z` to `w`, no flow counts a draw, and
    only a reply can get a choice. Then the packets that the call sends for the first time (`firstSent`) have their turns, in the order of the record. They
    have different numbers, and none of them has a choice before. -/
def InOrder (im : image.SimulationImage) (plan : spray.SprayImage) (z y : Rust) (e : Event) (seen : List PacketDescriptor) : Prop :=
  ∃ w ps, SameOrdinals z w ∧ (∀ p, drawnFor w p ≠ none → drawnFor z p ≠ none ∨ ∃ q ∈ seen, q.id = p.val ∧ q.kind = .feedback) ∧
    (∀ d ∈ ps, drawnFor w d.id = none) ∧ (ps.map (·.id.val)).Nodup ∧
    Drawing im plan w y ps ∧ ps.map (Trace.descriptor HostArm.kindOf) = firstSent im e seen

/-! ## The run gives the rule -/

private theorem same_entries (same : y.spray = x.spray) (flow : event.FlowId) : entryNow y flow = entryNow x flow := by unfold entryNow; rw [same]
private theorem same_choices (same : y.spray = x.spray) (p : U64) : drawnFor y p = drawnFor x p := by unfold drawnFor; rw [same]

/-- One packet. -/
private theorem next_draw (woven : Woven im plan) (has : im.spray = some plan) {d : image.PacketDescriptor} (choosing : Choosing x) (net : x.image = im)
    (bare : drawnFor x d.id = none) (draws : Draws true x z d) : NextDraw im plan x z d ∧ Choosing z := by
  obtain ⟨netZ, w, u, now, netW, sprayW, run, sprayZ⟩ := draws
  have before : Choosing w := choosing.of netW sprayW
  have I := injected before (fun p is => by rw [netW, net] at is; cases has.symm.trans is; exact woven.charted)
    (by rw [same_choices sprayW]; exact bare) run
  have readX := same_entries sprayW
  have readZ := same_entries sprayZ
  refine ⟨?_, I.choosing.of (netZ.trans (netW.symm.trans (by obtain ⟨⟨_, eq⟩, _⟩ := I; rw [eq]))) sprayZ⟩
  by_cases on : ∃ f, entryNow x d.flow = some f ∧ usesPaths f = true
  · obtain ⟨f, here, routed⟩ := on
    obtain ⟨value, next, f', picks, drawn, there, ordinal, eq, kept⟩ := I.drew plan f (by rw [netW, net]; exact has) ((readX _).trans here) routed
    have picks : Picks plan im.seed f value next := by rw [netW, net] at picks; exact picks
    have counts : next.val = f.send_ordinal.val + ordinals plan f ∧ (plan.config.mode ≠ .Feedback ∨ f.plb ≠ none → Selects im plan f f.send_ordinal.val value.val) := by
      by_cases blocks : plan.config.mode = .Feedback ∧ f.plb = none
      · obtain ⟨mode, plain⟩ := blocks
        unfold Picks at picks
        rw [plain] at picks
        obtain ⟨_, _, picks⟩ := picks
        rw [mode] at picks
        exact ⟨by unfold ordinals; rw [plain, mode]; exact picks, fun other => absurd mode (other.resolve_right fun off => off plain)⟩
      · have mode : plan.config.mode ≠ .Feedback ∨ f.plb ≠ none := by
          by_cases mode : plan.config.mode = .Feedback
          · exact .inr fun plain => blocks ⟨mode, plain⟩
          · exact .inl mode
        have seats : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length := by
          cases is : x.spray with
          | none => simp [entryNow, is] at here
          | some runtime =>
          obtain ⟨flows, caches, dense, _, aims, _⟩ := choosing.steered plan runtime (net ▸ has) is
          simp only [entryNow, is, Option.bind_some, dense] at here
          obtain ⟨g, atG, eq⟩ := (aimed aims _).2 f here
          obtain ⟨routed', _, src, dst⟩ := aim_fields eq
          rw [← src, ← dst]
          exact woven.charted.slots g (List.mem_of_getElem? atG) (routed'.trans routed)
        obtain ⟨selects, step⟩ := Picks.selects ⟨_, woven.joined.wired⟩ seats mode picks
        exact ⟨step, fun _ => selects⟩
    exact .draws f f' value bare here routed ((readZ _).trans there) eq kept.1 (by rw [ordinal]; exact counts.1) ((same_choices sprayZ _).trans drawn) counts.2
      (fun other ne => by rw [readZ, I.others other ne, readX]) fun p ne => by rw [same_choices sprayZ, I.keeps p ne, same_choices sprayW]
  · have off : ∀ f, entryNow x d.flow = some f → usesPaths f ≠ true := fun f here routed => on ⟨f, here, routed⟩
    obtain ⟨own, mine⟩ := I.idle fun f here => off f ((readX _).symm.trans here)
    refine .plain off (fun flow => ?_) fun p => ?_
    · rw [readZ]
      by_cases eq : UScalar.cast .Usize flow = UScalar.cast .Usize d.flow
      · have same : ∀ v, entryNow v flow = entryNow v d.flow := fun v => by unfold entryNow; rw [eq]
        rw [same, same, own, readX]
      · rw [I.others flow eq, readX]
    · rw [same_choices sprayZ]
      by_cases eq : p = d.id
      · rw [eq, mine, same_choices sprayW]
      · rw [I.keeps p eq, same_choices sprayW]

/-- No turn gives a choice to another packet. -/
theorem NextDraw.bare {d : image.PacketDescriptor} (h : NextDraw im plan x z d) {p : U64} (other : p ≠ d.id) : drawnFor z p = drawnFor x p := by
  cases h with
  | plain _ _ choices => exact choices p
  | draws _ _ _ _ _ _ _ _ _ _ _ _ _ choices => exact choices p other

private theorem apart {d : image.PacketDescriptor} {ps : List image.PacketDescriptor} (distinct : ((d :: ps).map (·.id.val)).Nodup) :
    (ps.map (·.id.val)).Nodup ∧ ∀ e ∈ ps, e.id ≠ d.id := by
  rw [List.map_cons, List.nodup_cons] at distinct
  exact ⟨distinct.2, fun e mem eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := fun e : image.PacketDescriptor => e.id.val) mem)⟩

private theorem drawing (woven : Woven im plan) (has : im.spray = some plan) {ps : List image.PacketDescriptor} :
    ∀ {x : Rust}, Choosing x → x.image = im → DrawsEach x y ps → (∀ d ∈ ps, drawnFor x d.id = none) → (ps.map (·.id.val)).Nodup →
      Drawing im plan x y ps := by
  induction ps with
  | nil => exact fun _ _ rest _ _ => rest.2
  | cons d ps more =>
    rintro x choosing net ⟨z, one, rest⟩ bare distinct
    obtain ⟨distinct, others⟩ := apart distinct
    have ⟨turn, after, netZ⟩ : NextDraw im plan x z d ∧ Choosing z ∧ z.image = im := by
      rcases one with draws | ⟨off, netZ, sprayZ⟩
      · obtain ⟨turn, after⟩ := next_draw woven has choosing net (bare d List.mem_cons_self) draws
        exact ⟨turn, after, draws.1.trans net⟩
      · exact ⟨.plain off (same_entries sprayZ) (same_choices sprayZ), choosing.of netZ sprayZ, netZ.trans net⟩
    exact ⟨z, turn, more after netZ rest (fun e mem => (turn.bare (others e mem)).trans (bare e (List.mem_cons_of_mem _ mem))) distinct⟩

/-- **What the run records of a call is the rule**, for each state of a run with a sprayer. -/
theorem drew_in_order (woven : Woven im plan) (has : im.spray = some plan) {e : Event} {seen : List PacketDescriptor} (choosing : Choosing z)
    (net : z.image = im) (on : z.spray.isSome = true) (drew : Drew z y e seen) : InOrder im plan z y e seen := by
  obtain ⟨w, ps, ⟨netW, counts⟩, after, noted, bare, distinct, each, same⟩ := drew on choosing
  refine ⟨w, ps, fun flow => ?_, fun p now => (noted p now).imp_right fun ⟨q, is, eq, kind, _⟩ => ⟨q, is, eq, kind⟩, bare, distinct, drawing woven has after (netW.trans net) each bare distinct, net ▸ same⟩
  have count := counts flow
  cases here : entryNow z flow with
  | none => rw [here, Option.map_none, Option.map_eq_none_iff] at count; rw [count]
  | some f =>
  rw [here, Option.map_some] at count
  obtain ⟨g, there, eq⟩ := Option.map_eq_some_iff.mp count
  rw [there, Option.map_some, Option.map_some, eq]
  suffices aims : aim g = aim f by rw [aims]
  have fixed : ∀ {v : Rust} {f}, Choosing v → v.image = im → entryNow v flow = some f →
      ∃ g, plan.flows.val[(UScalar.cast .Usize flow).val]? = some g ∧ aim g = aim f := by
    intro v f choosing net here
    cases is : v.spray with
    | none => simp [entryNow, is] at here
    | some runtime =>
    obtain ⟨flows, caches, dense, _, aims, _⟩ := choosing.steered plan runtime (net ▸ has) is
    simp only [entryNow, is, Option.bind_some, dense] at here
    exact (aimed aims _).2 f here
  obtain ⟨p, one, eq1⟩ := fixed choosing net here
  obtain ⟨q, two, eq2⟩ := fixed after (netW.trans net) there
  cases one.symm.trans two
  exact eq2.symm.trans eq1

/-- The rule reads only the sprayer of the two states. -/
theorem InOrder.of {z' y' : Rust} {e : Event} {seen : List PacketDescriptor} (h : InOrder im plan z y e seen) (first : z'.spray = z.spray)
    (last : y'.spray = y.spray) : InOrder im plan z' y' e seen := by
  obtain ⟨w, ps, counts, noted, bare, distinct, draws, same⟩ := h
  refine ⟨w, ps, fun flow => by rw [same_entries first]; exact counts flow, fun p now => (noted p now).imp_left fun old => ?_, bare, distinct,
    ?_, same⟩
  · rw [same_choices first]; exact old
  · clear counts noted bare distinct same
    induction ps generalizing w with
    | nil => exact last.trans draws
    | cons d ps more => obtain ⟨u, turn, rest⟩ := draws; exact ⟨u, turn, more u rest⟩

/-! ## What the rule says of a flow and of a packet -/

/-- The number of packets of `seen` for the flow `flow`. The engine finds the entry of a flow by this number. -/
def turns (flow : event.FlowId) (seen : List PacketDescriptor) : Nat :=
  (seen.filter fun q => q.flow % 2 ^ UScalarTy.Usize.numBits = (UScalar.cast .Usize flow).val).length

private theorem turns_cons (flow : event.FlowId) (d : image.PacketDescriptor) (ps : List PacketDescriptor) :
    turns flow (Trace.descriptor HostArm.kindOf d :: ps) = turns flow ps + if UScalar.cast .Usize d.flow = UScalar.cast .Usize flow then 1 else 0 := by
  have eq : ((Trace.descriptor HostArm.kindOf d).flow % 2 ^ UScalarTy.Usize.numBits = (UScalar.cast .Usize flow).val) ↔
      UScalar.cast .Usize d.flow = UScalar.cast .Usize flow := by
    rw [show (Trace.descriptor HostArm.kindOf d).flow = d.flow.val from rfl, ← UScalar.cast_val_eq]
    exact ⟨UScalar.eq_of_val_eq, congrArg _⟩
  unfold turns
  rw [List.filter_cons]
  by_cases own : UScalar.cast .Usize d.flow = UScalar.cast .Usize flow
  · rw [ite_eq_left (decide_eq_true (eq.mpr own)), List.length_cons, ite_eq_left own]
  · rw [ite_eq_right (by simpa using fun h => own (eq.mp h)), ite_eq_right own]; rfl

/-- One turn: the flow of the packet counts one ordinal if it is sprayed, and no other flow does. -/
private theorem NextDraw.counts' {d : image.PacketDescriptor} (h : NextDraw im plan x z d) {flow : event.FlowId} {f : spray.SprayFlowState}
    (here : entryNow x flow = some f) : ∃ g, entryNow z flow = some g ∧ aim g = aim f ∧ g.plb = f.plb ∧
      g.send_ordinal.val = f.send_ordinal.val + if usesPaths f = true ∧ UScalar.cast .Usize d.flow = UScalar.cast .Usize flow then ordinals plan f else 0 := by
  have same : UScalar.cast .Usize d.flow = UScalar.cast .Usize flow → ∀ v, entryNow v flow = entryNow v d.flow := fun eq v => by
    unfold entryNow; rw [eq]
  cases h with
  | plain off flows _ =>
    refine ⟨f, (flows flow).trans here, rfl, rfl, ?_⟩
    rw [ite_eq_right fun ⟨on, eq⟩ => off f ((same eq x).symm.trans here) on]; rfl
  | draws g g' value _ was routed is aims row counts _ _ others _ =>
    by_cases eq : UScalar.cast .Usize d.flow = UScalar.cast .Usize flow
    · cases was.symm.trans ((same eq x).symm.trans here)
      exact ⟨g', (same eq z).trans is, aims, row, by rw [ite_eq_left ⟨routed, eq⟩]; exact counts⟩
    · exact ⟨f, (others flow fun h => eq h.symm).trans here, rfl, rfl, by rw [ite_eq_right fun h => eq h.2]; rfl⟩

/-- **A sprayed flow counts one ordinal for each of its packets**, and a flow with PLB or another flow counts none. -/
theorem Drawing.counts {ps : List image.PacketDescriptor} {flow : event.FlowId} : ∀ {x : Rust} {f : spray.SprayFlowState}, Drawing im plan x y ps →
    entryNow x flow = some f → ∃ g, entryNow y flow = some g ∧ aim g = aim f ∧ g.plb = f.plb ∧
      g.send_ordinal.val = f.send_ordinal.val + if usesPaths f = true then turns flow (ps.map (Trace.descriptor HostArm.kindOf)) * ordinals plan f else 0 := by
  induction ps with
  | nil => exact fun rest here => ⟨_, (same_entries rest flow).trans here, rfl, rfl, by simp [turns]⟩
  | cons d ps more =>
    rintro x f ⟨z, turn, rest⟩ here
    obtain ⟨g, there, aims, row, one⟩ := turn.counts' here
    obtain ⟨g', after, aims', row', two⟩ := more rest there
    refine ⟨g', after, aims'.trans aims, row'.trans row, ?_⟩
    rw [two, one, (aim_fields aims).1, show ordinals plan g = ordinals plan f by unfold ordinals; rw [row], List.map_cons, turns_cons]
    by_cases on : usesPaths f = true
    · simp only [on, true_and, ite_true]; split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> omega
    · simp [on]

/-- A packet without a turn keeps its choice. -/
theorem Drawing.keeps {ps : List image.PacketDescriptor} {p : U64} : ∀ {x : Rust}, Drawing im plan x y ps → (∀ d ∈ ps, p ≠ d.id) →
    drawnFor y p = drawnFor x p := by
  induction ps with
  | nil => exact fun rest _ => same_choices rest p
  | cons d ps more =>
    rintro x ⟨z, turn, rest⟩ other
    exact (more rest fun e mem => other e (List.mem_cons_of_mem _ mem)).trans (turn.bare (other d List.mem_cons_self))

/-- **Each packet of a sprayed flow has the choice of its own place**: the specification draws it for the ordinal of the flow before the call, plus the
    number of earlier packets of this flow. A packet of a flow with PLB has the label of the flow before the call. This does not speak of the other flows in the
    mode `Feedback`. -/
theorem Drawing.place {ps : List image.PacketDescriptor} : ∀ {x : Rust}, Drawing im plan x y ps →
    (ps.map (·.id.val)).Nodup → ∀ i d, ps[i]? = some d → ∀ f, entryNow x d.flow = some f → usesPaths f = true → plan.config.mode ≠ .Feedback ∨ f.plb ≠ none →
      ∃ value, drawnFor y d.id = some value ∧
        Selects im plan f (f.send_ordinal.val + turns d.flow ((ps.take i).map (Trace.descriptor HostArm.kindOf))) value.val := by
  induction ps with
  | nil => intro x _ _ i d at'; simp at at'
  | cons e ps more =>
    rintro x ⟨z, turn, rest⟩ distinct i d at' f here routed mode
    obtain ⟨distinct, others⟩ := apart distinct
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      cases turn with
      | plain off => exact absurd routed (off f here)
      | draws f₀ f' value _ was _ _ _ _ _ has spec _ _ =>
        cases was.symm.trans here
        exact ⟨value, (rest.keeps fun e mem eq => others e mem eq.symm).trans has, by simpa [turns] using spec mode⟩
    | succ i =>
      obtain ⟨g, there, aims, row, one⟩ := turn.counts' here
      obtain ⟨value, has, selects⟩ := more rest distinct i d at' g there ((aim_fields aims).1.trans routed) (by rw [row]; exact mode)
      refine ⟨value, has, ?_⟩
      have := selects.aimed aims.symm row.symm
      cases plb : f.plb with
      | some label => unfold Selects at this ⊢; rw [plb] at this ⊢; exact this
      | none =>
      by_cases on : plan.config.mode = .Adaptive
      · simpa only [Selects, plb, on] using this
      rw [one, ordinals_plain plb on] at this
      rw [List.take_succ_cons, List.map_cons, turns_cons]
      simp only [routed, true_and] at this
      rw [Nat.add_comm (turns _ _), ← Nat.add_assoc]; exact this

end DispatchProof.OnSpec
