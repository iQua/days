import Proof.Roce.Observe
import Proof.Pfc.HostRoleTick

/-! Link to the M10 tick prefix. Both an empty link and a passing
credit or pause test leave the generator in place for ordinary pacing.
A denied link ends in M10's typed parked result without running pace. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl
open PfcControl.Grid (senderConfig senderState senderView)
open PfcControl.HostRole (Armed Advanced TickPrefix frozen)
open PfcControl.Reception (Sets)

def hostTick (g : FlowGeneratorState) (prior : RoceGenerator) (ctrl : DcqcnController)
    (parent : Event) (stop : U64) (paused : Bool) : SenderResult :=
  RoceSpec.tick (senderConfig prior) (senderState g prior) ctrl.current_rate_bps.val
    parent.key.time_ns.val (controllerDue ctrl) stop.val paused

/-- From a live armed tick to phase one and the snapshot that precedes
it. The timer lookup and the token identify the same generator. -/
theorem tick_prefix (table : Host.Generators) (i : Usize) (g : FlowGeneratorState)
    (prior : RoceGenerator) (parent : Event) (full : Bool)
    (slot : table.items.val[i.val]? = some g) (kind : g.kind = .Roce prior)
    (armed : Armed parent g prior)
    (valid : frozen prior = false →
      Host.WhenDue prior.controller (LeanGuard.Days.Dcqcn.later parent.key.time_ns.val 1)) :
    ∃ before ctrl advance,
      TickPrefix table i g parent prior full before ctrl advance ∧
      senderView before = senderState g prior ∧
      Advanced parent g.flow full (frozen prior) prior.controller ctrl advance := by
  obtain ⟨before, snapshot, view⟩ := HostRole.snapshot_refines full g prior
  obtain ⟨ctrl, advance, phase, applied⟩ :=
    HostRole.phase_one_refines parent g.flow full (frozen prior) prior.controller valid
  exact ⟨_, _, _, HostRole.tick_prefix slot kind armed snapshot phase, view, applied⟩

/-- Ordinary continuation of the PFC, credit and linkless paths. The
clock, token and sender come from the same event. The read is a flow
table lookup, needed only on a window block or for a Full observation. -/
theorem pacing_timer_refines {P : Type} (lookup : ClassRead P) (ctx : P)
    (g : FlowGeneratorState) (prior : RoceGenerator) (next sourced count : U64)
    (parent : Event) (stop : U64) (priority : U8) (full : Bool)
    (before : RoceSenderView) (ctrl : DcqcnController) (advance : Option DcqcnTransitionRecord)
    (kind : g.kind = .Roce prior) (armed : Armed parent g prior)
    (initial : senderView before = senderState g prior)
    (applied : Advanced parent g.flow full (frozen prior) prior.controller ctrl advance)
    (ord : Sequence g prior) (clear : prior.window_parked = false) (varOk : variableOk prior)
    (read : full = true ∨ held g (consumed prior ctrl) → lookup.call_once ctx () = ok (.Ok priority))
    (fits : ¬held g (consumed prior ctrl) →
      tickFits g (consumed prior ctrl) next sourced parent.target count parent.key.time_ns) :
    let r := consumed prior ctrl
    let out := hostTick g prior ctrl parent stop false
    ∃ tick post a k v, qp.pace lookup g r next sourced parent.target count parent g.flow stop ctx =
      ok (.Ok tick, post, a, k, v) ∧
      Paced g r next sourced parent.target count parent.key.time_ns priority out tick post a k v ∧
      senderView before = senderState g prior ∧ senderConfig a = senderConfig prior ∧
      a.pacing_timer_payload = parent.payload ∧
      observed lookup ctx parent priority full advance before post a tick out ∧
      Dispatch parent g.flow tick out := by
  intro r out
  have same : ctrl.config = prior.controller.config := applied.1
  have cfg := consumed_config prior ctrl same
  obtain ⟨tick, post, a, k, v, run, step⟩ :=
    pace_refines lookup ctx g r prior next sourced parent.target count parent g.flow stop priority
      (fun h => read (.inr h)) kind armed.time (consumed_sequence ctrl ord) rfl clear
      (variable_transfer cfg varOk) fits
  rw [show openTick g r parent.key.time_ns stop = out from consumed_tick g prior ctrl _ _ same] at step
  exact ⟨_, _, _, _, _, run, step, initial, step.config.trans cfg, step.token.trans armed.token,
    step.record lookup ctx parent full advance before (fun h => read (.inl h)), step.dispatch parent⟩

/-- No ordinary sender update can add a paused index after the gate
selected an open class. This discharges M10's slot and flow premises. -/
theorem open_inventory {W : Type} {entries : W → List Nat} {table : Host.Generators}
    {stages : Slice (Option CollectiveStage)} {classes : FlowId → Option U8}
    {mask : LeanGuard.Days.Semantics.Pfc.PauseMask} {i : Usize} {flow : FlowDescriptor}
    {parent : Event} {g post link : FlowGeneratorState} {prior a : RoceGenerator}
    {sets out : Sets W} {full : Bool} {before : RoceSenderView}
    {ctrl : DcqcnController} {advance : Option DcqcnTransitionRecord}
    {next sourced count k v stop : U64} {tick : qp.Tick}
    (inv : Reception.Inventory entries sets table stages classes mask)
    (source : HostRole.Located table classes i g prior flow)
    (gate : HostRole.TickEffect entries parent full mask flow.priority i table sets out g prior
      before ctrl advance none link)
    (step : Paced g (consumed prior ctrl) next sourced parent.target count parent.key.time_ns
      flow.priority (hostTick g prior ctrl parent stop false) tick post a k v) :
    Reception.Inventory entries out ⟨table.items.set i post⟩ stages classes mask :=
  HostRole.open_tick_inventory inv source gate step.flow step.installed

theorem paused_tick {parent : Event} {priority : U8} {i : Usize} {g post : FlowGeneratorState}
    {prior : RoceGenerator} {before : Option RoceSenderView} {ctrl : DcqcnController}
    {step : pfc.park.Blocked} (stop : U64) (clear : prior.window_parked = false)
    (paused : PfcControl.Park.Output parent priority i g post prior (consumed prior ctrl) before step) :
    let out := hostTick g prior ctrl parent stop true
    out = ⟨senderState post (consumed prior ctrl), none, none⟩ ∧
      windowFloor post (consumed prior ctrl) =
        RoceSpec.tickFloor (senderConfig prior) parent.key.time_ns.val true false out ∧
      pendingTick out.state = none ∧ mirrors post (consumed prior ctrl) := by
  intro out
  have same : out = ⟨senderState post (consumed prior ctrl), none, none⟩ := paused.sender
  refine ⟨same, by simp [windowFloor, consumed, clear, RoceSpec.tickFloor], ?_, ?_⟩
  · rw [same]
    simp [pendingTick, paused.parked]
  · unfold mirrors
    rw [paused.generator]
    exact ⟨paused.outstanding, paused.outstanding⟩

end RoceProof
