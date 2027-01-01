import Proof.Dispatch.OnSpec.PfcOneTotal

/-! # Single-port byte counts throughout the dispatch loop -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {B : model.TransitionHandler → Body Rows}
    {c : Containers H M A} {d : Driver A Rust Y} {mode : scalar.ObservationMode}
    {q last : Queue H M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit H M Rust)} {frames : List (Frame Rows)}
    {id slot : Nat} {e : DaysExecutor.Event}

theorem single_start (start : Start.Starts r.net mode x) (valid : Start.Tallied r.net)
    (kinds : Start.Raised r.net) (sync : Synced r.image r.shape x before)
    (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    SingleTotal (before.localState ⟨id, .switch, slot⟩) := by
  have at' := sync.arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨w, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
    x.switch_pfc_orders x.image))[slot]? = some w at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp row
  rw [← eq]
  intro layout
  have count := (Row.layout_length _).mp layout
  simp only [SwitchArm.row, List.length_map] at count
  obtain ⟨p, sole⟩ := List.length_eq_one_iff.mp count
  have balanced := AdaptiveArm.balanced_start start valid kinds here
    (j := 0) (q := p) (by rw [sole]; rfl)
  apply (read_totals (x := x) (slot := slot) (j := 0) (q := p) _ _ _).mpr balanced
  · simp only [decode, SwitchArm.row, sole, List.map_cons, List.map_nil]
  · rfl
  · rw [row_one _ _ _ _ _ sole]
    rfl

theorem single_port (config : PortConfig r) (on : Routing.adaptive r.net = true)
    (sync : Synced r.image r.shape x before) (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (pending : e ∈ before.pending)
    (one : (before.localState ⟨id, .switch, slot⟩).privateState.layout = none) :
    SinglePort e.key.timeNs (before.localState ⟨id, .switch, slot⟩) := by
  have here := port sync mem pending one
  obtain ⟨arena, _, _, _, _, good, _, _, _, _, _, during⟩ := sync
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨w, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [← eq] at here one ⊢
  have configured := (Configured.one (r := w) one).mp (good w (List.mem_of_getElem? row))
  rw [config.ported] at configured
  refine ⟨here, ?_, ?_, List.length_map _, fun q atQ => (configured.2.1 q atQ).1⟩
  · change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
      x.switch_pfc_orders x.image))[slot]? = some w at row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp row
    obtain ⟨q, single⟩ := here.single
    change (s.queues.val.map SwitchArm.erase) = [q] at single
    obtain ⟨z, sole, rfl⟩ := List.map_eq_singleton_iff.mp single
    have trace : r.During x before := during
    have off := unmonitored config.uncontrolled on trace.still (List.mem_of_getElem? found)
      (show z ∈ s.queues.val by rw [sole]; simp)
    simp [onCredit, decode, SwitchArm.row, sole, SwitchArm.erase, off]
  · change w.committed.length ≤ 1
    rw [w.committed_one one]
    cases w.busy <;> simp

theorem single_totals (config : PortConfig r) (on : Routing.adaptive r.net = true)
    (off : r.HPCC = false) (sub : SwitchBodies r B) (start : Start.Starts r.net mode x)
    (valid : Start.Tallied r.net) (kinds : Start.Raised r.net)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSwitch SingleTotal f.node f.input := by
  refine (run.loop.always (OnSwitch SingleTotal) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ member
    cases role
    · trivial
    · exact single_start start valid kinds run.began member
  intro f mem counts
  have length := layouts run f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨z, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  cases role
  · trivial
  simp only [OnSwitch, Layout] at member parent called pending eq counts length ⊢
  subst e st
  intro last
  have first := (layout_of sync _ member).2.2.mpr (length.2.2.mp last)
  exact SingleTotal.step off (single_port config on sync member pending first)
    (at_switch_one first (sub called)) (counts first)

end DispatchProof.OnSpec
