import Proof.Dispatch.OnSpec.PortSound

/-! # Every monitor and controller set in an adaptive run -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {B : model.TransitionHandler → Body Rows}
    {c : Containers H M A} {d : Driver A Rust Y} {mode : scalar.ObservationMode}
    {q last : Queue H M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit H M Rust)} {frames : List (Frame Rows)}
    {st : RoleState Rows .switch} {id slot : Nat}

theorem SoundPorts.one (old : SoundPorts st) : SoundAt st.privateState.rest := by
  intro q p single which
  exact old 0 q p (by simp [Kept.focus, single]) which

theorem SoundAt.one (old : SoundAt st.privateState.rest) (single : st.privateState.rest.queues.length = 1) :
    SoundPorts st := by
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp single
  intro j w p at' which
  cases j with
  | zero =>
    simp only [Kept.focus, one, List.getElem?_cons_zero, Option.toList_some] at at'
    cases List.singleton_inj.mp at'
    exact old q p one which
  | succ => simp [Kept.focus, one] at at'

theorem sound_start (checked : Start.Bound r.net) (start : Start.Starts r.net mode x)
    (sync : Synced r.image r.shape x before) (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    SoundPorts (before.localState ⟨id, .switch, slot⟩) := by
  obtain ⟨s, here, queues, _⟩ := switch_at sync mem
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
  have inside' : slot < r.net.switch_states.val.length := by rw [(List.forall₂_iff_get.mp start.switches).1]; exact inside
  have copy := (List.forall₂_iff_get.mp start.switches).2 slot inside' inside
  simp only [List.get_eq_getElem, eq] at copy
  obtain ⟨_, rows⟩ := copy
  intro j port p at' which
  simp only [Kept.focus, queues, List.getElem?_map] at at'
  cases found : s.queues.val[j]? with
  | none => rw [found] at at'; cases at'
  | some w =>
    rw [found] at at'
    cases List.singleton_inj.mp at'
    obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp found
    have within' : j < r.net.switch_states.val[slot].queues.val.length := by
      rw [(List.forall₂_iff_get.mp rows).1]; exact within
    have same := (List.forall₂_iff_get.mp rows).2 j within' within
    simp only [List.get_eq_getElem, entry] at same
    let orig := r.net.switch_states.val[slot].queues.val[j]
    refine checked.paused _ (List.getElem_mem inside') orig (List.getElem_mem within') p ?_
    rw [← which, same.1]
    change _ = pfcOf (unrecorded (orig.pfc.map Cloned.copiedControl))
    rw [pfcOf_unrecorded]
    rcases orig.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem sound_ports (config : PortConfig r) (sub : SwitchBodies r B) (start : Start.Starts r.net mode x)
    (checked : Start.Bound r.net) (off : r.HPCC = false) (classes : SwitchArrive.Classed r.net)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSwitch SoundPorts f.node f.input := by
  refine (run.loop.always (OnSwitch SoundPorts) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ member
    cases role
    · trivial
    · exact sound_start checked start run.began member
  intro f mem old
  have output := paired_after run f mem
  have length := layouts run f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨z, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, st, res⟩ := f
  cases role
  · trivial
  simp only [OnSwitch, Layout] at member parent called pending eq old output length ⊢
  subst e st
  have first := layout_of sync _ member
  have phased' := phased sync pending
  cases layout : (s.localState ⟨id, .switch, slot⟩).privateState.layout with
  | none =>
    have last := length.2.1.trans (first.2.2.mp layout)
    have next := Monitored.step off (port sync member pending layout) phased' classes
      (at_switch_one layout (sub called)) ⟨first.1, old.one⟩
    exact SoundAt.one next.2 last
  | some ps =>
    have ports := local_ports config sync member pending layout
    have valid : SwitchArrive.Classed (s.localState ⟨id, .switch, slot⟩).privateState.rest.net := first.1 ▸ classes
    rcases at_switch rfl (sub called) with serve | finish | arrive
    · obtain ⟨_, wake, others⟩ := ready_at ports output.1 serve
      exact old.wake others valid wake
    · obtain ⟨_, done, others⟩ := completes_at ports finish
      exact old.completion others done
    · obtain ⟨remote, joined, others⟩ := receives ports output.1 arrive
      rw [remote] at phased'
      exact old.arrival others valid remote phased' joined

end DispatchProof.OnSpec
