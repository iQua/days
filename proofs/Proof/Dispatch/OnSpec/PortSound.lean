import Proof.Dispatch.OnSpec.PortMeter
import Proof.Dispatch.OnSpec.DepthRun
import Proof.Dispatch.OnSpec.SwitchSound

/-! # Controller order and threshold validity for the whole port table -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

variable {H M A Y : Type} {r : Setting H M A Y} {a : Raw} {mark : Bool}
    {st : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    {ps : List PortRow} {p : PortRow} {i j id : Nat} {k part : Kept} {l : Landing Kept}
    {q : image.SwitchQueueState} {line : List Seen}

theorem Entry.sound (step : Entry j r.values.content a mark st l)
    (old : SoundAt st.privateState.rest) : SoundAt l.rest := by
  obtain ⟨q, _, _, _, _, _, out, one, _, _, _, _, _, _, result⟩ := step
  intro after p next which
  apply old q p one
  cases out with
  | high port cut =>
    obtain ⟨_, _, _, _, eq⟩ := result
    rw [eq] at next
    obtain rfl := List.singleton_inj.mp next
    rwa [pfcOf_withPort] at which
  | low act =>
    simp only [GateEffect] at result
    split at result
    · obtain ⟨_, _, _, how, _, _, _, _, _, eq⟩ := result
      rw [eq] at next
      obtain rfl := List.singleton_inj.mp next
      unfold Placed at how
      split at how <;> first
        | (rw [how.2] at which; exact which)
        | (obtain ⟨_, _, _, rfl, _⟩ := how; exact which)
    · obtain ⟨_, _, _, _, _, _, eq⟩ := result
      rw [eq] at next
      cases List.singleton_inj.mp (one.symm.trans next)
      exact which

theorem AtGate.sound (entry : AtGate r a mark st res ps j p l)
    (old : SoundAt (st.privateState.rest.focus j)) (classes : Classed st.privateState.rest.net)
    (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0) : SoundAt l.rest := by
  obtain ⟨seq, step, _⟩ := entry.step
  simp only [gateAt] at step
  split at step
  · exact old.control remote phase step
  · rename_i no
    unfold queueingAt at step
    split at step
    · exact old.metered classes step
    · rename_i off
      exact Entry.sound (r := r) (entry.plain no (Bool.eq_false_iff.mpr off)) old

theorem SoundAt.installed (old : SoundAt (k.focus j)) (ok : SoundAt part) :
    SoundAt ((k.install j part).focus j) := by
  intro q p found which
  simp only [Kept.focus, Kept.install] at found
  split at found
  · rename_i q' one
    by_cases fit : j < k.queues.length
    · rw [List.getElem?_set_self fit] at found
      cases List.singleton_inj.mp found
      exact ok _ _ one which
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt fit)] at found
      cases found
  · exact old _ _ found which

theorem SoundAt.bring (ok : SoundAt l.rest) (id : Nat) (x : SideRecords) :
    SoundAt (l.bring id x).rest := by
  unfold Landing.bring
  split <;> exact ok

/-- Every queue, including a port never sampled by the adaptive policy. -/
def SoundPorts (st : RoleState Rows .switch) : Prop := ∀ j, SoundAt (st.privateState.rest.focus j)

theorem SoundPorts.beside (old : SoundPorts st) (beside : Neighbours st res.nextState ps j)
    (here : SoundAt (res.nextState.privateState.rest.focus j)) : SoundPorts res.nextState := by
  intro i
  by_cases hit : j = i
  · exact hit ▸ here
  obtain ⟨_, _, _, other⟩ := beside
  rw [(other _ hit).2.1]
  exact old i

theorem SoundPorts.arrival (old : SoundPorts st) (beside : Neighbours st res.nextState ps j)
    (classes : Classed st.privateState.rest.net) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (joined : PortReceives r a mark st res ps j) : SoundPorts res.nextState := by
  obtain ⟨row, b, _, entry, _, _, eq, _⟩ := joined
  apply old.beside beside
  rw [eq]
  exact (old j).installed ((entry.sound (old j) classes remote phase).bring _ _)

theorem SoundPorts.wake (old : SoundPorts st) (beside : Neighbours st res.nextState ps j)
    (classes : Classed st.privateState.rest.net) (start : PortReady a st res ps j) : SoundPorts res.nextState := by
  apply old.beside beside
  obtain ⟨p, _, _, rests | ⟨i, id, bit, q, after, time, d, one, _, _, _, _, _, step, _⟩⟩ := start
  · rw [rests.2.2.2.2.1]
    exact old _
  intro w ctl next control
  rcases step with ⟨_, picked, rest⟩ | ⟨_, _, p0, p1, lane, incoming, signals, which, ⟨link, way, _, lanes⟩, settles, rest⟩
  · rw [rest] at next
    obtain rfl := List.singleton_inj.mp next
    exact old j q ctl one (picked.pfc.symm.trans control)
  · rw [rest] at next
    obtain rfl := List.singleton_inj.mp next
    rw [pfcOf_with] at control
    cases control
    obtain ⟨_, known, value⟩ := lane_class lanes
    have small : lane.val < 8 := value ▸ class_small classes known
    have good := old j q p0 one which
    obtain ⟨_, _, moved⟩ := settle_spec good small settles
    exact moved.sound good

theorem SoundPorts.completion (old : SoundPorts st) (beside : Neighbours st res.nextState ps j)
    (step : PortEnds a st res ps j) : SoundPorts res.nextState := by
  apply old.beside beside
  obtain ⟨p, reserve, _, _, _, _, done⟩ := step
  rcases done with ⟨q, _, after, _, _, one, _, _, eq, _⟩ | ⟨_, eq⟩
  · change res.nextState.privateState.rest.focus j =
      { st.privateState.rest.focus j with queues := [{q with scheduler := .WeightedFairQueue after}] } at eq
    rw [eq]
    intro w ctl next which
    cases List.singleton_inj.mp next
    exact old j q ctl one which
  · change res.nextState.privateState.rest.focus j = st.privateState.rest.focus j at eq
    rw [eq]; exact old _

end DispatchProof.OnSpec
