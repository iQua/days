import Proof.Dispatch.OnSpec.PfcProjection
import Proof.Dispatch.OnSpec.PortControl

/-! # The addressed PAUSE or RESUME is a control step

Read the same mask at all eight priorities. A release may cause one
reservation, naming the first open waiter in physical order. No other
field of the base switch changes. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime FelProof.Live EventProof
open Model Completion SwitchArm SwitchReady
open LeanGuard.Days.Semantics
open AdaptivePfcSpec (Site State Holders)
open RailSpec (Node)

theorem to_holders {sets : Paused} {mask : Pfc.PauseMask}
    (read : PfcControl.Reception.Holds HostArm.holders sets mask)
    (outside : ∀ i, 8 ≤ i → mask.getD i [] = []) :
    AdaptivePfcSpec.Reads mask (controllers sets) := by
  intro i
  by_cases lt : i < 8
  · obtain ⟨s, at', eq⟩ := read i lt
    rw [controllers, at']
    exact eq.symm
  · rw [outside i (by omega), controllers, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)]
    rfl

def reserve (st : State) (out : Node) (sets : Paused) (ready : Bool) (spent : Nat) : State :=
  { st with base := st.base.setPort out { st.base.port out with ready }
            held := fun n => if n = out then controllers sets else st.held n
            cursor := st.cursor + spent }

variable {st : State} {site : Site} {n : Node} {via : HostArm.Paths}
    {a : Raw} {seq : U64} {v : View} {q : image.SwitchQueueState}
    {header : image.PfcHeader} {p : image.PfcQueueState} {change : scalar.pfc.Change} {sets : Paused}

theorem control_step (fabric : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (reads : Reads st via n q v) (here : site.port header.controlled_link.val = some n)
    (cursor : seq.val = st.cursor) (port : OnSpec.Port a.key.time_ns.val v)
    (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (which : pfcOf q.pfc = some p) (sound : PauseSound p)
    (command : HostArm.Commands a header p.paused_by_controller change sets) :
    let next := if change.released = true ∧ v.committedService = [] ∧ v.privateState.wake = false
      then (HostArm.firstClear v.privateState.rest.net change.paused v.serviceQueue v.privateState.waiting).map tokenOf
      else none
    let events := (next.toList.map fun id => Host.wake {a with payload := id} seq).map Recorded.wire
    st.step fabric seed policy site (.control (frameAt a header)) =
      some (reserve st n sets (v.privateState.wake || next.isSome) events.length,
        ⟨n, none, none, events⟩) := by
  intro next events
  let f := frameAt a header
  obtain ⟨mask, old, outside⟩ := HostArm.mask_exists p.paused_by_controller
  have small : f.header.priority < 8 := by
    obtain ⟨_, _, _, _, _, hit, _⟩ := command
    change header.priority.val < 8
    simpa using (List.getElem?_eq_some_iff.mp hit).1
  have prior : AdaptivePfcSpec.Reads mask (st.held n) := by
    rw [reads.controllers, held, which]
    exact to_holders old outside
  have assigned := AdaptivePfcSpec.assign_is_pfc f prior (by
    rw [← prior]; exact ordered_mask sound.sets old _ small)
  have actual : (st.held n).assign f = controllers sets := by
    have new := (commanded_sound arrives phase sound.sets command mask old).2.2
    have after := to_holders new (by
      intro i big
      exact (PfcControl.step_other_priority ⟨mask, [], none, false, 0⟩ f
        (show i ≠ f.header.priority by omega)).trans (outside i big))
    exact funext fun i => (assigned i).symm.trans (after i)
  have key : next.map UScalar.val = PfcControl.wake (st.control n mask) f := by
    rw [AdaptivePfcSpec.State.control, reads.traffic, same_waiters, reads.port, ← cursor]
    simp only [queue, Option.map_map, Function.comp_def, packet, Option.map_id_fun']
    exact command_token arrives phase sound.sets command v.privateState.rest.net v.privateState.waiting
      v.committedService v.privateState.wake seq port.words mask old outside
  have choose : next.map UScalar.val =
      (if (!(st.held n).opens f.header.priority && ((st.held n).assign f).opens f.header.priority) &&
          (st.base.port n).busy.isNone && !(st.base.port n).ready then
        ((st.waiting n).find? fun t => ((st.held n).assign f).opens t.priority).map
          PfcControl.SwitchRole.Traffic.payload else none) := by
    rw [key]
    simp only [PfcControl.wake, PfcControl.released, PfcControl.eligible, AdaptivePfcSpec.State.control,
      AdaptivePfcSpec.opens_is_pfc prior, AdaptivePfcSpec.opens_is_pfc assigned,
      Option.isNone_map, List.find?_map, Option.map_map]
    rfl
  have children : events = (next.map UScalar.val).toList.map (PfcControl.child f st.cursor) := by
    rw [← cursor]; exact issued next
  change site.port f.header.controlledLink = some n at here
  change st.step _ _ _ _ (.control f) = _
  simp only [AdaptivePfcSpec.State.step, here, Option.bind_eq_bind, Option.bind_some, ← choose,
    Option.isSome_map, ← children]
  rw [reserve, actual, reads.port]
  rfl

end DispatchProof.OnSpec.Adaptive.Pause
