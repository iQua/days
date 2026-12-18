import Proof.QueuePfc.Controller

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open LeanGuard.Days.Semantics.Pfc LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet Event)
open private LeanGuard.Days.LinkReplay.applyFrame from LeanGuard.Days.LinkReplay

/-- Composition through the extracted mutable state selector. A missing
    PFC state corresponds to InvalidSchedulerState in the selected queue.
    The last result is permission to search for eligible service, before
    performing that search. -/
def switchFrame (q : SwitchQueueState) (e : RustQueuePfc.event.Event) (h : PfcHeader) :
    Result (Option (SwitchQueueState × Bool × Bool)) := do
  let (pfc, back) ← q.pfc_state_mut
  match pfc with
  | none => ok none
  | some s =>
    let (after, wake) ← switchControl s h.priority e.key.origin_node h.pause
    ok (some (back (some after), wake, wake && q.in_service.isNone && !q.tx_ready_pending))

theorem no_control_refines (q : SwitchQueueState) (e : RustQueuePfc.event.Event) (h : PfcHeader)
    (missing : q.pfc_state = ok none) : switchFrame q e h = ok none := by
  obtain ⟨get, put⟩ := switch_access_refines q
  rw [get, Result.ok.injEq] at missing
  simp only [switchFrame, put, missing, bind_ok, Aeneas.Std.uncurry]

theorem switch_frame_refines (q : SwitchQueueState) (e : RustQueuePfc.event.Event) (h : PfcHeader)
    (s : PfcQueueState) (picked : q.pfc_state = ok (some s)) :
    switchFrame q e h =
      if hi : h.priority.val < 8 then
        let next := changed s.paused_by_controller h.priority hi e.key.origin_node h.pause
        let after := {s with paused_by_controller := next}
        let wake := resumed (selected s.paused_by_controller h.priority hi) e.key.origin_node h.pause
        ok (some ({q with pfc := some (.Pfc after)}, wake,
          wake && q.in_service.isNone && !q.tx_ready_pending))
      else fail .arrayOutOfBounds := by
  have put := (switch_access_refines q).2
  have which := (switch_picked_iff q s).mp picked
  by_cases hi : h.priority.val < 8 <;>
    simp [switchFrame, put, Aeneas.Std.uncurry, switch_control_refines, hi,
      which, view, replace]

/-- On a final resume the host removes exactly this class's parked
    generator positions. The restart loop itself is outside this step. -/
def hostFrame (s : HostPfcState) (e : RustQueuePfc.event.Event) (h : PfcHeader) :
    Result (HostPfcState × Bool × List Usize) := do
  let (after, wake) ← hostControl s h.priority e.key.origin_node h.pause
  if !wake then ok (after, false, [])
  else
    let parked ← after.pause_parked.index_usize (slot h.priority)
    let cleared ← after.pause_parked.update (slot h.priority) []
    ok ({after with pause_parked := cleared}, true, parked)

theorem host_frame_refines (s : HostPfcState) (e : RustQueuePfc.event.Event) (h : PfcHeader) :
    hostFrame s e h =
      if hi : h.priority.val < 8 then
        let next := changed s.paused_by_controller h.priority hi e.key.origin_node h.pause
        let wake := resumed (selected s.paused_by_controller h.priority hi) e.key.origin_node h.pause
        let parked := s.pause_parked.val[h.priority.val]'(bound _ h.priority hi)
        let held := if wake then s.pause_parked.set (slot h.priority) [] else s.pause_parked
        ok ({s with paused_by_controller := next, pause_parked := held},
          wake, if wake then parked else [])
      else fail .arrayOutOfBounds := by
  by_cases hi : h.priority.val < 8
  · simp only [hostFrame, host_control_refines, dite_eq_left hi, bind_ok, Aeneas.Std.uncurry,
      read_index, write_index, ite_eq_left hi]
    cases resumed (selected s.paused_by_controller h.priority hi) e.key.origin_node h.pause <;> rfl
  · simp [hostFrame, host_control_refines, hi]

/-- The resulting host and switch controller arrays agree with a single
    updated LeanGuard mask. Both extracted predicates read its eligibility. -/
theorem control_step_refines (s : PfcQueueState) (host : HostPfcState) (mask : PauseMask)
    (switch : reflects s.paused_by_controller mask)
    (source : reflects host.paused_by_controller mask)
    (i : U8) (hi : i.val < 8) (owner : U64) (add : Bool)
    (sorted : ordered (selected s.paused_by_controller i hi)) :
    let after := applyControl mask i.val owner.val (action (command add))
    let wake := !eligible mask i.val && eligible after i.val
    ∃ sq hq, switchControl s i owner add = ok (sq, wake) ∧
      hostControl host i owner add = ok (hq, wake) ∧
      reflects sq.paused_by_controller after ∧ reflects hq.paused_by_controller after ∧
      ∀ j, j.val < 8 → sq.is_paused (slot j) = ok (!eligible after j.val) ∧
        hq.is_paused (slot j) = ok (!eligible after j.val) := by
  intro after wake
  have same : selected host.paused_by_controller i hi = selected s.paused_by_controller i hi :=
    names_injective ((source i hi).symm.trans (switch i hi))
  have wakeup : resumed (selected s.paused_by_controller i hi) owner add = wake :=
    wakeup_refines mask i _ owner add sorted (switch i hi)
  let sq := {s with paused_by_controller := changed s.paused_by_controller i hi owner add}
  let hq := {host with paused_by_controller := changed host.paused_by_controller i hi owner add}
  have sw : reflects sq.paused_by_controller after :=
    reflects_after _ mask i hi owner add sorted switch
  have hs : reflects hq.paused_by_controller after :=
    reflects_after _ mask i hi owner add (by rw [same]; exact sorted) source
  refine ⟨sq, hq, ?_, ?_, sw, hs, ?_⟩
  · rw [switch_control_refines, dite_eq_left hi, wakeup]
  · rw [host_control_refines, dite_eq_left hi, same, wakeup]
  · intro j hj
    exact ⟨switch_eligibility sq after sw j hj, host_eligibility hq after hs j hj⟩

/-- On the real controller-edge domain, the typed control record passes
    the row checker and the switch update yields exactly the controller
    list stored by replay. Nothing is assumed about other priorities. -/
theorem switch_replay_refines (ps : Pauses) (q : Queue) (event : Event) (p : Packet)
    (line : Nat) (e : RustQueuePfc.event.Event) (header : PfcHeader)
    (same : SameFrame e header event p) (held : Pause)
    (found : lookup ps (e.target.val, header.priority.val) "PFC pause state" = .ok held)
    (port : SwitchQueueState) (queue : U64) (s : PfcQueueState)
    (picked : port.pfc_state = ok (some s)) (hi : header.priority.val < 8)
    (xs : List U64) (slotBefore : selected s.paused_by_controller header.priority hi = xs)
    (controllers : held.controllers = names xs) (sorted : ordered xs)
    (legal : allowed q e header xs) (phase : e.key.phase.val = 0)
    (before : xs.length ≤ Usize.max)
    (after : (update xs e.key.origin_node header.pause).length ≤ Usize.max) :
    LeanGuard.Days.MechanismEventLog.PfcLog.checkRow
        (controlRow (controlRecord e queue header xs before after) line) = .ok () ∧
    ∃ next wake ready, switchFrame port e header = ok (some
        ({port with pfc := some (.Pfc next)}, wake, ready)) ∧
      LeanGuard.Days.LinkReplay.applyFrame ps q event p line =
        .ok (ps.insert (e.target.val, header.priority.val)
          ⟨names (selected next.paused_by_controller header.priority hi),
           if wake then [] else held.parked⟩) := by
  refine ⟨(control_trace_iff e queue header xs before after line).mpr ⟨hi, phase, sorted⟩, ?_⟩
  rw [switch_frame_refines port e header s picked, dite_eq_left hi]
  dsimp only
  refine ⟨_, _, _, rfl, ?_⟩
  rw [apply_frame_refines ps q event p line e header same xs sorted held found controllers]
  simp only [selected_after, ite_true, slotBefore, LeanGuard.Shared.require, legal]
  rfl

end QueuePfcProof
