import Proof.Dispatch.OnSpec.Through
import Proof.Dispatch.Passage

/-! # Time at a cut of the run

The time in a sender history can be ahead of the next event. In that case the
card still has a pending completion. A timeout or a reply can move this time
forward, but a new frame can start only when the previous one has left. -/

namespace DispatchProof.OnSpec

open DaysExecutor DispatchSpec FelProof FelProof.Live Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {f : Frame Rows}

/-- The part of an actual call used to carry a history between cuts. -/
structure Crossing (r : Setting H M A Y) (s : MachineState Rows) (f : Frame Rows) (t : MachineState Rows) : Prop where
  member : f.node ∈ r.image.nodes
  owner : f.parent.target = f.node.id
  live : f.parent ∈ s.pending
  early : f.parent.key.timeNs ≤ r.net.stop_time_ns.val
  input : f.input = s.localState f.node
  here : t.localState f.node = f.result.nextState
  away : ∀ n, n ≠ f.node → t.localState n = s.localState n
  source : ∃ x, Synced r.image r.shape x s
  result : ∃ y, Synced r.image r.shape y t
  canonical : CanonicalPending s.pending
  later : ∀ b ∈ t.pending, f.parent.key.timeNs ≤ b.key.timeNs
  /-- An event for another node has a packet that goes over links. -/
  links : ∀ c ∈ f.result.children, c.target ≠ f.node.id → (r.image.packetIdentity c.payload).kind.deliveryLane ≠ none
  pending : t.pending = (materializeScalarResult r.image f.node f.parent f.result s).pending

theorem crossing {body : Body Rows} {cut : Option Nat} (stop : r.image.stopTimeNs = r.net.stop_time_ns.val)
    (a : Across r.image body r.shape cut s f t) : Crossing r s f t := by
  obtain ⟨step, valid, source, result, here, away⟩ := a
  obtain ⟨⟨least, _⟩, _, frame, input, _, _, rest, _⟩ := step
  have same : t.pending = (materializeScalarResult r.image f.node f.parent f.result s).pending := rest
  refine ⟨frame.1, frame.2.1, least.1, least.2.1.1.trans_eq stop, input, here, away, source, result, valid.1, ?_, fun c child off none' => ?_, same⟩
  swap
  · obtain ⟨_, _, carries, _⟩ := (frame.2.2.2.2 c child).2.2.2 off
    have lane := carries.2.2.2
    rw [none'] at lane
    cases lane
  rw [same]
  exact fun b mem => time_le (EventKey.lt_implies_le (strictly_later_pending valid.1 least
    (fun c child => (frame.2.2.2.2 c child).1) b mem))

theorem Crossing.child (step : Crossing r s f t) {b : Event} (mem : b ∈ f.result.children) : b ∈ t.pending := by
  rw [step.pending]
  exact (mem_insertEvents_iff ..).mpr (.inl mem)

theorem Crossing.sent (step : Crossing r s f t) {b : Event} (mem : b ∈ t.pending) :
    b ∈ f.result.children ∨ b ∈ s.pending := by
  rw [step.pending] at mem
  exact (pending_after step.canonical b mem).imp_right And.left

/-- All future events are at or after this time. -/
def Since (s : MachineState Rows) (time : Nat) : Prop := ∀ b ∈ s.pending, time ≤ b.key.timeNs

/-- A sender remembers the later of its last step and the end of its
    last service. While the latter is in the future, its card is busy. -/
def Occupied (s : MachineState Rows) (node time : Nat) : Prop :=
  Since s time ∨ ∃ e ∈ s.pending, e.kind = .txComplete ∧ e.target = node ∧ e.key.timeNs = time

variable {time node : Nat}

theorem Since.moves (past : Since s time) (step : Crossing r s f t) : Since t time :=
  fun b mem => (past _ step.live).trans (step.later b mem)

theorem Occupied.moves (h : Occupied s node time) (step : Crossing r s f t) : Occupied t node time := by
  rcases h with old | ⟨e, mem, kind, home, rfl⟩
  · exact .inl (old.moves step)
  by_cases done : e = f.parent
  · subst e; exact .inl step.later
  · refine .inr ⟨e, ?_, kind, home, rfl⟩
    rw [step.pending]
    exact non_timer_stays mem done (by rw [kind]; decide)

theorem Occupied.now (h : Occupied s node time) (step : Crossing r s f t) :
    Occupied t node (max time f.parent.key.timeNs) := by
  rcases Nat.le_total time f.parent.key.timeNs with le | le
  · rw [max_eq_right le]; exact .inl step.later
  · rw [max_eq_left le]; exact h.moves step

theorem Occupied.free (h : Occupied s f.node.id time) (step : Crossing r s f t)
    (idle : f.input.committedService = []) : time ≤ f.parent.key.timeNs := by
  rcases h with old | ⟨e, mem, kind, home, _⟩
  · exact old _ step.live
  obtain ⟨_, _, _, _, _, inv⟩ := step.source
  have busy := (inv.2.2.1.serving e mem kind f.node step.member home.symm).1
  rw [← step.input, idle] at busy
  contradiction

theorem Occupied.service (step : Crossing r s f t) {e : Event} (child : e ∈ f.result.children)
    (kind : e.kind = .txComplete) (home : e.target = node) (ends : e.key.timeNs = time) :
    Occupied t node time :=
  .inr ⟨e, step.child child, kind, home, ends⟩

end DispatchProof.OnSpec
