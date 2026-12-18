import Proof.TcpTimer.Child
import Proof.TcpTimer.Insert
import Proof.TcpTimer.Handoff
import Proof.TcpTimer.Batch

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar RustTcpTimer.image RustTcpTimer.fel
open LeanGuard.Days.Transport
open private Timer Timer.mk Timer.attempt Timer.deadline State State.last State.ack
  State.generation State.rto matchesTimer from LeanGuard.Days.TcpWitness

/-- The child presented to the queue after local timeout emission. -/
def timeout (node : NodeId) (a : TcpTimerState) (seq : U64) : Event :=
  ⟨⟨a.deadline_ns, 1#u16, node, seq⟩, node, .RetransmissionTimeout, a.attempt⟩

/-- The installation expression in TcpWitness.check. The construction of
    a TcpTimerState by prepare_tcp_attempts is outside this extraction. -/
def arm (s : State) (parent : Event) : Timer :=
  Timer.mk (State.last s) (State.ack s) (parent.key.time_ns.val + State.rto s)
    (State.generation s + 1) (State.rto s)

theorem timeout_match (node : NodeId) (a : TcpTimerState) (seq : U64)
    (src : Source) (locality : node.val = src.node) :
    let e := timeout node a seq
    eligible (token node a) (e.key, e) = true ∧
    event_phase e.kind = ok e.key.phase ∧
    matchesTimer src (timerView a) (view e) = true := by
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · simp [eligible, token, timeout, window, candidate, label, show (1#u16).val = 1 from rfl]
  · simp [matchesTimer, view, timeout, witnessKey, label, timerView, locality]

/-- Positive delay and matching attempt and deadline suffice for the
    exact installation test. No assumption on the origin sequence. -/
theorem child_install (parent : Event) (children : Children) (s : State)
    (node : NodeId) (a : TcpTimerState) (seq : U64) (src : Source)
    (locality : node.val = src.node) (attempt : a.attempt.val = State.last s)
    (deadline : a.deadline_ns.val = parent.key.time_ns.val + State.rto s)
    (positive : 0 < State.rto s) (room : children.val.length < Usize.max) :
    let e := timeout node a seq
    ∃ out, TransitionState.insert_child parent e children = ok (.Ok (), out) ∧
      out.val = children.val ++ [e] ∧
      (out.val.reverse.map view).any (matchesTimer src (arm s parent)) = true := by
  let e := timeout node a seq
  have later : key parent.key < key e.key := by
    change DaysExecutor.EventKey.lexLT (key parent.key) (key e.key)
    exact .inl (show parent.key.time_ns.val < a.deadline_ns.val by omega)
  obtain ⟨out, inserted, val⟩ := child_added parent e children later room
  refine ⟨out, inserted, val, List.any_eq_true.mpr ⟨view e, ?_, ?_⟩⟩
  · exact List.mem_map_of_mem (List.mem_reverse.mpr (by simp [val]))
  · simp [matchesTimer, view, e, timeout, witnessKey, label, arm, locality, attempt, deadline]

/-- Both concrete queue implementations establish the premises for the
    next cancellation, including the indexed key and canonical phase. -/
theorem queue_install (small : FutureEvents) (radix : RadixFutureEvents)
    (node : NodeId) (a : TcpTimerState) (seq : U64)
    (same : radix.timers = small.timers) (floor : radix.last_time_ns.val ≤ a.deadline_ns.val)
    (hs : Ordered small.timers) (ix : Indexed small.timers) (ph : Phased small.timers) :
    let e := timeout node a seq
    let ys := store e small.timers
    FutureEvents.insert small e = ok (status e small.timers, {small with timers := ys}) ∧
    RadixFutureEvents.insert radix e = ok (status e small.timers, {radix with timers := ys}) ∧
    Ordered ys ∧ Indexed ys ∧ Phased ys ∧
    ∃ removed after, remove_superseded_timer ys (token node a) = ok (.Ok removed, after) := by
  let e := timeout node a seq
  let ys := store e small.timers
  have sorted := store_ordered e _ hs
  refine ⟨small_insert small e rfl hs, ?_, sorted, store_indexed e _ ix,
    store_phased e _ ph rfl, ?_⟩
  · have hr := radix_insert radix e rfl (same.symm ▸ hs) floor
    rw [same] at hr
    exact hr
  · have hit : eligible (token node a) (e.key, e) = true := by
      simp [eligible, token, e, timeout, window, candidate, label, show (1#u16).val = 1 from rfl]
    have mem : (e.key, e) ∈ ys := by simp [ys, store]
    have present : (ys.find? (eligible (token node a))).isSome = true :=
      List.find?_isSome.mpr ⟨_, mem, hit⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
    exact ⟨x.2, ys.eraseP (eligible (token node a)), by
      rw [remove_refines _ _ sorted, hx]; rfl⟩

end TcpTimerProof
