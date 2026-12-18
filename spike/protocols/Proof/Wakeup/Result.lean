import Proof.Wakeup.Emit

namespace WakeupProof

open Aeneas Aeneas.Std Result RustWakeup RustWakeup.image RustWakeup.scalar
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.eligible from LeanGuard.Days.LinkReplay

/-- Read back a write at a valid slot. -/
theorem stored (s : TransitionState) (i : Usize) (h h' : HostState)
    (present : (View.hosts s.hosts)[i.val]? = some h) :
    (View.hosts (replace s i h').hosts)[i.val]? = some h' := by
  cases store : s.hosts with
  | Empty => simp [store, View.hosts] at present
  | Local x =>
    have inside := List.getElem?_eq_some_iff.mp present
    simp [store, View.hosts] at inside
    have zero : i.val = 0 := by omega
    simp [replace, store, zero, View.hosts]
  | Table t =>
    rw [store] at present
    change t.states.slice.val[i.val]? = some h at present
    have inside := List.getElem?_eq_some_iff.mp present
    simp [replace, View.hosts, store, Slice.set, Slice.setAtNat]
    simp only [alloc.vec.Vec.val, Slice.from_val]
    exact List.getElem?_set_self inside.choose

/-- The conditional call in scalar.rs:2957–2969. The state at this point is
    supplied by the caller after recording the departure and finishing service. -/
def emitClaim (s : TransitionState) (n : NodeDescriptor) (parent : event.Event)
    (before : Children) (pending : Bool) : Result (Outcome Unit × TransitionState × Children) :=
  if pending then s.emit_from_host n parent (proposal n parent parent.payload) before
  else ok (.Ok (), s, before)

/-- Host PFC completion, with explicit composition of the two generated
    functions. The intervening code may change unrelated fields. The replay
    queue and Rust host are taken after service has been cleared. -/
theorem completion_replay (s : TransitionState) (n : NodeDescriptor) (h : HostState) (i : Usize)
    (c : HostPfcState) (net : Network) (packets : Packets) (ps : Pauses)
    (q : Queue) (parent : event.Event) (before : Children)
    (slot : s.local_state_slot n = ok (.Ok i))
    (present : (View.hosts s.hosts)[i.val]? = some h)
    (pfc : h.pfc = some c) (nocredit : c.credit = none)
    (fits : h.queue.length ≤ 2 ^ UScalarTy.Usize.numBits)
    (same : List.Forall₂ (aligned s n c net packets ps) h.queue q.waiting)
    (sync : h.tx_ready_pending = q.ready) (free : q.busy = none)
    (phase : parent.key.phase.val < 2) (capacity : before.val.length < Usize.max)
    (cursor : h.next_origin_seq.val < U64.max) :
    ∃ due, q.waiting.anyM (LeanGuard.Days.LinkReplay.eligible net packets ps n.id.val) = .ok due ∧
      let fire := due && !q.ready
      let state := replace s i (claimed h due)
      s.host_pfc_claim_ready n = ok (.Ok fire, state) ∧
      (claimed h due).tx_ready_pending = (q.ready || fire) ∧
      ∀ after : TransitionState, after.hosts = state.hosts → after.local_node = state.local_node →
      ∃ final out fresh, emitClaim after n parent before fire = ok (.Ok (), final, out) ∧
        out.val = before.val ++ fresh ∧
        fresh = (if fire then [readyChild n parent parent.payload h.next_origin_seq] else []) ∧
        ∀ tcpAck, checkTimes q due tcpAck parent.key.time_ns.val
          (fresh.map (fun e => e.key.time_ns.val)) = true := by
  obtain ⟨due, replay, ran, ready⟩ :=
    pfc_replay s n c net packets ps q h i slot present pfc nocredit fits same sync
  refine ⟨due, replay, ran, ready, ?_⟩
  intro after hosts localNode
  have read := stored s i h (claimed h due) present
  rw [← hosts] at read
  have idx : after.local_state_slot n = ok (.Ok i) := by
    rw [TransitionState.local_state_slot, localNode]
    exact slot
  have accept := completion_accepts q due
  cases fire : due && !q.ready with
  | false =>
    refine ⟨after, before, [], rfl, by simp, rfl, ?_⟩
    intro ack
    simpa only [fire, Bool.false_eq_true, ite_false, List.map_nil] using accept ack parent.key.time_ns.val free
  | true =>
    obtain ⟨next, out, _, emit, val⟩ :=
      emit_ready after n parent before parent.payload (claimed h due) i idx read phase capacity cursor
    refine ⟨_, out, [_], emit, val, rfl, ?_⟩
    intro ack
    simpa only [fire, ite_true, List.map_cons, List.map_nil, readyChild] using accept ack parent.key.time_ns.val free

end WakeupProof
