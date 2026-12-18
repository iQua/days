import Proof.Wakeup.Guard

namespace WakeupProof

open Aeneas Aeneas.Std Result RustWakeup RustWakeup.image RustWakeup.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.eligible LeanGuard.Days.LinkReplay.priority
  LeanGuard.Days.LinkReplay.isControl from LeanGuard.Days.LinkReplay

def packetName : PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .DcqcnCnp _ => "dcqcn_cnp"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"

theorem classify (flow : FlowDescriptor) (k : PacketKind) (p : Packet) (f : RunFlow)
    (named : p.kind = packetName k) (primary : f.priority = flow.priority.val)
    (feedback : f.feedback = flow.feedback_priority.val) :
    flow.packet_priority k = ok (View.priority flow k) ∧
      (View.priority flow k).val = LeanGuard.Days.LinkReplay.priority p f := by
  unfold LeanGuard.Days.LinkReplay.priority LeanGuard.Days.LinkReplay.isControl
  rw [named, primary, feedback]
  cases k <;> exact ⟨rfl, rfl⟩

theorem paused (c : HostPfcState) (i : Usize) (xs : List U64)
    (found : c.paused_by_controller.val[i.val]? = some xs) :
    c.is_paused i = ok (!xs.isEmpty) := by
  simp [HostPfcState.is_paused, Aeneas.Std.Array.index_usize, found,
    RustWakeup.alloc.collections.btree.set.BTreeSet.is_empty]

variable (s : TransitionState) (n : NodeDescriptor) (c : HostPfcState)
    (net : Network) (packets : Packets) (ps : Pauses)

/-- Only lookup results, names, class fields and the observed controller sets
    are aligned. Position hop counts and other packet fields are irrelevant. -/
def aligned (id : U64) (pos : Position) : Prop :=
  ∃ x flow p f xs,
    View.packet s id = some x ∧
    s.image.flows.val.find? (fun z => decide (z.id = x.descriptor.flow)) = some flow ∧
    lookup packets pos.1 "waiting packet" = .ok p ∧ lookup net.flows p.flow "flow" = .ok f ∧
    p.kind = packetName x.descriptor.kind ∧ f.priority = flow.priority.val ∧
    f.feedback = flow.feedback_priority.val ∧
    c.paused_by_controller.val[(View.priority flow x.descriptor.kind).val]? = some xs ∧
    xs.isEmpty = (ps.getD (n.id.val, (View.priority flow x.descriptor.kind).val) {}).controllers.isEmpty

theorem single (id : U64) (pos : Position) (same : aligned s n c net packets ps id pos) :
    ∃ b x flow i j, View.packet s id = some x ∧
      s.image.flows.val.find? (fun z => decide (z.id = x.descriptor.flow)) = some flow ∧
      flow.packet_priority x.descriptor.kind = ok i ∧ i.val = (j : Usize).val ∧
      c.is_paused j = ok (!b) ∧ View.test s c id = ok (.Ok b) ∧
      LeanGuard.Days.LinkReplay.eligible net packets ps n.id.val pos = .ok b := by
  obtain ⟨x, flow, p, f, xs, resident, mapped, found, resolved, named, primary, feedback,
    held, state⟩ := same
  obtain ⟨actual, ref⟩ := classify flow x.descriptor.kind p f named primary feedback
  let i := View.priority flow x.descriptor.kind
  let j := UScalar.cast .Usize i
  have eq : j.val = i.val := by unfold j; scalar_tac
  have held' : c.paused_by_controller.val[j.val]? = some xs := by rw [eq]; exact held
  refine ⟨xs.isEmpty, x, flow, i, j, resident, mapped, actual, eq.symm, paused c j xs held', ?_, ?_⟩
  · simp only [View.test, resident, mapped, held]
  · simp only [LeanGuard.Days.LinkReplay.eligible, found, Bind.bind, Except.bind, resolved, ← ref,
      ← state]
    rfl

theorem scan_agrees (i : Nat) (xs : List U64) (ys : List Position)
    (same : List.Forall₂ (aligned s n c net packets ps) xs ys)
    (fits : i + xs.length ≤ 2 ^ UScalarTy.Usize.numBits) :
    ∃ slot, View.scan (View.test s c) i xs = ok (.Ok slot) ∧
      ys.anyM (LeanGuard.Days.LinkReplay.eligible net packets ps n.id.val) = .ok slot.isSome := by
  induction same generalizing i with
  | nil => exact ⟨none, rfl, rfl⟩
  | @cons x y xs ys rel _ ih =>
    obtain ⟨b, _, _, _, _, _, _, _, _, _, left, right⟩ :=
      single s n c net packets ps x y rel
    simp only [List.length_cons] at fits
    rw [View.scan, left, List.anyM_cons, right]
    simp only [bind_ok]
    cases b
    · exact ih (i + 1) (by omega)
    · have lt : i < 2 ^ UScalarTy.Usize.numBits := by omega
      exact ⟨some (Usize.ofNatCore i lt), by rw [dite_eq_left lt], rfl⟩

theorem pfc_replay (q : Queue) (h : HostState) (i : Usize)
    (slot : s.local_state_slot n = ok (.Ok i))
    (present : (View.hosts s.hosts)[i.val]? = some h)
    (pfc : h.pfc = some c) (nocredit : c.credit = none)
    (fits : h.queue.length ≤ 2 ^ UScalarTy.Usize.numBits)
    (same : List.Forall₂ (aligned s n c net packets ps) h.queue q.waiting)
    (sync : h.tx_ready_pending = q.ready) :
    ∃ due, q.waiting.anyM (LeanGuard.Days.LinkReplay.eligible net packets ps n.id.val) = .ok due ∧
      s.host_pfc_claim_ready n = ok (.Ok (due && !q.ready), replace s i (claimed h due)) ∧
      (claimed h due).tx_ready_pending = (q.ready || (due && !q.ready)) := by
  obtain ⟨choice, first, replay⟩ :=
    scan_agrees s n c net packets ps 0 h.queue q.waiting same (by simpa using fits)
  obtain ⟨back, read, put⟩ := borrow s n i h slot present
  have select := selector_host s n i h slot present
  simp only [View.first, pfc, nocredit, first] at select
  refine ⟨choice.isSome, replay, ?_, ?_⟩
  · rw [guard_exact s n h back choice read select, put, sync]
  · simp only [claimed, sync]
    cases q.ready <;> simp

/-- Inline host count/timestamp check at LinkReplay.lean:436–446. The times
    belong to the filtered TxReady children. The service completion branch
    has no injections, so the initial wake bit is false. -/
def checkTimes (q : Queue) (due tcpAck : Bool) (now : Nat) (times : List Nat) : Bool :=
  let idle := q.busy.isNone && !q.ready
  let wake := if idle then due else false
  let probe := q.pfc && idle && !q.waiting.isEmpty && tcpAck && !times.isEmpty
  times.length == (if wake || probe then 1 else 0) && times.all (· == now)

theorem completion_accepts (q : Queue) (due tcpAck : Bool) (now : Nat)
    (free : q.busy = none) :
    checkTimes q due tcpAck now (if due && !q.ready then [now] else []) = true := by
  cases pending : q.ready <;> cases due <;> simp [checkTimes, free, pending]

theorem completion_iff (q : Queue) (due : Bool) (now : Nat) (times : List Nat)
    (free : q.busy = none) :
    checkTimes q due false now times = true ↔
      times = (if due && !q.ready then [now] else []) := by
  cases times with
  | nil => cases pending : q.ready <;> cases due <;> simp [checkTimes, free, pending]
  | cons x xs => cases xs <;> cases pending : q.ready <;> cases due <;> simp [checkTimes, free, pending]

end WakeupProof
