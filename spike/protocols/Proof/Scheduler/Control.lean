import Proof.Scheduler.Class

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.image
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.priority LeanGuard.Days.LinkReplay.eligible
  LeanGuard.Days.LinkReplay.isData LeanGuard.Days.LinkReplay.isControl from LeanGuard.Days.LinkReplay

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

theorem packet_name_refines (k : PacketKind) :
    ∃ h, RustScheduler.aqm_trace.packet_kind k = ok (toStr (packetName k) h) := by
  cases k <;> exact ⟨by simp only [packetName, U32.max_eq]; decide +kernel, rfl⟩

/-- Classification of every packet variant, independently of the narrower
    set of names accepted on a replay trace. -/
theorem packet_kind_refines (k : PacketKind) (p : Packet) :
    let witness := {p with kind := packetName k}
    k.is_data = ok (LeanGuard.Days.LinkReplay.isData witness) ∧
    k.is_roce_control = ok (LeanGuard.Days.LinkReplay.isControl witness) ∧
    k.is_control_frame = ok (witness.kind == "pfc" || witness.kind == "credit_return") ∧
    k.is_timer_token = ok (witness.kind == "roce_pacing_timer") := by
  cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem packet_priority_refines (flow : FlowDescriptor) (k : PacketKind) (p : Packet) (f : RunFlow)
    (named : p.kind = packetName k) (priority : f.priority = flow.priority.val)
    (feedback : f.feedback = flow.feedback_priority.val) :
    ∃ i, flow.packet_priority k = ok i ∧ i.val = LeanGuard.Days.LinkReplay.priority p f := by
  simp only [LeanGuard.Days.LinkReplay.priority, LeanGuard.Days.LinkReplay.isControl,
    named, priority, feedback]
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem switch_control_refines (q : SwitchQueueState) :
    match q.pfc with
    | none => q.pfc_state = ok none ∧ q.credit_state = ok none
    | some (.Pfc state) => q.pfc_state = ok (some state) ∧ q.credit_state = ok none
    | some (.Credit state) => q.pfc_state = ok none ∧ q.credit_state = ok (some state) := by
  simp only [SwitchQueueState.pfc_state, SwitchQueueState.credit_state,
    RustScheduler.core.option.Option.as_ref]
  cases q.pfc with
  | none => simp only [bind_ok, and_self]
  | some c => cases c <;> simp only [bind_ok, and_self]

theorem host_control_refines (s : HostPfcState) :
    s.is_pfc = ok s.credit.isNone ∧ s.has_credit = ok s.credit.isSome := by
  exact ⟨rfl, rfl⟩

def paused (controllers : List (List U64)) (i : Nat) : Result Bool :=
  match controllers[i]? with
  | none => fail .arrayOutOfBounds
  | some xs => ok (!xs.isEmpty)

theorem switch_paused_refines (s : PfcQueueState) (i : Usize) :
    s.is_paused i = paused s.paused_by_controller.val i.val := by
  simp only [PfcQueueState.is_paused, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, paused]
  cases s.paused_by_controller.val[i.val]? <;>
    simp [RustScheduler.alloc.collections.btree.set.BTreeSet.is_empty]

theorem host_paused_refines (s : HostPfcState) (i : Usize) :
    s.is_paused i = paused s.paused_by_controller.val i.val := by
  simp only [HostPfcState.is_paused, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, paused]
  cases s.paused_by_controller.val[i.val]? <;>
    simp [RustScheduler.alloc.collections.btree.set.BTreeSet.is_empty]

/-- Controller identity is independent of set iteration order. -/
def SameControllers (controllers : List U64) (ids : List Nat) : Prop :=
  ∀ id, id ∈ ids ↔ id ∈ controllers.map (·.val)

private theorem same_empty {controllers : List U64} {ids : List Nat}
    (h : SameControllers controllers ids) : controllers.isEmpty = ids.isEmpty := by
  cases controllers with
  | nil =>
    cases ids with
    | nil => rfl
    | cons id _ => simpa using h id
  | cons x xs =>
    cases ids with
    | nil => simpa using h x.val
    | cons => rfl

theorem switch_eligible_refines (s : PfcQueueState) (i : Usize) (mask : Semantics.Pfc.PauseMask)
    (controllers : List U64) (valid : s.paused_by_controller.val[i.val]? = some controllers)
    (same : SameControllers controllers (mask.getD i.val [])) :
    s.is_paused i = ok (!Semantics.Pfc.eligible mask i.val) := by
  simp only [switch_paused_refines, paused, valid, Semantics.Pfc.eligible, same_empty same]

theorem host_eligible_refines (s : HostPfcState) (i : Usize) (mask : Semantics.Pfc.PauseMask)
    (controllers : List U64) (valid : s.paused_by_controller.val[i.val]? = some controllers)
    (same : SameControllers controllers (mask.getD i.val [])) :
    s.is_paused i = ok (!Semantics.Pfc.eligible mask i.val) := by
  simp only [host_paused_refines, paused, valid, Semantics.Pfc.eligible, same_empty same]

theorem replay_eligible_refines (s : PfcQueueState) (i : Usize) (net : Network) (packets : Packets)
    (ps : Pauses) (id : Nat) (pos : Position) (p : Packet) (f : RunFlow)
    (found : lookup packets pos.1 "waiting packet" = .ok p)
    (flow : lookup net.flows p.flow "flow" = .ok f)
    (priority : LeanGuard.Days.LinkReplay.priority p f = i.val)
    (controllers : List U64) (valid : s.paused_by_controller.val[i.val]? = some controllers)
    (same : SameControllers controllers (ps.getD (id, i.val) {}).controllers) :
    ∃ b, s.is_paused i = ok b ∧ LeanGuard.Days.LinkReplay.eligible net packets ps id pos = .ok (!b) := by
  refine ⟨!controllers.isEmpty, ?_, ?_⟩
  · simp only [switch_paused_refines, paused, valid]
  · simp only [LeanGuard.Days.LinkReplay.eligible, found, flow, priority, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Bool.not_not, same_empty same]

end SchedulerProof
