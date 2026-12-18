import Proof.Event.Funs
import DaysExecutor.Event
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace EventProof

open Aeneas Aeneas.Std Result RustEvent.event

def kind : EventKind → DaysExecutor.EventKind
  | .PacketArrival => .packetArrival
  | .TxReady => .txReady
  | .TxComplete => .txComplete
  | .RemoteArrival => .remoteArrival
  | .RetransmissionTimeout => .retransmissionTimeout
  | .PacingTimer => .pacingTimer

def fel : EventFelClass → DaysExecutor.EventFelClass
  | .Channel => .channel
  | .Service => .service
  | .Generator => .generator
  | .FallbackHeap => .fallbackHeap

def key (k : EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

theorem event_phase_refines (k : EventKind) :
    ∃ p, event_phase k = ok p ∧ p.val = DaysExecutor.eventPhase (kind k) := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem event_fel_class_refines (k : EventKind) :
    ∃ c, event_fel_class k = ok c ∧ fel c = DaysExecutor.eventFelClass (kind k) := by
  cases k <;> exact ⟨_, rfl, rfl⟩

/-- Exact checked arithmetic for the payload cursor equation used in LinkReplay. -/
theorem from_node_sequence_refines (node count seq : U64) :
    let id := node.val + count.val * seq.val
    if seq.val < U64.max ∧ id ≤ U64.max then
      ∃ p, PayloadId.from_node_sequence node count seq = ok (some p) ∧ p.val = id
    else PayloadId.from_node_sequence node count seq = ok none := by
  dsimp only
  have hs := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at hs
  simp only [PayloadId.from_node_sequence, lift, bind_ok]
  cases h : U64.checked_add seq 1#u64 with
  | none =>
    rw [h] at hs
    rw [ite_eq_right (by omega)]
    simp only [RustEvent.core.option.Option.and_then, bind_ok, core.option.Option.map]
  | some s =>
    rw [h] at hs
    have hm := U64.checked_mul_bv_spec seq count
    rw [Nat.mul_comm seq.val] at hm
    simp only [RustEvent.core.option.Option.and_then,
      show PayloadId.from_node_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
        (seq, count) s = ok (U64.checked_mul seq count) from rfl,
      bind_ok]
    cases h' : U64.checked_mul seq count with
    | none =>
      rw [h'] at hm
      rw [ite_eq_right (by omega)]
      simp only [bind_ok, core.option.Option.map]
    | some product =>
      rw [h'] at hm
      have ha := U64.checked_add_bv_spec product node
      simp only [
        PayloadId.from_node_sequence.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
        bind_ok]
      cases h'' : U64.checked_add product node with
      | none =>
        rw [h''] at ha
        rw [ite_eq_right (by omega)]
        rfl
      | some id =>
        rw [h''] at ha
        rw [ite_eq_left (by omega)]
        refine ⟨id, ?_, by omega⟩
        simp only [core.option.Option.map, RustEvent.P.Insts.CoreOpsFunctionFnOnceTupleU64PayloadId.call_once,
          PayloadId.constructor, bind_tc_ok]

theorem cmp_refines (a b : EventKey) :
    EventKey.Insts.CoreCmpOrd.cmp a b =
      ok (if key a < key b then .lt else if key a = key b then .eq else .gt) := by
  simp only [EventKey.Insts.CoreCmpOrd.cmp, NodeId.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU16.cmp, Nat.compare_eq_ite_lt a.origin_seq.val]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  repeat' split
  all_goals
    simp only [lt, key, DaysExecutor.EventKey.lexLT, DaysExecutor.EventKey.mk.injEq,
      Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_gt] at *
  all_goals omega

theorem lt_refines (a b : EventKey) :
    core.cmp.PartialOrd.lt.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey a b =
      ok (decide (key a < key b)) := by
  simp only [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default,
    core.cmp.PartialOrd.lt_body, EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp, cmp_refines,
    bind_tc_ok, bind_ok]
  split_ifs <;> simp_all

private theorem kind_eq (a b : EventKind) :
    EventKind.Insts.CoreCmpPartialEqEventKind.eq a b = ok (decide (kind a = kind b)) := by
  cases a <;> cases b <;> rfl

theorem continuation_refines (parent child : Event) (node : NodeId) (next : Option EventKey) :
    is_same_time_tx_ready_continuation parent child node next =
      ok (decide (kind parent.kind = .txComplete ∧ child.target.val = node.val ∧
        kind child.kind = .txReady ∧ (key child.key).timeNs = (key parent.key).timeNs ∧
        (key child.key).phase = DaysExecutor.eventPhase .txReady) &&
        next.all (fun k => decide (key child.key < key k))) := by
  have hnext :
      RustEvent.core.option.Option.is_none_or
        is_same_time_tx_ready_continuation.closure.Insts.CoreOpsFunctionFnOnceTupleEventKeyBool
        next child.key = ok (next.all fun k => decide (key child.key < key k)) := by
    cases next with
    | none => rfl
    | some k => exact lt_refines child.key k
  simp only [is_same_time_tx_ready_continuation, kind_eq, NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    bind_ok, decide_eq_true_eq, UScalar.eq_equiv, event_phase, hnext, key, show kind .TxComplete = .txComplete from rfl,
    show kind .TxReady = .txReady from rfl,
    DaysExecutor.eventPhase, show (2#u16).val = 2 from rfl]
  split_ifs <;> simp_all

theorem key_eq_refines (a b : EventKey) :
    EventKey.Insts.CoreCmpPartialEqEventKey.eq a b = ok (decide (key a = key b)) := by
  simp only [EventKey.Insts.CoreCmpPartialEqEventKey.eq, NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    UScalar.eq_equiv, key, DaysExecutor.EventKey.mk.injEq]
  split_ifs <;> simp_all

theorem ord_refines (a b : EventKey) :
    EventKey.Insts.CoreCmpOrd.cmp a b = ok (compare (key a) (key b)) := by
  simp only [EventKey.Insts.CoreCmpOrd.cmp, NodeId.Insts.CoreCmpOrd.cmp, lift, bind_ok,
    core.cmp.impls.OrdU64.cmp, core.cmp.impls.OrdU16.cmp]
  change _ = ok ((compare a.time_ns.val b.time_ns.val).then
    ((compare a.phase.val b.phase.val).then ((compare a.origin_node.val b.origin_node.val).then
      ((compare a.origin_seq.val b.origin_seq.val).then .eq))))
  cases compare a.time_ns.val b.time_ns.val <;> try rfl
  cases compare a.phase.val b.phase.val <;> try rfl
  cases compare a.origin_node.val b.origin_node.val <;> try rfl
  cases compare a.origin_seq.val b.origin_seq.val <;> rfl

theorem le_refines (a b : EventKey) :
    EventKey.Insts.CoreCmpOrd.cmp a b = ok .gt ↔ ¬ key a ≤ key b := by
  rw [cmp_refines]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  have le (x y : DaysExecutor.EventKey) : x ≤ y ↔ x.lexLE y := Iff.rfl
  split_ifs <;>
    simp [lt, le, key, DaysExecutor.EventKey.lexLT, DaysExecutor.EventKey.lexLE] at * <;> omega

open private LeanGuard.Days.LinkReplay.phase LeanGuard.Days.LinkReplay.earlier
  LeanGuard.Days.LinkReplay.injection LeanGuard.Days.LinkReplay.monitor from LeanGuard.Days.LinkReplay

def witnessKey (k : EventKey) : LeanGuard.Shared.Witness.Key :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

def witnessKind : EventKind → String
  | .PacketArrival => "packet_arrival"
  | .TxReady => "tx_ready"
  | .TxComplete => "tx_complete"
  | .RemoteArrival => "remote_arrival"
  | .RetransmissionTimeout => "timeout"
  | .PacingTimer => "pacing_timer"

theorem witness_kind_refines (k : EventKind) :
    ∃ h, RustEvent.certificate_capture.witnesses.event_kind k = ok (toStr (witnessKind k) h) := by
  cases k <;> exact ⟨by rw [U32.max_eq]; decide +kernel, rfl⟩

theorem replay_phase_refines (k : EventKind) :
    ∃ p, event_phase k = ok p ∧ LeanGuard.Days.LinkReplay.phase (witnessKind k) = .ok p.val := by
  cases k <;> exact ⟨_, rfl, rfl⟩

theorem replay_earlier_refines (a b : EventKey) :
    core.cmp.PartialOrd.lt.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey a b =
      ok (LeanGuard.Days.LinkReplay.earlier (witnessKey a) (witnessKey b)) := by
  exact lt_refines a b

private theorem payload_val {node count seq p : U64}
    (run : PayloadId.from_node_sequence node count seq = ok (some p)) :
    p.val = node.val + count.val * seq.val := by
  have h := from_node_sequence_refines node count seq
  simp only [run] at h
  split at h <;> simp_all

/-- Cursor decoding for a real source index, as required for PFC child identities. -/
theorem cursor_refines (node count seq p : U64)
    (run : PayloadId.from_node_sequence node count seq = ok (some p))
    (source : node.val < count.val) :
    p.val % count.val = node.val ∧ p.val / count.val = seq.val := by
  rw [payload_val run, Nat.mul_comm count.val]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt source]
  · rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt source), Nat.div_eq_of_lt source, Nat.zero_add]

open LeanGuard.Days.LinkReplay

theorem monitor_payload_refines (node count seq id : U64)
    (ms after : Monitors) (cs : Channels) (link prio time line : Nat)
    (p : LeanGuard.Shared.Witness.Packet) (adding : Bool)
    (created : List LeanGuard.Shared.Witness.Packet) (e : LeanGuard.Shared.Witness.Event)
    (run : PayloadId.from_node_sequence node count seq = ok (some id))
    (replay : LeanGuard.Days.LinkReplay.monitor ms cs node.val link prio seq.val count.val time
      line p adding created = .ok (after, some e)) :
    e.payload = id.val := by
  rw [payload_val run]
  simp only [LeanGuard.Days.LinkReplay.monitor, Bind.bind, Except.bind, Pure.pure,
    Except.pure, LeanGuard.Shared.require] at replay
  repeat' first | contradiction | split at replay
  all_goals simp_all
  all_goals rw [← replay.2]

private abbrev Acc := List Nat × _root_.Std.Legacy.Range

private theorem stream_next (i stop : Nat) (hi : i < stop) :
    _root_.Std.Stream.next? [i:stop] = some (i, [i+1:stop]) := by
  simp only [_root_.Std.Stream.next?, hi, ite_true]

private theorem cursor_forIn (source count : Nat)
    (f : LeanGuard.Shared.Witness.Packet → Acc → Except String (ForInStep Acc))
    (xs : List LeanGuard.Shared.Witness.Packet) (acc : List Nat) (out : Acc) (start stop i : Nat)
    (body : ∀ p (ys : List Nat) (s : ForInStep Acc) (j : Nat), j < stop →
      f p (ys, [j:stop]) = .ok s →
      p.payload = source + count * j ∧ ∃ zs, s = .yield (zs, [j+1:stop]))
    (enough : start + xs.length ≤ stop) (within : i < xs.length)
    (success : forIn xs (acc, [start:stop]) f = .ok out) :
    xs[i].payload = source + count * (start + i) := by
  induction xs generalizing acc start i with
  | nil => simp at within
  | cons a xs ih =>
    rw [List.length_cons] at enough
    rw [List.forIn_cons] at success
    cases h : f a (acc, [start:stop]) with
    | error msg =>
      rw [h] at success
      contradiction
    | ok step =>
      obtain ⟨head, ys, rfl⟩ := body a acc step start (by omega) h
      rw [h] at success
      cases i with
      | zero => exact head
      | succ i =>
        simp only [List.getElem_cons_succ,
          show start + i.succ = (start + 1) + i from by omega]
        exact ih ys (start + 1) i (by omega) (by simp at within; exact within) success

theorem injection_payload_refines (node count seq id : U64)
    (line i : Nat) (e : LeanGuard.Shared.Witness.Event) (packet : Option LeanGuard.Shared.Witness.Packet)
    (n : Node) (created : List LeanGuard.Shared.Witness.Packet)
    (children : List LeanGuard.Shared.Witness.Event) (observed result : List Nat)
    (source : e.target = node.val) (cursor : n.payload + i = seq.val)
    (within : i < created.length)
    (run : PayloadId.from_node_sequence node count seq = ok (some id))
    (replay : LeanGuard.Days.LinkReplay.injection line e packet n count.val created children observed =
      .ok result) :
    created[i].payload = id.val := by
  rw [payload_val run, ← source, ← cursor]
  simp only [LeanGuard.Days.LinkReplay.injection, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at replay
  repeat' first | contradiction | split at replay
  all_goals
    rename_i hloop
    refine cursor_forIn e.target count.val _ created _ _ n.payload (n.payload + created.length)
      i ?_ (by omega) within hloop
    intro p ys s j hj step
    simp only [stream_next j _ hj, LeanGuard.Shared.require] at step
    split_ifs at step <;> (
      rename_i check _
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at step
      exact ⟨check.1, _, step.symm⟩)

end EventProof
