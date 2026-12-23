import Proof.Local.HostQueue
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.TcpMade
import Proof.Dispatch.Route

/-! # The ledger of sent TCP segments

The serial engine keeps the segments of all flows, and a worker those of the flows that start at its
host. A host reads and changes the segments of its own flows, and the answers are the same. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)
open TcpLedger (Ordered Aside)

local notation "ledger" => alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal
local notation "part" => TcpLedger.slice

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} {flow : event.FlowId}

/-- Packets of one flow. -/
def Flowed (flow : event.FlowId) (ps : List Packet) : Prop := ∀ p ∈ ps, p.flow = flow

/-- Two ledgers `a` and `b` after the same change of a flow of `n`. -/
structure Logged (net : image.SimulationImage) (n : Node) (old a b : TcpLedger.Table) : Prop where
  cut : b = part (owns net n) a
  sorted : Ordered a.entries
  other : ∀ keep : event.FlowId → Bool, (∀ f, owns net n f = true → keep f = false) → part keep a = part keep old

theorem Logged.of {net old a b} (own : owns net n flow = true) (cut : b = part (owns net n) a) (change : Aside flow old.entries a.entries ∧ Ordered a.entries) :
    Logged net n old a b :=
  ⟨cut, change.2, fun keep off => congrArg alloc.collections.btree.map.BTreeMap.mk (change.1 keep (off flow own))⟩

/-- **Both engines log the same change.** -/
@[write] theorem Twin.log {a b} (T : Twin n A o g l) (L : Logged o.1.image n g.tcp_sent_segments a b) :
    Twin n A o { g with tcp_sent_segments := a } { l with tcp_sent_segments := b } :=
  have L := T.still.1.symm ▸ L
  { T with segments := L.cut, sorted := L.sorted, aside := fun keep off => (L.other keep off).trans (T.aside keep off) }

/-- **Both engines commit the same acknowledgment.** -/
@[write] theorem Twin.commit {a b t t' r r'} (T : Twin n A o g l) (L : Logged o.1.image n g.tcp_sent_segments a b)
    (S : Grew g.superseded_timers.val l.superseded_timers.val t.val t'.val) :
    Twin n A o { g with tcp_sent_segments := a, superseded_timers := t, tcp_transitions := r } { l with tcp_sent_segments := b, superseded_timers := t', tcp_transitions := r' } :=
  { T.log L with
    timers := by
      obtain ⟨xs, e, e'⟩ := T.timers
      obtain ⟨ys, f, f'⟩ := S
      exact ⟨xs ++ ys, by rw [f, e, List.append_assoc], by rw [f', e', List.append_assoc]⟩ }

/-- The commit follows a write of the host. -/
@[write] theorem Twin.give_commit {a b t t' u u' R q like queue} {h h' : R → scalar.HostStore} {r r'} (T : Twin n A o g l) (B : Borrow n g.hosts l.hosts q like queue h h')
    (alike : like r r') (kept : queue r = q) (L : Logged o.1.image n g.tcp_sent_segments a b) (S : Grew g.superseded_timers.val l.superseded_timers.val t.val t'.val) :
    Twin n A o { g with hosts := h r, tcp_sent_segments := a, superseded_timers := t, tcp_transitions := u }
      { l with hosts := h' r', tcp_sent_segments := b, superseded_timers := t', tcp_transitions := u' } :=
  (T.give B alike kept).commit L S

theorem select_retry_agree {retry} (T : Twin n A o g l) (own : owns o.1.image n flow = true ∨ retry = none) :
    scalar.tcp.select ledger l.tcp_sent_segments flow retry = scalar.tcp.select ledger g.tcp_sent_segments flow retry := by
  obtain own | rfl := own
  · rw [T.segments, T.still.1]; exact TcpLedger.select_slice own _ _
  · rfl

@[agree] theorem record_attempts_agree {ps : Slice Packet} (T : Twin n A o g l) (own : owns o.1.image n flow = true) (all : Flowed flow ps.val) :
    Agree (Step fun _ _ a b => Logged o.1.image n g.tcp_sent_segments a b)
      (scalar.tcp.record_attempts ledger g.tcp_sent_segments ps) (scalar.tcp.record_attempts ledger l.tcp_sent_segments ps) := by
  rintro ⟨_, a⟩ ⟨_, b⟩ x y _ _ rfl rfl
  rw [T.segments, T.still.1, TcpLedger.recorded_slice T.sorted all own x] at y
  cases same y
  exact .of own rfl (TcpLedger.recorded_attempts T.sorted all x)

@[agree] theorem acknowledge_agree {ack} (T : Twin n A o g l) (own : owns o.1.image n flow = true) :
    Agree (Step fun _ _ a b => Logged o.1.image n g.tcp_sent_segments a b)
      (tcp_ledger.acknowledge_segments ledger g.tcp_sent_segments flow ack) (tcp_ledger.acknowledge_segments ledger l.tcp_sent_segments flow ack) := by
  rintro ⟨_, a⟩ ⟨_, b⟩ x y _ _ rfl rfl
  rw [T.segments, T.still.1, TcpLedger.acknowledged_slice own T.sorted x] at y
  cases same y
  exact .of own rfl (TcpLedger.acknowledged T.sorted x)

theorem Logged.refl (T : Twin n A o g l) : Logged o.1.image n g.tcp_sent_segments g.tcp_sent_segments l.tcp_sent_segments :=
  ⟨T.still.1 ▸ T.segments, T.sorted, fun _ _ => rfl⟩

theorem grew {α : Type} {g l : alloc.vec.Vec α} {x : α} : Agree (fun v w => Grew g.val l.val v.val w.val) (alloc.vec.Vec.push g x) (alloc.vec.Vec.push l x) :=
  fun _ _ v w => ⟨[x], Route.pushed v, Route.pushed w⟩

@[agree] theorem commit_agree {node full back} (T : Twin n A o g l) (own : owns o.1.image n flow = true) :
    Agree (Step fun _ _ x y => Logged o.1.image n g.tcp_sent_segments x.1 y.1 ∧ Grew g.superseded_timers.val l.superseded_timers.val x.2.1.val y.2.1.val)
      (scalar.tcp.commit ledger g.tcp_sent_segments g.superseded_timers g.tcp_transitions node flow full back)
      (scalar.tcp.commit ledger l.tcp_sent_segments l.superseded_timers l.tcp_transitions node flow full back) := by
  unfold scalar.tcp.commit
  have := @grew scalar.SupersededTimer
  have cut := (Logged.refl T).cut
  walk <;> exact Grew.refl

end LocalProof
