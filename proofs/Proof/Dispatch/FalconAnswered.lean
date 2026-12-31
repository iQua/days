import Proof.Dispatch.FalconAckEffect
import Proof.Dispatch.FalconLanded

/-! # A host answer with its optional timer, before the releases of stages -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {S : Bool} {x u w z y : Rust} {n : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor}
  {slot : Nat} {h s t : image.HostState} {i : stage_index.HostStageSlot}
  {ack : Option Ack} {ends last : Option image.SwiftHostReceivers} {blank mid out : Children}
  {token : event.PayloadId} {due : Option U64} {cursor : U64}

theorem ack_packets (o : Option Ack) : (ackWake o).map (·.1) = ackPacket o := by
  cases o <;> rfl

theorem ack_rows (own : n.id = a.target)
    (post : Posted S x u w z n a s t blank mid ends ack)
    (pulse : Pulse n.id a token mid out t.next_origin_seq cursor due) :
    ∃ rows, Batch a s.next_origin_seq blank rows cursor out ∧
      rows.map Recorded.wire = emits a s.next_origin_seq.val (ackOps a ack token due) ∧
      cursor.val = s.next_origin_seq.val + (ackOps a ack token due).length ∧
      ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
        (row.event.kind = .TxReady ∨ row.event.kind = .PacingTimer ∧ row.event.payload = token) := by
  obtain ⟨rows, batch, wires, wakes'⟩ := rows_of post.cursor post.sends
  obtain ⟨extra, more, wire, end', _, timers⟩ := pulse.batch own
  refine ⟨_, batch_append batch more, ?_, ?_, ?_⟩
  · rw [List.map_append, wires, wire, ackOps, emits_append, post.cursor]
  · rw [end', post.cursor, ackOps, List.length_append, Nat.add_assoc]
  · intro row mem
    rcases List.mem_append.mp mem with yes | yes
    · obtain ⟨l, r, k⟩ := wakes' row yes
      exact ⟨l, r, .inl k⟩
    · obtain ⟨l, r, k⟩ := timers row yes
      exact ⟨l, r, .inr k⟩

theorem Taken.bits (T : Taken x u slot p h s (some i)) (write : Rehomed u w slot { s with swift_receivers := ends }) :
    Taken x w slot p h { s with swift_receivers := ends } (some i) := by
  obtain ⟨hs, rfl, layout, stored⟩ := write
  exact ⟨T.host, by change states hs = _; rw [stored, T.hosts, List.set_set], layout.trans T.indices,
    T.switches, T.whole, T.net, T.ledger, T.flag, T.timers, T.store, T.ends,
    T.paths.around rfl rfl rfl rfl rfl, T.lengths⟩

theorem Posted.answered (post : Posted S x u w z n a s t blank mid ends ack)
    (whole : x.local_node = none) (named : p.id = a.payload)
    (T : Taken x u n.state_slot.val p h s (some i))
    (port : s.queue = h.queue ∧ s.in_service = h.in_service ∧ s.departed_packets = h.departed_packets ∧
      s.next_origin_seq = h.next_origin_seq)
    (grows : h.next_payload_seq.val ≤ s.next_payload_seq.val)
    (fresh : ∀ q ∈ ack, q.packet.id.val ≠ p.id.val) :
    Answering x z n.state_slot.val a h t ((ackWake ack).map (·.1)) (wakes a (ackWake ack)) (some i) ∧
    z.superseded_timers = x.superseded_timers := by
  have taken := T.bits post.added
  have queued := post.queued
  cases ack with
  | none =>
    obtain ⟨rfl, rfl⟩ := queued
    exact ⟨taken.silent whole named grows port, taken.timers⟩
  | some q =>
    obtain ⟨chosen, R, back⟩ := queued
    exact ⟨(taken.answers (ready := q.ready) R back whole named (fresh q rfl) grows port post.cursor).2,
      R.aside.2.2.2.2.2.2.1.trans taken.timers⟩

theorem Answering.rearmed
    (F : Answering x z slot a h t ((ackWake ack).map (·.1)) (wakes a (ackWake ack)) (some i))
    (finish : Rehomed z y slot { t with swift_receivers := last, next_origin_seq := cursor })
    (number : cursor.val = h.next_origin_seq.val + (ackOps a ack token due).length) :
    Answering x y slot a h { t with swift_receivers := last, next_origin_seq := cursor }
      ((ackWake ack).map (·.1)) (ackOps a ack token due) (some i) := by
  obtain ⟨hs, rfl, layout, stored⟩ := finish
  exact ⟨F.host, by change states hs = _; rw [stored, F.hosts, List.set_set], layout.trans F.slots,
    F.switches, F.whole, F.net, F.ledger, F.flag, F.store, F.stock, F.lengths, F.queue,
    F.paths.around rfl rfl rfl rfl rfl, F.grows, F.busy, F.departed, number⟩

theorem Posted.follows (post : Posted S x u w z n a s t blank mid ends ack)
    (finish : Rehomed z y n.state_slot.val { t with swift_receivers := last, next_origin_seq := cursor })
    (logged : Logged x u a (some .Delivered) []) :
    (∀ q ∈ (ackWake ack).map (·.1), HasPath S x y q) ∧
      Logged x y a (some .Delivered) ((ackWake ack).map (·.1)).toList ∧ y.superseded_timers = z.superseded_timers := by
  obtain ⟨hs, rfl, _, _⟩ := finish
  rw [ack_packets]
  exact ⟨post.path, logged.then (qs := (ackPacket ack).toList) (post.books.frame rfl rfl), rfl⟩

end DispatchProof.HostArm
