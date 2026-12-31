import Proof.Dispatch.FalconAck

/-! # A delayed answer adds at most one packet to the host port -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

structure AckPort (S : Bool) (x y : Rust) (slot : Nat) (a : Raw)
    (h h' : image.HostState) (reply : Option image.PacketDescriptor) : Prop where
  states : states y.hosts = (states x.hosts).set slot h'
  layout : layout y.hosts = layout x.hosts
  aside : Aside x y
  inv : StoreProof.StoreInv StoreProof.payloadOf y.packets
  stock : Entered' (packets x) (packets y) a reply.toList
  queue : Lined y a reply h.queue.contents h'.queue.contents
  lengths : saved y.packets = saved x.packets
  paths : KeepsPaths x y (fun p => ∃ r ∈ reply.toList, p = r.id ∧ Echoes x a.payload r)
  path : ∀ p ∈ reply, HasPath S x y p
  books : Completion.Wrote (reply.toList.map .sourced) x y

variable {S : Bool} {x u w z y : Rust} {n : image.NodeDescriptor} {a : Raw} {s t h h' : image.HostState}
  {ends final : Option image.SwiftHostReceivers} {blank mid : Children} {ack : Option Ack} {slot : Nat}

theorem Posted.port {cursor : U64} (post : Posted S x u w z n a s t blank mid ends ack)
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (start : Rehomed x u n.state_slot.val s) (line : s.queue = h.queue)
    (finish : Rehomed z y n.state_slot.val { t with swift_receivers := final, next_origin_seq := cursor }) :
    AckPort S x y n.state_slot.val a h { t with swift_receivers := final, next_origin_seq := cursor } (ackPacket ack) := by
  obtain ⟨hs, rfl, lays, states'⟩ := start
  obtain ⟨ws, rfl, layw, states''⟩ := post.added
  obtain ⟨ys, rfl, layy, states'''⟩ := finish
  have written := post.books
  have path := post.path
  have queued := post.queued
  change layout ws = layout hs at layw
  change states ws = (states hs).set _ _ at states''
  cases ack with
  | none =>
    obtain ⟨rfl, rfl⟩ := queued
    refine ⟨?_, layy.trans (layw.trans lays), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, inv, .refl _ _,
      (by change s.queue.contents = h.queue.contents; rw [line]), rfl, (KeepsPaths.of (x := x) (y := { x with hosts := ys }) rfl rfl).weaken (fun _ => False.elim), path, .silent rfl⟩
    change states ys = (states ws).set _ _ at states'''
    rw [states''', states'', states', List.set_set, List.set_set]
  | some q =>
    obtain ⟨chosen, R, back⟩ := queued
    have hosts : states z.hosts = (states ws).set n.state_slot.val t := R.hosts
    have keep := R.paths.weaken (two := fun p => ∃ d ∈ (ackPacket (some q)).toList, p = d.id ∧ Echoes x a.payload d)
      (fun _ who => ⟨q.packet, .head _, who.2, back who.1⟩)
    refine ⟨?_, layy.trans (R.slots.trans (layw.trans lays)), R.aside, R.store, ?_, ?_, R.lengths,
      keep.around rfl rfl rfl rfl rfl, path, written.frame rfl rfl⟩
    · rw [states''', hosts, states'', states', List.set_set, List.set_set, List.set_set]
    · refine ⟨?_, ?_, by simp [ackPacket]⟩
      · intro d mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨R.absent, by change packets z _ = _; rw [R.stock, StoreSpec.Map.put, if_pos rfl]⟩
      · intro p other
        change packets z p = _
        rw [R.stock, StoreSpec.Map.put, if_neg (Ne.symm (other _ (.head _)))]
    · have sorted := R.queue
      dsimp only at sorted
      rw [line] at sorted
      exact sorted

variable {reply : Option image.PacketDescriptor}

theorem AckPort.lined (port : AckPort S x y slot a h h' reply)
    (apart : ∀ o ∈ h.queue.contents, ∀ p ∈ reply.toList, o.val ≠ p.id.val) :
    (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (packets y))) =
      line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x))) reply.toList := by
  have stay : ∀ o ∈ h.queue.contents, seesIn (packets y) o.val = seesIn (packets x) o.val := fun o waits => by
    unfold seesIn
    rw [port.stock.kept _ fun p is eq => apart o waits p is eq.symm]
  have queue := port.queue
  cases reply with
  | none =>
    have queue : h'.queue.contents = h.queue.contents := queue
    rw [queue]
    refine Prod.ext rfl (List.map_congr_left fun p inside => ?_)
    obtain ⟨o, waits, rfl⟩ := List.mem_map.mp inside
    exact stay o waits
  | some r =>
    exact entered_line (m := packets x) (m' := packets y) queue
      (fun p inside => by
        rw [← stay p inside]
        unfold seesIn
        change _ = ((StoreProof.storeView y.packets p.val).map StoreProof.entryOf).map _
        rw [Option.map_map]; rfl) stay (by unfold seesIn; rw [(port.stock.fresh r (by simp)).2]; rfl)

theorem AckPort.names {due : Option U64} (port : AckPort S x y slot a h h' (ackPacket ack)) :
    ∀ o ∈ ackOps a ack a.payload due, o.kind = .TxReady → o.payload.val ∈ h'.queue.contents.map (·.val) := by
  intro o inside wake
  rcases List.mem_append.mp inside with ready | timer
  · cases ack with
    | none => cases ready
    | some q =>
      simp only [ackWake, Option.map_some] at ready
      cases is : q.ready <;> rw [is] at ready
      · cases ready
      obtain rfl := List.mem_singleton.mp ready
      refine List.mem_map.mpr ⟨q.packet.id, ?_, rfl⟩
      rw [show h'.queue.contents = SourceTick.placed _ q.packet a.key.time_ns h.queue.contents from port.queue]
      exact (List.perm_insertIdx _ _ (SourceTick.place_le ..)).mem_iff.mpr (.head _)
  · exact absurd wake (drainOps_timer timer)

theorem AckPort.noted (port : AckPort S x y slot a h h' reply) (choosing : Choosing x)
    (p : Nat) (now : Noted y p) : Noted x p ∨ p ∈ reply.toList.map (·.id.val) := by
  obtain ⟨id, rfl, is⟩ := now
  rcases port.paths.noted choosing id is with was | ⟨d, mem, rfl, _⟩
  · exact .inl ⟨_, rfl, was⟩
  · exact .inr (List.mem_map_of_mem mem)

end DispatchProof.HostArm
