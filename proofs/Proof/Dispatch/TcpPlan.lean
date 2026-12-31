import Proof.Dispatch.TcpTimeout
import Proof.Dispatch.HostState

/-! # A TCP timeout as a function of the host's row

The model's body must be a function of the state that the host shows. `Resends`
says with the shipped functions what a due timeout computes, from the row alone:
the sender, the counters, and the host's part of the ledger. `spot` is the place
of a new packet in the queue, from what the queue's packets show. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival TcpSend
open Model (Seen)
open HostArm (Kept)
open TcpProof.Host (Retry)

/-! ## The place of a new packet -/

/-- The key of the source order, from what a waiting packet shows. -/
def seenKey (s : Option Nat × image.PacketDescriptor) : SourceSpec.Key :=
  ⟨SourceProof.control s.2.kind, s.1.isSome, s.1.getD 0, s.2.flow.val, s.2.id.val⟩

def ahead (k : SourceSpec.Key) : Seen → Bool
  | some s => decide ((seenKey s).le k)
  | none => false

/-- Where `packet`, sourced at `time`, joins a queue whose packets show `w`. -/
def spot (packet : image.PacketDescriptor) (time : U64) (w : List Seen) : Nat :=
  let k := SourceProof.sourced packet time
  if SourceProof.control packet.kind then (w.takeWhile (ahead k)).length
  else w.length - (w.reverse.takeWhile fun s => !ahead k s).length

/-- What a stored packet shows. -/
def shows (r : scalar.ResidentPacket) : Option Nat × image.PacketDescriptor :=
  (r.source_time_ns.map (·.val), { r.descriptor with ecn_marked := false })

theorem place_spot (look : Look) (packet : image.PacketDescriptor) (time : U64) (q : List event.PayloadId) :
    SourceProof.place look packet time q = spot packet time (q.map fun p => (look p).map shows) := by
  have same : ∀ k p, SourceProof.before look k p = ahead k ((look p).map shows) := by
    intro k p
    unfold SourceProof.before ahead
    cases look p with
    | none => rfl
    | some r =>
      simp only [Option.map_some, shows, seenKey, SourceProof.keyOf, Option.isSome_map]
      exact decide_eq_decide.mpr Iff.rfl
  have whole : ∀ (g : Bool → Bool) (k : SourceSpec.Key) (l : List event.PayloadId),
      ((l.map fun p => (look p).map shows).takeWhile fun s => g (ahead k s)).length =
        (l.takeWhile fun p => g (SourceProof.before look k p)).length := by
    intro g k l
    rw [List.takeWhile_map, List.length_map]
    congr 2
    funext p
    simp only [Function.comp, same]
  unfold SourceProof.place spot
  dsimp only
  split
  · exact (whole id _ q).symm
  · rw [← List.map_reverse, whole (fun b => !b), List.length_map]

/-! ## The computation -/

/-- What a due timeout computes. -/
structure Resent where
  generators : alloc.vec.Vec image.FlowGeneratorState
  next : U64
  sourced : U64
  segments : TcpLedger.Table
  packet : image.PacketDescriptor
  timer : Option image.TcpTimerState

/-- **A due TCP timeout, on the host's row.** Every line is one call of a shipped
    function. -/
structure Resends (k : Kept) (node : event.NodeId) (a : event.Event) (hit : TcpProof.Host.Hit)
    (gs : Slice image.FlowGeneratorState) (choice : Retry) (i : stage_index.HostStageSlot) (position : Usize)
    (g g' : image.FlowGeneratorState) (nodes : U64) (plan : scalar.TcpSendPlan) (o : Resent) : Prop where
  expires : scalar.tcp.expire k.state.generators.deref_mut.1 node a = ok (some hit, gs)
  chooses : scalar.tcp.select ledger ⟨k.segments⟩ hit.1 (some hit.2.1) = ok (.Ok choice)
  index : k.index = some i
  finds : stage_index.HostStageIndex.first_generator i.index hit.1 = ok (some position, i.index)
  sender : gs.val[position.val]? = some g
  counts : nodes.val = k.net.nodes.val.length
  prepares : scalar.tcp.prepare { node := node, nodes := nodes, flow := hit.1, now := a.key.time_ns } g
    k.state.next_payload_seq k.state.sourced_packets choice false false = ok (.Ok plan, g', o.next, o.sourced)
  stores : o.generators.val = gs.val.set position.val g'
  records : scalar.tcp.record_attempts ledger ⟨k.segments⟩ plan.packets.deref = ok (.Ok (), o.segments)
  one : plan.packets.val = [o.packet]
  timer : plan.timer = o.timer

/-- **The row determines the computation.** -/
theorem Resends.unique {k : Kept} {node : event.NodeId} {a : event.Event} {hit hit' gs gs' choice choice' i i'
    position position' g g' h h' nodes nodes' plan plan' o o'}
    (one : Resends k node a hit gs choice i position g g' nodes plan o)
    (two : Resends k node a hit' gs' choice' i' position' h h' nodes' plan' o') : o = o' := by
  have e := same (one.expires.symm.trans two.expires)
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have e := same (one.chooses.symm.trans two.chooses)
  simp only [core.result.Result.Ok.injEq] at e
  subst e
  obtain rfl := Option.some.inj (one.index.symm.trans two.index)
  have e := same (one.finds.symm.trans two.finds)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl := Option.some.inj (one.sender.symm.trans two.sender)
  obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (one.counts.trans two.counts.symm)
  have e := same (one.prepares.symm.trans two.prepares)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, next, sourced⟩ := e
  have e := same (one.records.symm.trans two.records)
  simp only [Prod.mk.injEq, true_and] at e
  have gens : o.generators = o'.generators := alloc.vec.Vec.ext _ _ (one.stores.trans two.stores.symm)
  have packet : o.packet = o'.packet := by
    have := one.one.symm.trans two.one
    simpa using this
  have timer := one.timer.symm.trans two.timer
  obtain ⟨_, _, _, _, _, _⟩ := o
  obtain ⟨_, _, _, _, _, _⟩ := o'
  simp_all

/-- The private rest of the host after the step. -/
def Resent.rest (o : Resent) (k : Kept) : Kept :=
  { k with
    state := { k.state with
      generators := o.generators, next_payload_seq := o.next, sourced_packets := o.sourced }
    segments := o.segments.entries }

/-! ## The row before and after the call -/

/-- The flows that a host sends. -/
def sends (h : image.HostState) : event.FlowId → Bool := fun f => h.generators.val.any fun g => decide (g.flow = f)

/-- The private rest that the row of host `slot` shows. -/
abbrev restOf (sentBits : Model.SentBits) (x : Rust) (ledger : TcpLedger.Table) (t : scalar.HostTables)
    (slot : Nat) (h : image.HostState) : Kept := (HostArm.row sentBits t.indices.val ledger x.image slot h).rest

/-- **The call computes what the row says.** -/
theorem Due.resends {sentBits : Model.SentBits} {x w : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h h' : image.HostState} {position : Usize} {g g' g2 : image.FlowGeneratorState}
    {hit : TcpProof.Host.Hit} {plan : scalar.TcpSendPlan} {s : image.TcpGenerator} {choice : Retry} {nodes : U64}
    {p : image.PacketDescriptor} (D : Due x w node a t h position g g' hit plan)
    (flow : hit.1 = g.flow) (R : Repeats x w node a t h position g s plan h')
    (S : Shipped x node a t h position g' hit plan h' choice nodes g2)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) (one : plan.packets.val = [p]) :
    ∃ i, Resends (restOf sentBits x x.tcp_sent_segments t node.state_slot.val h) node.id a hit
      (h.generators.deref_mut.1.set position g') choice i position g' g2 nodes plan
      ⟨h'.generators, h'.next_payload_seq, h'.sourced_packets, TcpLedger.slice (sends h) w.tcp_sent_segments, p,
        plan.timer⟩ := by
  obtain ⟨i, index, found⟩ := S.finds
  have on : sends h g.flow = true :=
    List.any_eq_true.mpr ⟨g, List.mem_of_getElem? D.sender, by simp⟩
  have values : (h.generators.deref_mut.1.set position g').val = h.generators.val.set position.val g' := by
    simp only [alloc.vec.Vec.deref_mut]; exact Slice.set_val_eq _ _ _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, batch, _⟩ := R.step
  refine ⟨i, ?_⟩
  exact
    { expires := D.found
      chooses := (TcpLedger.select_slice (keep := sends h) (by rw [flow]; exact on) x.tcp_sent_segments _).trans S.chooses
      index := index
      finds := found
      sender := by
        rw [values, List.getElem?_set_self (List.getElem?_eq_some_iff.mp D.sender).1]
      counts := S.counts
      prepares := S.prepares
      stores := by rw [values]; exact S.stores
      records := TcpLedger.recorded_slice (keep := sends h) (flow := g.flow) sorted
        (fun q mem => TcpLedger.planned_flow batch q (by simpa [alloc.vec.Vec.deref] using mem)) on R.noted
      one := one
      timer := rfl }

/-- **The row after the call has the computed rest.** `records`: the queue shows the same
    HPCC records, because a new packet has none. -/
theorem Repeats.rest {sentBits : Model.SentBits} {x w y : Rust} {node : image.NodeDescriptor} {a : event.Event}
    {t : scalar.HostTables} {h h' h2 : image.HostState} {position : Usize} {g : image.FlowGeneratorState}
    {s : image.TcpGenerator} {plan : scalar.TcpSendPlan} {p : image.PacketDescriptor}
    (R : Repeats x w node a t h position g s plan h') (sender : h.generators.val[position.val]? = some g)
    (last : ∃ q pending seq, h2 = { h' with queue := q, tx_ready_pending := pending, next_origin_seq := seq })
    (records : SwitchArm.shown (h2.queue.contents.map (·.val)) (HostArm.recordsOf h2.pfc) =
      SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc))
    (options : SwitchArm.visible (h2.queue.contents.map (·.val)) (HostArm.optionsOf h2.tcp_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers))
    (bitmaps : SwitchArm.visible (h2.queue.contents.map (·.val)) (HostArm.bitmapsOf h2.swift_receivers) =
      SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers)) :
    restOf sentBits x w.tcp_sent_segments t node.state_slot.val h2 =
      Resent.rest ⟨h'.generators, h'.next_payload_seq, h'.sourced_packets,
        TcpLedger.slice (sends h) w.tcp_sent_segments, p, plan.timer⟩
        (restOf sentBits x x.tcp_sent_segments t node.state_slot.val h) := by
  obtain ⟨q, pending, seq, rfl⟩ := last
  obtain ⟨c, rto, u, timer, nodes, emitted, sourced, n, _, _, _, _, _, _, _, gens, _, generators, eq⟩ := R.step
  clear R
  obtain ⟨G, N, S, rfl⟩ : ∃ G N S, h' = { h with
      generators := G, next_payload_seq := N, sourced_packets := S } := ⟨_, _, _, eq⟩
  clear eq
  have flows : sends { h with generators := G, next_payload_seq := N, sourced_packets := S } = sends h := by
    funext f
    unfold sends
    dsimp only at gens ⊢
    rw [gens]
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp sender
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨g', mem, is⟩
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact ⟨g', old, is⟩
      · exact ⟨g, at' ▸ List.getElem_mem fits, is⟩
    · rintro ⟨g', mem, is⟩
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      by_cases here : position.val = j
      · subst here
        refine ⟨_, List.mem_set fits _, ?_⟩
        rw [← is, at']; rfl
      · exact ⟨_, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_set_ne here]; exact List.getElem?_eq_getElem inside⟩,
          is⟩
  have kept : (w.tcp_sent_segments.entries.filter fun e => sends { h with
        generators := G, next_payload_seq := N, sourced_packets := S } e.1) =
      w.tcp_sent_segments.entries.filter fun e => sends h e.1 := by rw [flows]
  unfold restOf HostArm.row Resent.rest
  dsimp only
  rw [show SwitchArm.shown (q.contents.map (·.val)) (HostArm.recordsOf h.pfc) = _ from records,
    show SwitchArm.visible (q.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers) = _ from options,
    show SwitchArm.visible (q.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers) = _ from bitmaps]
  exact congrArg (fun l => (⟨HostArm.erase { h with
    generators := G, next_payload_seq := N, sourced_packets := S }, t.indices.val[node.state_slot.val]?, l, x.image,
    SwitchArm.shown (h.queue.contents.map (·.val)) (HostArm.recordsOf h.pfc),
    SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.optionsOf h.tcp_receivers),
    SwitchArm.visible (h.queue.contents.map (·.val)) (HostArm.bitmapsOf h.swift_receivers)⟩ : Kept)) kept

end DispatchProof.TcpTimeout
