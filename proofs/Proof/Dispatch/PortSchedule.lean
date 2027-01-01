import Proof.Dispatch.SwitchSelect

/-! # The discipline at the port named by a ready event

Indices here are local to the port. A high FIFO, if present, takes
precedence. Only a packet of the data queue changes the byte counter. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {s : image.SwitchState} {q q' : image.SwitchQueueState}
    {j slot i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {egress : event.LinkId} {target : core.result.Result event.NodeId scalar.ExecutionError}
    {parent : Raw} {port : scalar.switch.SwitchPort} {served : Option scalar.switch.ServedPacket}
    {k : Kept} {node : image.NodeDescriptor}

abbrev lineOf (q : image.SwitchQueueState) := (waitingPackets q).map (·.val)

theorem StartedAt.position (F : StartedAt j true x y slot s q q' egress i payload e target) :
    (lineOf q)[i]? = some payload.val := by rw [lineOf, List.getElem?_map, F.at']; rfl

theorem StartedAt.seen (F : StartedAt j true x y slot s q q' egress i payload e target) :
    (seenIn x (lineOf q))[i]? = some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
  simp only [seenIn, List.getElem?_map, F.position, Option.map_some, F.stored]; rfl

theorem StartedAt.debit (F : StartedAt j true x y slot s q q' egress i payload e target)
    (found : s.queues.val[j]? = some q) (low : high q.pfc = [])
    (old : k.bytes = counter s j x.switch_queue_bytes.val[slot]?) :
    counter s j y.switch_queue_bytes.val[slot]? = charged k.bytes (seenIn x (lineOf q)) i := by
  rcases F.bytes with ⟨_, v, b, b', v', read, at', less, set, bytes⟩ | ⟨full, _⟩
  · obtain ⟨w, was, before⟩ := counter_at s found at'
    have updated := counter_update (u := s) found rfl at' set was
    rw [bytes, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, updated]
    simp only [charged, old, read, was, F.seen, before, less]
  · contradiction

/-- Policy step at the port before the packet and its blocks leave the switch. -/
def Scheduled (policy : Policy) (x y : Rust) (port : scalar.switch.SwitchPort) (parent : Raw)
    (s : image.SwitchState) (q : image.SwitchQueueState) (k : Kept) (served : Option scalar.switch.ServedPacket) : Prop :=
  let seen := seenIn x (lineOf q)
  q.in_service = none ∧ ServingAt port.queue_slot.val true x y port.state_slot.val s q port.egress_link
    (policy.pick k (lineOf q) seen)
    (fun i u q' => u = (none, none) ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧
      q'.egress_link = q.egress_link ∧ policy.start k seen i parent =
        { leaving k seen i with
          bytes := counter s port.queue_slot.val y.switch_queue_bytes.val[port.state_slot.val]?
          queues := [erase q'] } ∧
      (∀ first, policy.sends k seen i parent first = none) ∧ policy.owes k seen i parent) served

theorem scheduled_head (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (low : high q.pfc = []) (queues : k.queues = [erase q])
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (run : scalar.switch.TransitionState.serve_head true x parent port = ok (.Ok served, y)) :
    Scheduled heads x y port parent s q k served := by
  obtain ⟨free, effect⟩ := served_head store read found low run
  refine ⟨free, ?_⟩
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨rfl, plan, order, shape⟩, packet, F⟩ := effect
    refine ⟨0, q', payload, e, picks, ⟨plan, order, by rw [shape], ?_, fun _ => rfl, trivial⟩, packet, F⟩
    have same' : erase q' = erase q := by rw [shape]; rfl
    rw [F.debit found low old, same', ← queues]; rfl

theorem scheduled_high {head : event.PayloadId} {rest : List event.PayloadId} {v : scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (order : high q.pfc = head :: rest) (queues : k.queues = [erase q])
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (run : scalar.switch.TransitionState.serve_high true x parent port head = ok (.Ok v, y)) :
    Scheduled headersFirst x y port parent s q k (some v) := by
  obtain ⟨free, q', e, packet, plan, orders, shape, F⟩ := served_high store read found order run
  have link : q'.egress_link = q.egress_link := by
    have := congrArg image.SwitchQueueState.egress_link shape
    exact this
  refine ⟨free, 0, q', head, e, rfl, ⟨plan, orders, link, ?_, fun _ => rfl, trivial⟩, packet, F⟩
  have bytes : y.switch_queue_bytes = x.switch_queue_bytes := by
    rcases F.bytes with ⟨empty, _⟩ | ⟨_, same, _⟩
    · rw [order] at empty; cases empty
    · exact same
  simp only [headersFirst, queues, List.map_cons, List.map_nil, F.seen, Option.join_some, bytes, old, shape]

theorem scheduled_round (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (low : high q.pfc = []) (queues : k.queues = [erase q])
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (noPfc : pfcOf q.pfc = none) (fair : servesHead q = false)
    (unordered : orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val = none)
    (unique : (lineOf q).Nodup) (named : Named x (lineOf q))
    (run : scalar.switch.TransitionState.serve_round_robin false true x node parent port = ok (.Ok served, y)) :
    Scheduled rounds x y port parent s q k served := by
  have queueR : lineOf q = q.queue.contents.map (·.val) := by rw [lineOf, waits_low low]
  have seenEq : seenIn x (lineOf q) = seenOf x q.queue.contents := by
    rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  obtain ⟨state, round, free, answer, effect⟩ := served_round store read found low noPfc fair unordered
    (queueR ▸ unique) (by rw [← seenEq, ← queueR]; exact named) run
  obtain ⟨service, chosen⟩ : ∃ service, RoundSpec.choose state
      ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet)
      ((descriptors (seenOf x q.queue.contents)).map RoundProof.packet) = .ok service := by
    rcases answer with ⟨_, idle⟩ | ⟨v, some'⟩
    · exact ⟨_, idle⟩
    · exact ⟨_, some'⟩
  have turned : turn k (seenIn x (lineOf q)) = service := by
    have round' : roundOf (erase q).scheduler = some state := round
    simp only [turn, queues, round', seenEq, chosen]
  have picks : rounds.pick k (lineOf q) (seenIn x (lineOf q)) =
      service.map fun v => (q.queue.contents.map (·.val)).idxOf v.selected.id := by
    simp only [rounds, turned]
    rw [queueR]
  have effect := effect service chosen
  refine ⟨free, ?_⟩
  rw [picks]
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, hit, ⟨plan, order, w, rfl, after, shape⟩, packet, F⟩ := effect
    refine ⟨i, q', payload, e, hit, ⟨plan, order, by rw [shape], ?_, fun _ => rfl, trivial⟩, packet, F⟩
    simp only [rounds, queues, turned, F.debit found low old]
    have next : installed (erase q).scheduler w.after = q'.scheduler := installed_eq after
    rw [next, shape]; rfl

theorem scheduled_at {trim : Bool} {via : HostArm.Paths}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (queues : k.queues = [erase q])
    (old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]?)
    (order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val)
    (bare' : Bare k) (fitted : Fitted trim k)
    (unique : (lineOf q).Nodup) (named : Named x (lineOf q)) (lines : Lines k s.next_origin_seq.val (seenIn x (lineOf q)))
    (run : scalar.switch.TransitionState.serve false true trim x node parent port = ok (.Ok served, y)) :
    Scheduled (disciplined via) x y port parent s q k served := by
  obtain ⟨noPfc, noCredit, unordered⟩ := bare' _ queues
  have pc : paused k = false := by simp only [paused, queues, noPfc]; rfl
  have cc : onCredit k = false := by simp only [onCredit, queues, noCredit]; rfl
  have noPfc : pfcOf q.pfc = none := (pfcOf_unrecorded _).symm.trans noPfc
  have quiet : trim = false → high q.pfc = [] := by
    intro off
    rw [← high_erase, high_trim, (fitted.plain off _ queues).2]; rfl
  have chose := disciplined_pick via lines.order lines.controls (show
    (seenIn x (lineOf q)).map (fun x => x.map fun y => y.2.id.val) = (lineOf q).map some from named)
  dsimp only [Scheduled]
  rw [← chose]
  simp only [disciplined, switched, controlled, Policy.by, cc, pc, Bool.false_eq_true, ite_false]
  rcases serve_split read found quiet run with ⟨low, run⟩ | ⟨head, rest, v, high', rfl, start⟩
  swap
  · have full : SwitchArm.headers k ≠ 0 := by simp [SwitchArm.headers, queues, high_erase, high']
    simp only [trimmed, full, ite_false]
    exact scheduled_high store read found high' queues old start
  have low' : SwitchArm.headers k = 0 := by simp [SwitchArm.headers, queues, high_erase, low]
  have scheduler : scalar.scheduler_serves_head q.scheduler = ok (servesHead q) := by
    unfold servesHead; cases q.scheduler <;> rfl
  have head : byHead k = servesHead q := by rw [byHead, queues]; rfl
  simp only [trimmed, low', ite_true, bare, head]
  cases fair : servesHead q with
  | false =>
    simp only [scheduler, bind_ok, fair, Bool.false_eq_true, ite_false] at run
    simp only [Bool.false_eq_true, ite_false]
    simpa only [Scheduled, rounds] using scheduled_round store read found low queues old noPfc fair (order.symm.trans unordered) unique named run
  | true =>
    simp only [scheduler, bind_ok, fair, ite_true, (SwitchArrive.pfc_none false noPfc).1, core.option.Option.is_some,
      Option.isSome_none, Bool.false_eq_true, ite_false] at run
    simp only [ite_true]
    simpa only [Scheduled, heads] using scheduled_head store read found low queues old run

end DispatchProof.SwitchReady
