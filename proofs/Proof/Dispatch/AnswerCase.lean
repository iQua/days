import Proof.Dispatch.PlainArrival
import Proof.Dispatch.FeedbackArrival
import Proof.Dispatch.Fresh
import Proof.Dispatch.Inbound
import Proof.Dispatch.SwitchReady
import Proof.Dispatch.Sizes
import Proof.Dispatch.FlowSearch

/-! # A receiver that answers a packet

The data packet ends, and the host may queue an ACK or a NACK.
`replied` says what `send_reply` does, for every shape of the host store. `answers`
joins it with the end of the data packet. `replying` takes both to the run. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The parts of the state that an arriving packet and its answer leave alone. -/
def Aside (x y : Rust) : Prop :=
  y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders ∧ y.local_node = x.local_node ∧ y.image = x.image ∧
    y.tcp_sent_segments = x.tcp_sent_segments ∧ y.superseded_timers = x.superseded_timers ∧
    y.has_selective_roce = x.has_selective_roce

/-- **A choice for a packet that is not stored** changes no path of a stored packet. -/
theorem install_apart {x y : Rust} {payload : event.PayloadId} {choice : U32}
    (absent : StoreProof.storeMap StoreProof.payloadOf x.packets payload.val = none)
    (run : scalar.TransitionState.install_spray_choice x payload choice = ok y) :
    KeepsPaths x y (· = payload) ∧
      (Choosing x → x.spray.isSome = true → drawnFor y payload = some choice) ∧ ∃ choices, y = { x with spray := choices } := by
  unfold scalar.TransitionState.install_spray_choice at run
  cases has : x.spray with
  | none => simp only [has] at run; cases same run; exact ⟨(KeepsPaths.of rfl rfl).weaken fun _ => False.elim, by simp, _, rfl⟩
  | some rt =>
  simp only [has] at run
  obtain ⟨⟨o, ps⟩, insert, run⟩ := bound run
  cases same run
  by_cases before : Choosing x
  swap
  · exact ⟨⟨fun b => absurd b before, fun b => absurd b before, by simp [has], fun b => absurd b before,
      fun b => absurd b before, fun b => absurd b before⟩, fun b => absurd b before, _, rfl⟩
  obtain ⟨t, step, inv, view, _⟩ := StoreProof.store_insert choiceInst choiceCopy choiceOf choice_reads rt.packets
    (before.table rt has) ⟨payload, choice⟩
    (StoreProof.store_insert_room choiceInst choiceCopy choiceOf choice_reads rt.packets (before.table rt has)
      ⟨payload, choice⟩ insert)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
  refine ⟨?_, ?_, _, rfl⟩
  swap
  · intro _ _
    simp [drawnFor, choiceAt, view, StoreSpec.Map.put, choiceOf]
  have after : Choosing { x with spray := some { rt with packets := ps } } :=
    ⟨fun _ eq => by cases eq; exact inv, .kept (x := x) rfl (by rw [has]; rfl) before.steered,
      Remembers.kept before.memory rfl (by rw [has]; rfl)⟩
  refine ⟨fun _ => after, fun _ d _ was => path_congr (x := x)
    (y := { x with spray := some { rt with packets := ps } }) rfl before after ?_, by simp [has], fun _ p drawn => ?_,
    fun _ => ⟨rfl, fun _ => by simp only [entryNow, has, Option.bind_some]⟩, fun _ _ ⟨_, is, was⟩ => .inl ⟨rt, has, by cases is; exact was⟩⟩
  · have other : d.id.val ≠ payload.val := fun eq => was (eq ▸ absent)
    have map : StoreProof.storeMap choiceOf ps d.id.val = StoreProof.storeMap choiceOf rt.packets d.id.val := by
      rw [view]; simp [StoreSpec.Map.put, choiceOf, other]
    simp only [has, Option.map_some, choiceAt, map]
  · refine or_iff_not_imp_right.mpr fun other => ?_
    have other : p.val ≠ payload.val := fun eq => other (UScalar.eq_of_val_eq eq)
    have map : StoreProof.storeMap choiceOf ps p.val = StoreProof.storeMap choiceOf rt.packets p.val := by
      rw [view]; simp [StoreSpec.Map.put, choiceOf, other]
    simpa only [drawnFor, has, Option.bind_some, choiceAt, map] using drawn

/-- **What `send_reply` does**: the answer is stored with this instant as its source time
    and takes its place in the source order of the queue. It gets a path choice only if `chosen` holds. -/
structure Replied (x y : Rust) (slot : Nat) (parent : event.Event) (reply : image.PacketDescriptor) (chosen : Prop)
    (s s' : image.HostState) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = layout x.hosts
  aside : Aside x y
  absent : packets x reply.id.val = none
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  stock : packets y = (packets x).put reply.id.val ⟨reply, some parent.key.time_ns.val, ⟨0, false⟩⟩
  queue : s'.queue.contents = SourceTick.placed (fun p => StoreProof.storeView y.packets p.val) reply
    parent.key.time_ns s.queue.contents
  paths : KeepsPaths x y (fun p => chosen ∧ p = reply.id)
  lengths : saved y.packets = saved x.packets
  row : s' = { s with queue := s'.queue, next_origin_seq := s'.next_origin_seq }

/-- The reply writer stores the echoed value under the reply's id. -/
def Copied (SPRAY : Bool) (x y : Rust) (reply : image.PacketDescriptor) (echoed : Option U32) : Prop :=
  SPRAY = true → Choosing x → x.spray.isSome = true → ∀ value, echoed = some value → drawnFor y reply.id = some value

theorem replied {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {reply : image.PacketDescriptor} {echoed : Option U32} {ready : Bool} {before out : Children}
    (whole : x.local_node = none) (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.send_reply SPRAY x node parent reply echoed ready before = ok (.Ok (), y, out)) :
    ∃ s s', Replied x y node.state_slot.val parent reply (SPRAY = true ∧ echoed ≠ none) s s' ∧ Copied SPRAY x y reply echoed ∧
      (if ready then scalar.switch.ChildEmission.emit ⟨node.id, .TxReady, reply.id, parent.key.time_ns⟩ node.id
          s.next_origin_seq parent before = ok (.Ok (), s'.next_origin_seq, out)
        else s'.next_origin_seq = s.next_origin_seq ∧ out = before) := by
  unfold scalar.host.TransitionState.send_reply at run
  obtain ⟨⟨r, v⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have lengths := SourceTick.entered_saved inv enter
  obtain ⟨absent, ⟨ps, rfl⟩, inv', stock⟩ := SourceTick.entered inv enter
  have none' : StoreProof.storeMap StoreProof.payloadOf x.packets reply.id.val = none := by
    rw [← StoreProof.storeView_eq]; exact Option.map_eq_none_iff.mp absent
  obtain ⟨⟨w, reply'⟩, choose, run⟩ := bound run
  have chosen : reply = reply' ∧ KeepsPaths x w (fun p => (SPRAY = true ∧ echoed ≠ none) ∧ p = reply.id) ∧ Copied SPRAY x w reply echoed ∧ ∃ sp, w = { x with packets := ps, spray := sp } := by
    have plain : KeepsPaths x { x with packets := ps } (fun p => (SPRAY = true ∧ echoed ≠ none) ∧ p = reply.id) :=
      (KeepsPaths.of (x := x) (y := { x with packets := ps }) rfl rfl).weaken fun _ => False.elim
    split at choose
    · rename_i on
      cases echoed with
      | none => cases same choose; exact ⟨rfl, plain, fun _ _ _ _ => nofun, _, rfl⟩
      | some choice =>
        obtain ⟨w', install, choose⟩ := bound choose
        cases same choose
        -- The choice table does not depend on the packets.
        have apart : scalar.TransitionState.install_spray_choice x reply.id choice =
            ok { w with packets := x.packets } := by
          unfold scalar.TransitionState.install_spray_choice at install ⊢
          dsimp only at install ⊢
          cases has : x.spray with
          | none => simp only [has] at install ⊢; cases same install; rw [← has]
          | some rt =>
            simp only [has] at install ⊢
            obtain ⟨⟨o, t⟩, insert, install⟩ := bound install
            rw [insert, bind_ok]; cases same install; rfl
        obtain ⟨keeps, copied, sp, eq⟩ := install_apart none' apart
        have shape : w = { x with packets := w.packets, spray := sp } := by
          have := congrArg (fun z : Rust => { z with packets := w.packets }) eq
          exact this
        have packets : w.packets = ps := by
          unfold scalar.TransitionState.install_spray_choice at install
          dsimp only at install
          cases has : x.spray with
          | none => simp only [has] at install; cases same install; rfl
          | some rt =>
            simp only [has] at install
            obtain ⟨⟨_, _⟩, _, install⟩ := bound install
            cases same install; rfl
        rw [eq] at keeps copied
        have shape : w = { x with packets := ps, spray := sp } := packets ▸ shape
        subst shape
        exact ⟨rfl, ⟨fun b => .of (keeps.choosing b) rfl rfl, fun b d _ was => keeps.path b d was was, keeps.sprays,
          fun b p now => (keeps.noted b p now).imp_right fun eq => ⟨⟨on, nofun⟩, eq⟩, keeps.counts,
          fun b p d => (keeps.drops b p d).imp_right fun h => ⟨h.1, fun _ => by_contra fun old => old (h.2 old)⟩⟩,
          fun _ before on _ h => by cases h; exact copied before on, sp, rfl⟩
    · rename_i off
      cases same choose; exact ⟨rfl, plain, fun h => absurd h off, _, rfl⟩
  obtain ⟨rfl, keeps, copied, sp, rfl⟩ := chosen
  obtain ⟨⟨r1, l⟩, log, run⟩ := bound run
  have kept := SourceTick.recorded log
  cases r1 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
  obtain ⟨⟨r2, back⟩, port, run⟩ := bound run
  cases r2 with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨s, host, rfl, put⟩ := port_lent (by exact whole) port
  obtain ⟨q, wait, run⟩ := bound run
  have order := SourceTick.enqueued (packets := ps) (TcpSend.reads_of inv') wait
  have finish : ∀ {seq}, y = back (.Ok ({ Arrival.portOf s ps with queue := q, next_origin_seq := seq },
      s.sourced_packets)) →
      Replied x y node.state_slot.val parent reply (SPRAY = true ∧ echoed ≠ none) s { s with queue := q, next_origin_seq := seq } ∧ Copied SPRAY x y reply echoed := by
    rintro seq rfl
    obtain ⟨hs, eq, slots, state⟩ := put { Arrival.portOf s ps with queue := q, next_origin_seq := seq } s.sourced_packets
    rw [eq]
    exact ⟨⟨host, state, slots, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, absent, inv', stock, order,
      keeps.around rfl rfl rfl rfl rfl, lengths, rfl⟩, copied⟩
  cases ready with
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨r3, seq, all⟩, send, run⟩ := bound run
    cases same run
    exact ⟨s, _, (finish rfl).1, (finish rfl).2, send⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    cases same run
    obtain ⟨step, copy⟩ := finish (seq := s.next_origin_seq) rfl
    exact ⟨s, _, step, copy, rfl, rfl⟩

/-! ## What the arrival reads -/

/-- The packet reached a declared flow, at the end that the handler asks for. -/
theorem at_end {x : Rust} {node goal : event.NodeId} {id : event.FlowId} {f : image.FlowDescriptor}
    (look : scalar.TransitionState.flow x id = ok (.Ok f))
    (ends : scalar.host.endpoint node goal f.id = ok (.Ok ())) : flowOf x.image id = some f ∧ node = goal := by
  constructor
  · unfold scalar.TransitionState.flow at look
    unfold flowOf; rw [look]; rfl
  · unfold scalar.host.endpoint at ends
    simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok] at ends
    split at ends
    · rename_i eq; simpa using eq
    · simp at ends

/-- The parts of a host, lent from any shape of the store. The handlers of data give back
    the senders, the stages and the port as they were. -/
theorem parts_lent {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧ v.stages.items.val = s.stages.val ∧
      v.pfc = s.pfc ∧ v.roce_receivers = s.roce_receivers ∧ v.received_packets = s.received_packets ∧
      v.next_payload_seq = s.next_payload_seq ∧ v.sourced_packets = s.sourced_packets ∧
      v.in_service = s.in_service ∧ v.tx_ready_pending = s.tx_ready_pending ∧
      v.roce_selective = s.roce_selective ∧
      ∀ wake next sourced total pfc receivers selective, Rehomed x (back (.Ok ({ v with
          tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
          received_packets := total, pfc := pfc, roce_receivers := receivers
          roce_selective := selective }, index))) node.state_slot.val { s with
            tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
            received_packets := total, pfc := pfc, roce_receivers := receivers
            roce_selective := selective } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  obtain ⟨⟨rows, putRows⟩, table, run⟩ := bound run
  have table : putRows rows = s.tcp_receivers := by
    cases form : s.tcp_receivers <;> rw [form] at table <;> cases same table <;> rfl
  cases same run
  exact ⟨s, at' ▸ E.state, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun wake next sourced total pfc receivers selective => by
    dsimp only; rw [table]; exact rehomed E at' _⟩

/-- The receiver of a flow, lent. -/
theorem receiver_lent {receivers : Option (Slice image.RoceReceiverState)} {flow : event.FlowId}
    {receiver : image.RoceReceiverState} {back : Option image.RoceReceiverState → Option (Slice image.RoceReceiverState)}
    (run : scalar.qp.receiver_mut receivers flow = ok (some receiver, back)) :
    ∃ rs position, receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ ∀ r', back (some r') = some (rs.set position r') := by
  unfold scalar.qp.receiver_mut at run
  cases receivers with
  | none => cases same run
  | some rs =>
  obtain ⟨o, found, run⟩ := bound run
  cases o with
  | none => cases same run
  | some position =>
  obtain ⟨⟨r, put⟩, take, run⟩ := bound run
  cases same run
  obtain ⟨at', wrote⟩ := DispatchProof.SwitchReady.slice_taken take
  exact ⟨rs, position, rfl, found, at', fun r' => congrArg some (by rw [Slice.eq_iff, wrote]; simp)⟩

/-! ## From the two steps to the run -/

/-- The wake of an idle transmitter by the answer. -/
def wakes (a : Raw) : Option (image.PacketDescriptor × Bool) → List scalar.ChildEmission
  | some (r, true) => [⟨a.target, .TxReady, r.id, a.key.time_ns⟩]
  | _ => []

/-- The wake of an answer is due at once. -/
theorem wakes_due {a : Raw} {out : Option (image.PacketDescriptor × Bool)} :
    ∀ o ∈ wakes a out, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
  intro o inside _
  unfold wakes at inside
  split at inside
  · obtain rfl := List.mem_singleton.mp inside; rfl
  · cases inside

/-- The data packet ended, and the host has no answer. -/
theorem Taken.silent {x y : Rust} {slot : Nat} {packet : image.PacketDescriptor} {s s' : image.HostState} {a : Raw}
    {mark : Option stage_index.HostStageSlot} (T : Taken x y slot packet s s' mark) (whole : x.local_node = none) (named : packet.id = a.payload)
    (grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val)
    (port : s'.queue = s.queue ∧ s'.in_service = s.in_service ∧ s'.departed_packets = s.departed_packets ∧
      s'.next_origin_seq = s.next_origin_seq) :
    Answering x y slot a s s' none [] mark :=
  ⟨T.host, T.hosts, T.indices, T.switches, T.whole.trans whole, T.net, T.ledger, T.flag, T.store, ⟨_, named ▸ T.ends, by simp, rfl⟩, T.lengths,
    (show s'.queue.contents = s.queue.contents by rw [port.1]), T.paths.weaken fun _ => False.elim, grows, port.2.1, port.2.2.1, by rw [port.2.2.2]; rfl⟩

/-- A row of the trace changes nothing that the run reads. -/
theorem Taken.traced {x w : Rust} {slot : Nat} {packet : image.PacketDescriptor} {s s' : image.HostState}
    {mark : Option stage_index.HostStageSlot} (T : Taken x w slot packet s s' mark) (trace) :
    Taken x { w with mechanism_transitions := trace } slot packet s s' mark :=
  ⟨T.host, T.hosts, T.indices, T.switches, T.whole, T.net, T.ledger, T.flag, T.timers, T.store, T.ends,
    T.paths.around rfl rfl rfl rfl rfl, T.lengths⟩

/-- The data packet ended, and the answer joined the queue. -/
theorem Taken.answers {x w y : Rust} {slot : Nat} {packet reply : image.PacketDescriptor}
    {s s₁ s₂ s' : image.HostState} {a : Raw} {ready : Bool} {mark : Option stage_index.HostStageSlot} {chosen : Prop}
    (T : Taken x w slot packet s s₁ mark)
    (R : Replied w y slot a reply chosen s₂ s') (back : chosen → Echoes x a.payload reply)
    (whole : x.local_node = none) (named : packet.id = a.payload) (differs : reply.id.val ≠ packet.id.val)
    (grows : s.next_payload_seq.val ≤ s₁.next_payload_seq.val)
    (port : s₁.queue = s.queue ∧ s₁.in_service = s.in_service ∧ s₁.departed_packets = s.departed_packets ∧
      s₁.next_origin_seq = s.next_origin_seq)
    (cursor : s'.next_origin_seq.val = s₂.next_origin_seq.val + (wakes a (some (reply, ready))).length) :
    s₂ = s₁ ∧ Answering x y slot a s s' (some reply) (wakes a (some (reply, ready))) mark := by
  have at' : (states w.hosts)[slot]? = some s₁ := by
    rw [T.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp T.host).1]
  obtain rfl : s₂ = s₁ := Option.some.inj (R.host.symm.trans at')
  obtain ⟨sw, bytes, orders, node, net, ledger, _, flag⟩ := R.aside
  have row := R.row
  refine ⟨rfl, ⟨T.host, ?_, R.slots.trans T.indices, ⟨sw.trans T.switches.1, bytes.trans T.switches.2.1,
    orders.trans T.switches.2.2⟩, node.trans (T.whole.trans whole), net.trans T.net, ledger.trans T.ledger,
    flag.trans T.flag, R.store,
    ⟨_, named ▸ T.ends, by simp, R.absent, R.stock⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [R.hosts]
    change (states w.hosts).set slot s' = _
    rw [T.hosts, List.set_set]
  · intro p stored
    rw [R.lengths]
    by_cases was : packets w p = none
    · -- Only the answer is new, and a packet that is not stored has no saved length.
      have new : p = reply.id.val := by
        by_contra other
        exact stored (by rw [R.stock, StoreSpec.Map.put, ite_eq_right other]; exact was)
      have other : packets w p = packets x p := drop_other T.ends (by rw [new]; exact differs)
      rw [saved_absent was, saved_absent (other ▸ was)]
    · exact T.lengths p was
  · have := R.queue
    rw [port.1] at this; exact this
  · refine (T.paths.trans R.paths fun p stored was => ?_).weaken fun p who => have ⟨is, eq⟩ := who.resolve_left id; ⟨reply, rfl, eq, back is⟩
    -- A stored packet that was stored before the call was stored between the two steps.
    intro gone
    have now : packets w p = none := by
      change (StoreProof.storeView w.packets p).map _ = _
      rw [StoreProof.storeView_eq, gone]; rfl
    by_cases new : p = reply.id.val
    · -- The answer's id is new, so nothing with it was stored before the call.
      refine was ?_
      have other : packets w p = packets x p := drop_other T.ends (by rw [new]; exact differs)
      rw [← StoreProof.storeView_eq]; exact Option.map_eq_none_iff.mp (other.symm.trans now)
    · refine stored ?_
      have := congrFun R.stock p
      rw [StoreSpec.Map.put, ite_eq_right new] at this
      have this : packets y p = none := this.trans now
      rw [← StoreProof.storeView_eq]; exact Option.map_eq_none_iff.mp this
  · rw [row]; exact grows
  · rw [row]; exact port.2.1
  · rw [row]; exact port.2.2.1
  · rw [cursor, port.2.2.2]

/-- **What a receiver does with the HPCC records of its host.** Without `hops` it does not
    touch them. Else it takes the record of the arriving packet `p`, and the answer, if there is
    one, gets the hops of that record. -/
def Moves (old new : Option image.HostPfcState) (p : Nat) (answer : Option Nat) : Option Hops → Prop
  | none => new = old
  | some hops => (∀ q ∈ answer, recordIn (recordsOf new) q = some hops) ∧
      ∀ q, q ≠ p → answer ≠ some q → recordIn (recordsOf new) q = recordIn (recordsOf old) q

/-- What travels with the queued packets, when the packets `new` join with `item`. -/
def moved {T : Type} (records : Nat → Option T) (new : List Nat) : Option T → Nat → Option T
  | none => records
  | some item => fun q => if q ∈ new then some item else records q

/-- A receiver may attach a row to its reply. The TCP and Falcon
    tables use the same operation on disjoint rows. -/
def AddsReply (old new : ReplyTable) (answer : Option Nat) : Option image.SackReply → Prop
  | none => new = old
  | some blocks => (∀ q ∈ answer, replyIn new q = some blocks) ∧
      ∀ q, answer ≠ some q → replyIn new q = replyIn old q

abbrev Attaches (old new : image.TcpReceivers) :=
  AddsReply (optionsOf old) (optionsOf new)

theorem AddsReply.away {old new : ReplyTable} {answer : Option Nat} {blocks : Option image.SackReply}
    (row : AddsReply old new answer blocks) (p : Nat) (other : answer ≠ some p) :
    replyIn new p = replyIn old p := by
  cases blocks with
  | none => exact congrArg (replyIn · p) (show new = old from row)
  | some _ => exact row.2 p other

/-- The queue after the call shows what the new packet brought. -/
private theorem joined {T : Type} {f g : Nat → Option T} {old new : List Nat} {answer : Option Nat} {item : Option T}
    (queue : ∀ p, p ∈ new ↔ p ∈ old ∨ answer = some p) (blank : ∀ p, answer = some p → f p = none)
    (kept : item = none → ∀ p, g p = f p)
    (put : ∀ w, item = some w → (∀ q ∈ answer, g q = some w) ∧ ∀ q ∈ old, answer ≠ some q → g q = f q) (p : Nat) :
    (if p ∈ new then g p else none) = moved (fun p => if p ∈ old then f p else none) answer.toList item p := by
  have mine : p ∈ answer.toList ↔ answer = some p := by simp
  by_cases waits : p ∈ old
  · rw [ite_eq_left ((queue p).mpr (.inl waits))]
    cases item with
    | none => exact (kept rfl p).trans (ite_eq_left waits).symm
    | some w =>
      change _ = ite _ _ (ite _ _ _)
      by_cases is : answer = some p
      · rw [ite_eq_left (mine.mpr is)]; exact (put w rfl).1 p is
      · rw [ite_eq_right fun h => is (mine.mp h), ite_eq_left waits]; exact (put w rfl).2 p waits is
  · by_cases is : answer = some p
    · rw [ite_eq_left ((queue p).mpr (.inr is))]
      cases item with
      | none => exact ((kept rfl p).trans (blank p is)).trans (ite_eq_right waits).symm
      | some w => exact ((put w rfl).1 p is).trans (ite_eq_left (mine.mpr is)).symm
    · rw [ite_eq_right fun h => ((queue p).mp h).elim waits is]
      cases item with
      | none => exact (ite_eq_right waits).symm
      | some w =>
        change _ = ite _ _ (ite _ _ _)
        rw [ite_eq_right fun h => is (mine.mp h), ite_eq_right waits]

/-- **The records of the queue after the call.** The answer, if there is one, joined it. -/
theorem Moves.queued {old new : List Nat} {was now : Option image.HostPfcState} {arrived : Nat} {answer : Option Nat}
    {hops : Option Hops} (pfc : Moves was now arrived answer hops) (queue : ∀ p, p ∈ new ↔ p ∈ old ∨ answer = some p)
    (away : arrived ∉ old) (blank : ∀ p, answer = some p → recordIn (recordsOf was) p = none) :
    DispatchProof.SwitchArm.shown new (recordsOf now) =
      moved (DispatchProof.SwitchArm.shown old (recordsOf was)) answer.toList hops := by
  funext p
  refine joined (f := recordIn (recordsOf was)) (g := recordIn (recordsOf now)) queue blank (fun is p => ?_) (fun w is => ?_) p
  · subst is; rw [show now = was from pfc]
  · subst is; exact ⟨pfc.1, fun q waits other => pfc.2 q (fun eq => away (eq ▸ waits)) other⟩

/-- **The reply rows of the queue after the call.** -/
theorem AddsReply.queued {old new : List Nat} {was now : ReplyTable} {answer : Option Nat} {blocks : Option image.SackReply}
    (tcp : AddsReply was now answer blocks) (queue : ∀ p, p ∈ new ↔ p ∈ old ∨ answer = some p)
    (blank : ∀ p, answer = some p → replyIn was p = none) :
    visible new now = moved (visible old was) answer.toList blocks := by
  funext p
  refine joined (f := replyIn was) (g := replyIn now) queue blank (fun is p => ?_) (fun w is => ?_) p
  · subst is; rw [show now = was from tcp]
  · subst is; exact ⟨tcp.1, fun q _ other => tcp.2 q other⟩

/-- Only the record of the arriving packet and that of the answer change, at this host. -/
theorem Moves.held {x y : Rust} {slot : Nat} {s s' : image.HostState} {m : NodeDescriptor} {p arrived : Nat}
    {answer : Option Nat} {hops : Option Hops} {blocks : Option image.SackReply} (pfc : Moves s.pfc s'.pfc arrived answer hops)
    (tcp : Attaches s.tcp_receivers s'.tcp_receivers answer blocks)
    {bitmap : Option image.SackReply} (falcon : AddsReply (bitmapsOf s.swift_receivers) (bitmapsOf s'.swift_receivers) answer bitmap)
    (host : (states x.hosts)[slot]? = some s) (hosts : states y.hosts = (states x.hosts).set slot s')
    (switches : y.switch_states = x.switch_states) :
    HostArm.held y m p = HostArm.held x m p ∨
      (m.kind = .host ∧ m.stateSlot = slot ∧ (arrived = p ∨ answer = some p)) := by
  by_cases here : m.kind = .host ∧ m.stateSlot = slot ∧ (arrived = p ∨ answer = some p)
  · exact .inr here
  · refine .inl (held_host host hosts switches (fun kind' at' => ?_)
      (fun kind' at' => tcp.away p fun eq => here ⟨kind', at', .inr eq⟩)
      (fun kind' at' => falcon.away p fun eq => here ⟨kind', at', .inr eq⟩))
    cases hops with
    | none => exact congrArg (fun link => recordIn (recordsOf link) p) (show s'.pfc = s.pfc from pfc)
    | some hops =>
      exact pfc.2 p (fun eq => here ⟨kind', at', .inl eq.symm⟩) fun eq => here ⟨kind', at', .inr eq⟩

/-- **The plan of a receiver.** `state'` is the host's new private state, `wake` its new
    ready bit and `out` the answer that it queues. With `echoes` the answer carries the CE bit,
    and with `hops` it carries this HPCC record. `mark` is the new stage index of the host, if
    the call changed it. With `blocks` the answer carries these SACK blocks. -/
def settles (input : RoleState (family (Role Kept)) .host) (a : Raw) (state' : image.HostState) (wake : Bool)
    (out : Option (image.PacketDescriptor × Bool)) (echoes : Bool := false) (hops : Option Hops := none)
    (mark : Option stage_index.HostStageSlot := none) (ends : Option scalar.ArrivalDisposition := none)
    (blocks bitmap : Option image.SackReply := none) : Plan Kept :=
  let p := input.privateState
  let l := line a.key.time_ns (input.serviceQueue, p.waiting) (out.map (·.1)).toList
  let new := (out.map (·.1)).toList.map (·.id.val)
  { rest := { p.rest with
      state := state', index := reindex p.rest.index mark
      records := moved p.rest.records new hops
      options := moved p.rest.options new blocks
      bitmaps := moved p.rest.bitmaps new bitmap }
    wake := wake, waiting := l.2
    join := ⟨false, new, [], if echoes then new else [], l.1⟩, ops := wakes a out, ends := ends }

/-- The wake of an answer names a packet of the queue. -/
theorem Answering.named {x y : Rust} {slot : Nat} {a : Raw} {s s' : image.HostState} {out : Option (image.PacketDescriptor × Bool)}
    {mark : Option stage_index.HostStageSlot} {later : List image.PacketDescriptor}
    (F : Answering x y slot a s s' (out.map (·.1)) (wakes a out) mark later) (image' : SimulationImage (family (Role Kept))) :
    ∀ o ∈ wakes a out, o.kind = .TxReady →
      o.payload.val ∈ s'.queue.contents.map (·.val) ∨ (image'.packetIdentity o.payload.val).kind ≠ .data := by
  intro o inside _
  unfold wakes at inside
  split at inside
  · rename_i r
    obtain rfl := List.mem_singleton.mp inside
    refine .inl (List.mem_map.mpr ⟨r.id, ?_, rfl⟩)
    rw [show s'.queue.contents = SourceTick.placed _ r a.key.time_ns s.queue.contents from F.queue]
    exact (List.perm_insertIdx _ _ (SourceTick.place_le ..)).mem_iff.mpr (.head _)
  · cases inside

/-- **What the image says of the answers of a run.** A feedback packet starts at the declared
    target of its flow. -/
structure Returns (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (identity : Nat → Option SwitchArm.Facts) (course : Course) : Prop where
  nodes : net.nodes.val.length = image.nodes.length
  small : ∀ m ∈ image.nodes, m.id < image.nodes.length
  starts : ∀ {q u f}, identity q = some u → u.kind = .feedback → flowOf net u.flow = some f →
    f.target.val ∈ course q

/-- A packet that is not feedback releases no timer. -/
theorem data_effect {image : SimulationImage (family (Role Kept))} {n : NodeDescriptor} {e : Event}
    {input : RoleState (family (Role Kept)) n.kind} {r : TransitionResult (family (Role Kept)) n.kind}
    (other : (image.packetIdentity e.payload).kind ≠ .feedback) (silent : r.supersededTimer = none) :
    FeedbackTimerEffect image n e input r := by
  unfold FeedbackTimerEffect
  dsimp only
  rw [ite_eq_right (fun both => other both.2.2)]
  exact silent

/-- The wake of an idle transmitter, as a row of the log. -/
theorem woken {a : Raw} {id : event.PayloadId} {seq last : U64} {before out : Children}
    (run : scalar.switch.ChildEmission.emit ⟨a.target, .TxReady, id, a.key.time_ns⟩ a.target seq a before =
      ok (.Ok (), last, out)) :
    ∃ row : Recorded, row.wire = ⟨⟨a.key.time_ns.val, eventPhase .txReady, a.target.val, seq.val⟩, a.target.val, .txReady,
        id.val, false⟩ ∧ row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .TxReady ∧
      last.val = seq.val + 1 ∧ EventProof.Wrote a row.event seq before last out := by
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl run
  refine ⟨⟨⟨⟨a.key.time_ns, phase, a.target, seq⟩, a.target, .TxReady, id⟩, none, false⟩, ?_, rfl, rfl, rfl,
    (wrote_spec wrote).2.1, wrote⟩
  simp only [Recorded.wire, EventProof.wire, EventProof.key]
  rw [named]; rfl

/-- The events that the shipped code sends for the answer. -/
def Sends (a : Raw) (seq last : U64) (blank children : Children) : Option (image.PacketDescriptor × Bool) → Prop
  | some (r, true) => scalar.switch.ChildEmission.emit ⟨a.target, .TxReady, r.id, a.key.time_ns⟩ a.target seq a blank =
      ok (.Ok (), last, children)
  | _ => children = blank

/-- The wake of the answer, if there is one, is all that the call sends. -/
theorem rows_of {a : Raw} {seq last : U64} {blank children : Children} {out : Option (image.PacketDescriptor × Bool)}
    (cursor : last.val = seq.val + (wakes a out).length)
    (sends : Sends a seq last blank children out) :
    ∃ rows, Batch a seq blank rows last children ∧ rows.map Recorded.wire = emits a seq.val (wakes a out) ∧
      ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .TxReady := by
  have silent : wakes a out = [] → children = blank → ∃ rows, Batch a seq blank rows last children ∧
      rows.map Recorded.wire = emits a seq.val (wakes a out) ∧
        ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .TxReady := by
    intro none' eq
    obtain rfl : last = seq := UScalar.eq_of_val_eq (by simpa [none'] using cursor)
    exact ⟨[], eq ▸ .nil .., by rw [none']; rfl, by simp⟩
  cases out with
  | none => exact silent rfl sends
  | some p =>
    obtain ⟨r, ready⟩ := p
    cases ready with
    | false => exact silent rfl sends
    | true =>
      obtain ⟨row, wire, target, plain, ready, _, wrote⟩ := woken sends
      exact ⟨[row], .cons wrote (.nil ..), by simp [emits, wakes, wire, kind], by simp [target, plain, ready]⟩

/-- **An id from the counter of a host was never issued before.** -/
theorem new_id {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {p : Nat} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (home : p % image.nodes.length = m.id)
    (low : s.next_payload_seq.val ≤ p / image.nodes.length) : ¬Below image (counters payloads) before p := by
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  intro below
  have less := below _ declared home.symm
  have arena := sync.arena _ declared
  change ((hosts sentBits x).map (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)))[slot]? = _ at arena
  have here : (hosts sentBits x)[slot]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s) := by
    unfold hosts
    rw [List.getElem?_mapIdx, show (states x.hosts)[slot]? = some s from host]; rfl
  have arena := (congrArg (Option.map _) here).symm.trans ((List.getElem?_map ..).symm.trans arena)
  rw [← Option.some.inj arena] at less
  exact absurd less (Nat.not_lt.mpr low)

/-- **What the shipped code tells of an answer.** -/
structure Made (x : Rust) (a : Raw) (packet : RustTime.image.PacketDescriptor) (s s' : RustTime.image.HostState)
    (r : RustTime.image.PacketDescriptor) (echoes : Bool := false) : Prop where
  id : r.id.val = idOf x.image.nodes.val.length a.target.val s.next_payload_seq.val
  counter : s'.next_payload_seq.val = s.next_payload_seq.val + 1
  mark : r.ecn_marked = (echoes && packet.ecn_marked)
  kind : kindOf r.kind = .feedback
  flow : r.flow = packet.flow

/-- The id of an answer was never issued before. -/
theorem Made.unissued {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {net : RustTime.image.SimulationImage} {identity : Nat → Option SwitchArm.Facts} {x : Rust}
    {before : MachineState (family (Role Kept))} {m : NodeDescriptor} {a : Raw} {packet r : RustTime.image.PacketDescriptor}
    {s s' : RustTime.image.HostState} {echoes : Bool} (M : Made x a packet s s' r echoes) (returns : Returns image net identity course)
    (same : net = x.image) (declared : m ∈ image.nodes) (kindM : m.kind = .host) (owner : m.id = a.target.val)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) : ¬Below image (counters payloads) before r.id.val := by
  have lengths : x.image.nodes.val.length = image.nodes.length := same ▸ returns.nodes
  have low : a.target.val < image.nodes.length := owner ▸ returns.small _ declared
  refine new_id declared kindM sync host ?_ ?_
  · rw [M.id, lengths, idOf_mod low, owner]
  · rw [M.id, lengths, idOf_div low]

section
variable {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **What the run says of the call of a receiver.** `F` is the call up to its answer: it took `x`
    to `x1`. `close` is the rest of the proof: it takes each fact that a step needs
    (`answering`), and the plan is `settles`. `sized` is the size condition on the
    answer (`AnswerFits.lean`). -/
theorem received_ops {G : Prop} {ops : List scalar.ChildEmission}
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (owned : ExactStateOwnership image)
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children : Children} {s s' : RustTime.image.HostState} {out : Option (RustTime.image.PacketDescriptor × Bool)}
    {packet : RustTime.image.PacketDescriptor} {f : RustTime.image.FlowDescriptor} {echoes : Bool} {hops : Option Hops} {blocks : Option RustTime.image.SackReply}
    {mark : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x x1 n.state_slot.val a s s' (out.map (·.1)) ops mark)
    (stays : ∀ r ∈ out.map (·.1), packets shown r.id.val = packets x1 r.id.val)
    (target : flowOf x.image packet.flow = some f) (here : a.target = f.target)
    (hears : Reception net s s') (pfc : Moves s.pfc s'.pfc a.payload.val (out.map (·.1.id.val)) hops)
    (tcp : Attaches s.tcp_receivers s'.tcp_receivers (out.map (·.1.id.val)) blocks)
    {bitmap : Option RustTime.image.SackReply}
    (falcon : AddsReply (bitmapsOf s.swift_receivers) (bitmapsOf s'.swift_receivers) (out.map (·.1.id.val)) bitmap)
    (made : ∀ r ∈ out, Made x a packet s s' r.1 echoes) (sized : ∀ r ∈ out, fits (factsOf r.1))
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val)
    (finds : tableAt (reindexed x.hosts n.state_slot.val mark) n.state_slot.val = tableAt (indices x.hosts) n.state_slot.val)
    (views : Agreeing (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest)
    (close : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
        (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest →
      (∀ r ∈ out.map (·.1), r.id.val % image.nodes.length = a.target.val ∧
        s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
        r.id.val / image.nodes.length < s'.next_payload_seq.val) →
      (∀ r ∈ out.map (·.1), r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧ fits (factsOf r) ∧
        a.target.val ∈ course r.id.val) →
      (echoes = true → ∀ r ∈ out.map (·.1), (image.packetIdentity a.payload.val).kind = .data ∧
        (image.packetIdentity r.id.val).kind = .feedback ∧
        (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow) →
      (∀ m ∈ image.nodes, ∀ p, HostArm.held x1 m p = HostArm.held x m p ∨
        m = descriptor n ∧ (p ∈ s'.queue.contents.map (·.val) ++
          (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p)) →
      (let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
        let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s'
        let l := queueAfter (sentBits := sentBits) x n.state_slot.val a s (out.map (·.1))
        let new := (out.map (·.1)).toList.map (·.id.val)
        ({ rest := N.rest, wake := N.wake, waiting := l.2
           join := ⟨false, new, [], if echoes then new else [], l.1⟩, ops := ops, ends := ends } : Plan Kept) =
          { settles (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a (erase s')
            s'.tx_ready_pending out echoes hops mark ends blocks bitmap with ops := ops }) → G) : G := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      arm a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have still := run.still there
  have kindN : (descriptor n).kind = .host := by rw [shape] at role; exact (Prod.mk.inj role).1.symm
  have lengths : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact returns.nodes
  have low : a.target.val < image.nodes.length := owner ▸ returns.small _ mem
  have minted : ∀ r ∈ out.map (·.1), r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s'.next_payload_seq.val := by
    intro r is
    obtain ⟨q, isOut, rfl⟩ := Option.map_eq_some_iff.mp is
    have M := made q isOut
    rw [M.id, lengths, idOf_mod low, idOf_div low, M.counter]
    exact ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  have unissued : ∀ r ∈ out.map (·.1), ¬Below image (counters payloads) before r.id.val := fun r is =>
    new_id mem kindN sync F.host ((minted r is).1.trans owner.symm) (minted r is).2.1
  have entry : ∀ r ∈ out.map (·.1), packets shown r.id.val = some ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
    intro r is
    rw [stays r is]
    obtain ⟨m, _, _, enters⟩ := F.stock
    rw [show out.map (·.1) = some r from is] at enters
    rw [enters.2, added_other (by simp), StoreSpec.Map.put, ite_eq_left rfl]
  have queue : ∀ p, p ∈ s'.queue.contents.map (·.val) ↔
      p ∈ s.queue.contents.map (·.val) ∨ ∃ r ∈ out.map (·.1), r.id.val = p := by
    intro p
    have lined := F.queue
    cases is : out.map (·.1) with
    | none =>
      rw [is] at lined
      rw [show s'.queue.contents = s.queue.contents from lined]; simp
    | some r =>
      rw [is] at lined
      have perm : s'.queue.contents.Perm (r.id :: s.queue.contents) :=
        lined ▸ List.perm_insertIdx _ _ (SourceTick.place_le ..)
      rw [(perm.map (·.val)).mem_iff]
      simp [or_comm, eq_comm]
  have blank' : ∀ r ∈ out.map (·.1), recordIn (recordsOf s.pfc) r.id.val = none ∧ replyIn (optionsOf s.tcp_receivers) r.id.val = none ∧
      replyIn (bitmapsOf s.swift_receivers) r.id.val = none := by
    intro r is
    have none' := run.blank there _ (unissued r is) _ mem
    change HostArm.held x (descriptor n) r.id.val = SideRecords.empty at none'
    unfold HostArm.held at none'
    rw [kindN] at none'
    dsimp only at none'
    rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s from F.host] at none'
    simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
  have away := not_waiting mem kindN sync F.host live.1 (by rw [shape] at role; exact (Prod.mk.inj role).2.symm)
  let new := (out.map (·.1)).toList.map (·.id.val)
  have mine : ∀ {p}, p ∈ new ↔ ∃ r ∈ out.map (·.1), r.id.val = p := by
    intro p; cases out <;> simp [new, eq_comm]
  have answers : ∀ {p}, out.map (·.1.id.val) = some p ↔ ∃ r ∈ out.map (·.1), r.id.val = p := by
    intro p; cases out <;> simp
  -- A new id has no HPCC record before the call, so the records of the queue stay.
  have records : DispatchProof.SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      moved (DispatchProof.SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc)) new hops := by
    rw [show new = (out.map (·.1.id.val)).toList by cases out <;> rfl]
    refine pfc.queued (fun p => (queue p).trans (or_congr Iff.rfl answers.symm)) away fun p is => ?_
    obtain ⟨r, isR, rfl⟩ := answers.mp is
    exact (blank' r isR).1
  have options : visible (s'.queue.contents.map (·.val)) (optionsOf s'.tcp_receivers) =
      moved (visible (s.queue.contents.map (·.val)) (optionsOf s.tcp_receivers)) new blocks := by
    rw [show new = (out.map (·.1.id.val)).toList by cases out <;> rfl]
    refine tcp.queued (fun p => (queue p).trans (or_congr Iff.rfl answers.symm)) fun p is => ?_
    obtain ⟨r, isR, rfl⟩ := answers.mp is
    exact (blank' r isR).2.1
  have bitmaps : visible (s'.queue.contents.map (·.val)) (bitmapsOf s'.swift_receivers) =
      moved (visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers)) new bitmap := by
    rw [show new = (out.map (·.1.id.val)).toList by cases out <;> rfl]
    refine falcon.queued (fun p => (queue p).trans (or_congr Iff.rfl answers.symm)) fun p is => ?_
    obtain ⟨r, isR, rfl⟩ := answers.mp is
    exact (blank' r isR).2.2
  have rest : (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with
        state := erase s'
        index := reindex (indices x.hosts)[n.state_slot.val]? mark
        records := moved (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest.records new hops
        options := moved (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest.options new blocks
        bitmaps := moved (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest.bitmaps new bitmap } := by
    simp only [row, records, options, bitmaps, hears.senders, reindexed_at]
  refine close (Reception.renewed (still.image.symm ▸ hears) finds views) minted ?_ ?_ (fun m declared p => ?_) ?_
  · intro r is
    obtain ⟨q, isOut, rfl⟩ := Option.map_eq_some_iff.mp is
    have M := made q isOut
    have now : (reads (H := Kept) SPRAY net fits payloads).identity shown q.1.id.val = some (factsOf q.1) :=
      identity_whole (entry q.1 is) fun is => absurd (is.symm.trans M.kind) (by decide)
    have fit := sized q isOut
    have identity := run.made there called _ _ now (unissued q.1 is) fit
    refine ⟨?_, M.kind, fit, ?_⟩
    · rw [M.mark]
      cases echoes with
      | false => simp
      | true => simp [(echo rfl).1]
    rw [here]
    exact returns.starts identity M.kind (by
      change flowOf net q.1.flow = _
      rw [M.flow, ← still.image]; exact target)
  · intro on r is
    obtain ⟨q, isOut, rfl⟩ := Option.map_eq_some_iff.mp is
    have M := made q isOut
    have now : (reads (H := Kept) SPRAY net fits payloads).identity shown q.1.id.val = some (factsOf q.1) :=
      identity_whole (entry q.1 is) fun is => absurd (is.symm.trans M.kind) (by decide)
    have identity := listed.packet (run.made there called _ _ now (unissued q.1 is) (sized q isOut))
    obtain ⟨_, data, flow⟩ := echo on
    refine ⟨data, ?_, ?_⟩
    · rw [identity]; exact M.kind
    · rw [identity, flow, ← M.flow]; rfl
  · rcases pfc.held tcp falcon F.host F.hosts F.switches.1 (m := m) (p := p) with same | ⟨kindM, slot, came | joins⟩
    · exact .inl same
    · exact .inr ⟨private_slot owned declared mem (kindM.trans kindN.symm) slot,
        .inr ⟨.inl (by rw [shape] at role; exact (Prod.mk.inj role).2.symm), came⟩⟩
    · exact .inr ⟨private_slot owned declared mem (kindM.trans kindN.symm) slot,
        .inl (List.mem_append_left _ ((queue p).mpr (.inr (answers.mp joins))))⟩
  · change ({ rest := (row sentBits _ _ _ _ s').rest, ends := ends, .. } : Plan Kept) = _
    rw [show (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest = _ from rest]
    rfl

/-- A receiver with no timer emits only the wake for its answer. -/
theorem receiving {G : Prop}
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (owned : ExactStateOwnership image)
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {s s' : RustTime.image.HostState} {out : Option (RustTime.image.PacketDescriptor × Bool)}
    {packet : RustTime.image.PacketDescriptor} {f : RustTime.image.FlowDescriptor} {echoes : Bool} {hops : Option Hops} {blocks : Option RustTime.image.SackReply}
    {mark : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x x1 n.state_slot.val a s s' (out.map (·.1)) (wakes a out) mark)
    (stays : ∀ r ∈ out.map (·.1), packets shown r.id.val = packets x1 r.id.val)
    (sends : Sends a s.next_origin_seq s'.next_origin_seq blank mid out)
    (target : flowOf x.image packet.flow = some f) (here : a.target = f.target)
    (hears : Reception net s s') (pfc : Moves s.pfc s'.pfc a.payload.val (out.map (·.1.id.val)) hops)
    (tcp : Attaches s.tcp_receivers s'.tcp_receivers (out.map (·.1.id.val)) blocks)
    {bitmap : Option RustTime.image.SackReply}
    (falcon : AddsReply (bitmapsOf s.swift_receivers) (bitmapsOf s'.swift_receivers) (out.map (·.1.id.val)) bitmap)
    (made : ∀ r ∈ out, Made x a packet s s' r.1 echoes) (sized : ∀ r ∈ out, fits (factsOf r.1))
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val)
    (finds : tableAt (reindexed x.hosts n.state_slot.val mark) n.state_slot.val = tableAt (indices x.hosts) n.state_slot.val)
    (views : Agreeing (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest)
    (close : ∀ rows, Batch a s.next_origin_seq blank rows s'.next_origin_seq mid →
      rows.map Recorded.wire = emits a s.next_origin_seq.val (wakes a out) →
      (∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .TxReady) →
      Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
        (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest →
      (∀ r ∈ out.map (·.1), r.id.val % image.nodes.length = a.target.val ∧
        s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
        r.id.val / image.nodes.length < s'.next_payload_seq.val) →
      (∀ r ∈ out.map (·.1), r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧ fits (factsOf r) ∧
        a.target.val ∈ course r.id.val) →
      (echoes = true → ∀ r ∈ out.map (·.1), (image.packetIdentity a.payload.val).kind = .data ∧
        (image.packetIdentity r.id.val).kind = .feedback ∧
        (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow) →
      (∀ m ∈ image.nodes, ∀ p, HostArm.held x1 m p = HostArm.held x m p ∨
        m = descriptor n ∧ (p ∈ s'.queue.contents.map (·.val) ++
          (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p)) →
      (let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
        let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s'
        let l := queueAfter (sentBits := sentBits) x n.state_slot.val a s (out.map (·.1))
        let new := (out.map (·.1)).toList.map (·.id.val)
        ({ rest := N.rest, wake := N.wake, waiting := l.2
           join := ⟨false, new, [], if echoes then new else [], l.1⟩, ops := wakes a out, ends := ends } : Plan Kept) =
          settles (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a (erase s')
            s'.tx_ready_pending out echoes hops mark ends blocks bitmap) → G) : G := by
  obtain ⟨rows, batch, wires, rings⟩ := rows_of F.cursor sends
  exact received_ops (SPRAY := SPRAY) (mark := mark) (ends := ends) (hops := hops) (blocks := blocks)
    (out := out) (bitmap := bitmap) listed returns run owned sync wf live mem owner shape role ran F stays
    target here hears pfc tcp falcon made sized echo finds views (close rows batch wires rings)

/-- **The run-level half of a receiver.** `F` is what the shipped code did. `sized` is the
    size condition on the answer (`AnswerFits.lean`). -/
theorem replying
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {out : Option (RustTime.image.PacketDescriptor × Bool)}
    {packet : RustTime.image.PacketDescriptor} {f : RustTime.image.FlowDescriptor} {echoes : Bool} {hops : Option Hops} {blocks : Option RustTime.image.SackReply}
    {mark : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x shown n.state_slot.val a s s' (out.map (·.1)) (wakes a out) mark) (empty : blank.val = [])
    (sends : Sends a s.next_origin_seq s'.next_origin_seq blank children out)
    (other : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (target : flowOf x.image packet.flow = some f) (here : a.target = f.target)
    (hears : Reception net s s') (pfc : Moves s.pfc s'.pfc a.payload.val (out.map (·.1.id.val)) hops)
    (tcp : Attaches s.tcp_receivers s'.tcp_receivers (out.map (·.1.id.val)) blocks)
    (bits : bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers)
    (timers : shown.superseded_timers = x.superseded_timers) (made : ∀ r ∈ out, Made x a packet s s' r.1 echoes)
    (paths : ∀ r ∈ out.map (·.1), HasPath SPRAY x shown r)
    (sized : ∀ r ∈ out, fits (factsOf r.1))
    (does :
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
      replies .host input a (settles input a (erase s') s'.tx_ready_pending out echoes hops mark ends blocks) none)
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val := by simp)
    (finds : tableAt (reindexed x.hosts n.state_slot.val mark) n.state_slot.val = tableAt (indices x.hosts) n.state_slot.val := by rfl)
    (views : Agreeing (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest := by exact .still rfl rfl)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (logged : Logged x shown a ends (out.map (·.1)).toList) (silent : ends = some .Trimmed → echoes = false := by simp) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  refine receiving (SPRAY := SPRAY) (ends := ends) listed returns run owned sync wf live mem owner shape role ran F (fun _ _ => rfl) sends
    target here hears pfc tcp (bitmap := none) bits made sized echo finds views fun rows batch wires rings renewed minted sound echo' records plan => ?_
  exact answering (SPRAY := SPRAY) (later := []) (reply := out.map (·.1)) (ops := wakes a out) (echoes := echoes) (rows := rows)
    (req := none) (timer := none) owned ids distinct listed run given buf held rest' sync wf live mem owner shape role ran F empty
    batch wires (fun row inside => ⟨(rings row inside).1, (rings row inside).2.1, .inl (rings row inside).2.2⟩)
    renewed trivial (by rw [timers]; simp) (fun silent _ => data_effect other silent) minted paths sound echo' records
    (by intro R N l new; exact Eq.mpr (congrArg (fun plan => replies .host _ a plan none) plan) does) (logged := logged)
    (now := wakes_due) (names := F.named image) (trimmed := trimmed) (silent := silent)

/-- **The call of a receiver that answers.** The packet ended in `w`, and `send_reply` queued
    the answer. -/
theorem sent_answer {S : Bool} (returns : Returns image net fix.identity course) {x : Rust} (same' : net = x.image)
    {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {w y : Rust} {mid blank : Children} {s s₁ : RustTime.image.HostState} {packet reply : RustTime.image.PacketDescriptor}
    {ready echoes : Bool} {echoed : Option U32} {mark : Option stage_index.HostStageSlot}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (flying : (project fix.marks a) ∈ before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val) (kindN : (descriptor n).kind = .host)
    (own : n.id = a.target) (call : a.kind = .RemoteArrival) (whole : x.local_node = none)
    (T : Taken x w n.state_slot.val packet s s₁ mark)
    (sent : scalar.host.TransitionState.send_reply S w n a reply echoed ready blank = ok (.Ok (), y, mid))
    (named : packet.id = a.payload) (M : Made x a packet s s₁ reply echoes)
    (back : S = true ∧ echoed ≠ none → Echoes x a.payload reply)
    (port : s₁.queue = s.queue ∧ s₁.in_service = s.in_service ∧ s₁.departed_packets = s.departed_packets ∧
      s₁.next_origin_seq = s.next_origin_seq) :
    ∃ s', s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } ∧
      Answering x y n.state_slot.val a s s' (some reply) (wakes a (some (reply, ready))) mark ∧
      Sends a s.next_origin_seq s'.next_origin_seq blank mid (some (reply, ready)) ∧
      y.superseded_timers = x.superseded_timers := by
  obtain ⟨s2, s', R, _, sends⟩ := replied (T.whole.trans whole) T.store sent
  have start : s2.next_origin_seq = s.next_origin_seq := by
    have at' : (states w.hosts)[n.state_slot.val]? = some s₁ := by
      rw [T.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp T.host).1]
    rw [Option.some.inj (R.host.symm.trans at'), port.2.2.2]
  rw [own, start] at sends
  have cursor : s'.next_origin_seq.val = s2.next_origin_seq.val + (wakes a (some (reply, ready))).length := by
    rw [start]
    cases ready with
    | false => simp only [Bool.false_eq_true, ite_false] at sends; rw [sends.1]; rfl
    | true =>
      simp only [ite_true] at sends
      obtain ⟨_, _, _, _, _, more, _⟩ := woken sends
      rw [more]; rfl
  have differs : reply.id.val ≠ packet.id.val := fun eq =>
    M.unissued returns same' mem kindN owner
      sync T.host (by
        rw [eq, named]
        exact sync.valid.2.2.2.2.2.2.2.1.flying _ flying (.inl (by change kind a.kind = _; rw [call]; rfl)))
  obtain ⟨rfl, F⟩ := T.answers R back whole named differs (Nat.le_of_lt (by rw [M.counter]; exact Nat.lt_succ_self _)) port cursor
  refine ⟨s', R.row, F, ?_, R.aside.2.2.2.2.2.2.1.trans T.timers⟩
  cases ready with
  | false => exact sends.2
  | true => exact sends

/-- **A receiver that answers**: the packet ended in `w`, and `send_reply` queued the answer. -/
theorem answered {S : Bool}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x w shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s₁ : RustTime.image.HostState} {packet reply : RustTime.image.PacketDescriptor}
    {ready echoes : Bool} {hops : Option Hops} {blocks : Option RustTime.image.SackReply} {echoed : Option U32} {f : RustTime.image.FlowDescriptor}
    {mark : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (own : n.id = a.target) (call : a.kind = .RemoteArrival) (whole : x.local_node = none)
    (T : Taken x w n.state_slot.val packet s s₁ mark)
    (sent : scalar.host.TransitionState.send_reply S w n a reply echoed ready blank = ok (.Ok (), shown, children))
    (empty : blank.val = []) (other : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (target : flowOf x.image packet.flow = some f) (here : n.id = f.target) (named : packet.id = a.payload)
    (M : Made x a packet s s₁ reply echoes)
    (back : S = true ∧ echoed ≠ none → Echoes x a.payload reply)
    (port : s₁.queue = s.queue ∧ s₁.in_service = s.in_service ∧ s₁.departed_packets = s.departed_packets ∧
      s₁.next_origin_seq = s.next_origin_seq)
    (hears : Reception net s s₁) (pfc : Moves s.pfc s₁.pfc a.payload.val (some reply.id.val) hops)
    (tcp : Attaches s.tcp_receivers s₁.tcp_receivers (some reply.id.val) blocks)
    (bits : bitmapsOf s₁.swift_receivers = bitmapsOf s.swift_receivers)
    (path : HasPath SPRAY x shown reply)
    (sized : fits (factsOf reply))
    (does : ∀ s', s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } →
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
      replies .host input a (settles input a (erase s') s'.tx_ready_pending (some (reply, ready)) echoes hops mark ends blocks) none)
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val := by simp)
    (finds : tableAt (reindexed x.hosts n.state_slot.val mark) n.state_slot.val = tableAt (indices x.hosts) n.state_slot.val := by rfl)
    (views : Agreeing (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s₁).rest := by exact .still rfl rfl)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (logged : Logged x shown a ends [reply]) (silent : ends = some .Trimmed → echoes = false := by simp) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨s', row, F, sends, timers⟩ := sent_answer returns (run.still there).image.symm sync live.1 mem owner
    (by rw [shape] at role; exact (Prod.mk.inj role).1.symm) own call whole T sent named M back port
  exact replying (SPRAY := SPRAY) (out := some (reply, ready)) (s' := s') owned ids distinct listed returns run given buf
    held rest' sync wf live mem owner shape role ran F empty sends other target (own ▸ here)
    (by rw [row]; exact ⟨hears.1, hears.2, hears.3, hears.4, hears.5, hears.6, hears.7⟩) (by rw [row]; exact pfc) (by rw [row]; exact tcp) (by rw [row]; exact bits) timers
    (fun r is => by cases is; exact ⟨M.id, by rw [row]; exact M.counter, M.mark, M.kind, M.flow⟩) (by simpa using path) (fun r is => by cases is; exact sized) (does s' row) echo finds
    (by rw [row]; exact views) trimmed logged silent

end

end DispatchProof.HostArm
