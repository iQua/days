import Proof.Dispatch.HostState
import Proof.Dispatch.Serve
import Proof.Dispatch.SwitchArm
import Proof.Dispatch.Target
import Proof.Dispatch.Route

/-! # What `host_tx_ready` does to the real state

`Took` states the effect of one successful call at a host port without PFC or
credit, in a run without HPCC and spraying. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

/-! ## The next LP of a packet, read from the image -/

/-- The link of an id, as `TransitionState::link` finds it. -/
def linkOf (net : image.SimulationImage) (id : event.LinkId) : Option image.LinkDescriptor :=
  match (scalar.indexed_lookup
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
      (alloc.vec.Vec.deref net.links) id id).match with
  | .ok (some found) => some found
  | _ => none

def flowOf (net : image.SimulationImage) (id : event.FlowId) : Option image.FlowDescriptor :=
  match (scalar.image_flow net id).match with
  | .ok (.Ok found) => some found
  | _ => none

/-- Whether the packet takes the flow's forward route. -/
def forward (kind : image.PacketKind) : Bool :=
  match (image.PacketKind.is_data kind).match with
  | .ok b => b
  | _ => false

/-- The LP behind `egress` on the packet's route. -/
def onward (net : image.SimulationImage) (packet : image.PacketDescriptor) (egress : event.LinkId) :
    Option U64 :=
  match flowOf net packet.flow with
  | none => none
  | some f =>
    let route := if forward packet.kind then f.route.val else f.reverse_route.val
    let at' := route.idxOf egress
    if at' < route.length then
      match route[at' + 1]? with
      | some next => (linkOf net next).map (·.source)
      | none => some (if forward packet.kind then f.target else f.source)
    else none

/-- The link that a host port feeds, and the LP that a packet reaches over it. -/
def pathOf (net : image.SimulationImage) (egress : event.LinkId) (packet : image.PacketDescriptor) :
    Option (TimeProof.Hop × U64) :=
  match linkOf net egress with
  | none => none
  | some l => (onward net packet l.id).map fun t => (l, t)

theorem link_found {x : Rust} {id : event.LinkId} {found : image.LinkDescriptor}
    (run : scalar.TransitionState.link x id = ok (.Ok found)) : linkOf x.image id = some found := by
  unfold scalar.TransitionState.link at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some d =>
    simp only [core.option.Option.ok_or] at run
    cases same run
    simp only [linkOf, look, Result.match.ok]

theorem flow_found {x : Rust} {id : event.FlowId} {found : image.FlowDescriptor}
    (run : scalar.TransitionState.flow x id = ok (.Ok found)) : flowOf x.image id = some found := by
  unfold scalar.TransitionState.flow at run
  simp only [flowOf, run, Result.match.ok]

theorem forward_of {kind : image.PacketKind} {b : Bool} (run : image.PacketKind.is_data kind = ok b) :
    forward kind = b := by simp only [forward, run, Result.match.ok]

private theorem ids_ne {a b : event.LinkId} {t : Bool}
    (run : core.cmp.PartialEq.ne.trait_default event.LinkId.Insts.CoreCmpPartialEqLinkId a b = ok t) :
    t = decide (a ≠ b) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.LinkId.Insts.CoreCmpPartialEqLinkId.eq] at run
  by_cases h : a = b <;> simp_all

private theorem position_from (left : Nat) : ∀ {route : Slice event.LinkId} {link : event.LinkId}
    {i j : Usize}, left = route.val.length - i.val →
    scalar.link_position_loop route link i = ok j → i.val ≤ route.val.length →
    j.val = i.val + (route.val.drop i.val).idxOf link := by
  induction left with
  | zero =>
    intro route link i j size run fits
    rw [scalar.link_position_loop.eq_def] at run
    have past : ¬ i < Slice.len route := by simp; omega
    simp only [past, if_false] at run
    cases same run
    have : route.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [this]
  | succ left ih =>
    intro route link i j size run fits
    rw [scalar.link_position_loop.eq_def] at run
    have inside : i.val < route.val.length := by omega
    have here : i < Slice.len route := by simpa using inside
    simp only [here, if_true] at run
    obtain ⟨li, read, run⟩ := bound run
    obtain ⟨t, differ, run⟩ := bound run
    have read := DispatchProof.Route.slice_at read
    rw [List.getElem?_eq_getElem inside, Option.some.injEq] at read
    rw [List.drop_eq_getElem_cons inside, read]
    rw [ids_ne differ] at run
    by_cases h : li = link
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false] at run
      cases same run
      simp [h]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true] at run
      obtain ⟨k, step, run⟩ := bound run
      have next := DispatchProof.Route.next_step step
      have rest := ih (by omega) run (by omega)
      rw [List.idxOf_cons_ne _ h, rest, next]; omega

theorem positioned {route : Slice event.LinkId} {link : event.LinkId} {j : Usize}
    (run : scalar.link_position route link = ok j) : j.val = route.val.idxOf link := by
  have := position_from _ rfl (by simpa [scalar.link_position] using run) (Nat.zero_le _)
  simpa using this

theorem next_found {x : Rust} {f : image.FlowDescriptor} {kind : image.PacketKind}
    {route : Slice event.LinkId} {egress : event.LinkId} {t : event.NodeId}
    (run : scalar.TransitionState.next_lp x f kind route egress = ok (.Ok t)) :
    route.val.idxOf egress < route.val.length ∧
      (match route.val[route.val.idxOf egress + 1]? with
        | some next => (linkOf x.image next).map (·.source)
        | none => some (if forward kind then f.target else f.source)) = some t := by
  unfold scalar.TransitionState.next_lp at run
  obtain ⟨j, found, run⟩ := bound run
  have at' := positioned found
  dsimp only at run
  split at run
  · obtain ⟨r, _, run⟩ := bound run
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  rename_i inside
  have inside : j.val < route.val.length := by simpa using inside
  obtain ⟨k, step, run⟩ := bound run
  have next := DispatchProof.Route.next_step step
  rw [← at']
  refine ⟨inside, ?_⟩
  have ending : ∀ {next : Option event.LinkId},
      scalar.TransitionState.route_target x f kind next = ok (.Ok t) →
      (match next with
        | some next => (linkOf x.image next).map (·.source)
        | none => some (if forward kind then f.target else f.source)) = some t := by
    intro next run
    unfold scalar.TransitionState.route_target at run
    cases next with
    | none =>
      obtain ⟨b, data, run⟩ := bound run
      dsimp only
      rw [forward_of data]
      cases b <;> simp at run <;> simp [run]
    | some id =>
      obtain ⟨r, look, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok l =>
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        simp only [link_found look, Option.map_some]
        simpa using run
  split at run
  · rename_i more
    obtain ⟨li, read, run⟩ := bound run
    have read := DispatchProof.Route.slice_at read
    rw [next] at read
    rw [read]; exact ending run
  · rename_i last
    have : route.val[j.val + 1]? = none := List.getElem?_eq_none (by
      have : ¬ k.val < route.val.length := by simpa using last
      omega)
    rw [this]; exact ending run

theorem target_found {x : Rust} {packet : image.PacketDescriptor} {egress : event.LinkId}
    {t : event.NodeId}
    (run : scalar.TransitionState.packet_remote_target_for x packet egress = ok (.Ok t)) :
    onward x.image packet egress = some t := by
  unfold scalar.TransitionState.packet_remote_target_for at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok f =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨b, data, run⟩ := bound run
  simp only [onward, flow_found look, forward_of data]
  cases b with
  | true =>
    obtain ⟨inside, found⟩ := next_found run
    rw [forward_of data] at found
    simp only [if_true, Bool.false_eq_true, if_false, alloc.vec.Vec.deref, Slice.from_val]
      at inside found ⊢
    exact (if_pos inside).trans found
  | false =>
    obtain ⟨inside, found⟩ := next_found run
    rw [forward_of data] at found
    simp only [if_true, Bool.false_eq_true, if_false, alloc.vec.Vec.deref, Slice.from_val]
      at inside found ⊢
    exact (if_pos inside).trans found

/-! ## The packet store -/

/-- A start adds one transmission to the packet's entry and changes nothing else. -/
theorem begun {x y : Rust} {node : event.NodeId} {payload : event.PayloadId}
    {packet : image.PacketDescriptor} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.start_transmission x node payload = ok (.Ok packet, y)) :
    ∃ e, packets x payload.val = some e ∧ packet = e.descriptor ∧ packet.id = payload ∧
      (∃ ps, y = { x with packets := ps }) ∧ StoreProof.StoreInv StoreProof.payloadOf y.packets ∧
      packets y = fun p => if p = payload.val then
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p := by
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  obtain ⟨inv, spec, named⟩ := DispatchProof.Host.start store step
  unfold StoreSpec.start at spec
  cases entry : packets x payload.val with
  | none => simp only [packets] at entry; rw [entry] at spec; simp at spec
  | some e =>
    have entry' := entry
    simp only [packets] at entry'
    rw [entry'] at spec
    dsimp only at spec
    split at spec
    · cases spec
    · obtain ⟨rfl, view⟩ := Prod.mk.inj (Except.ok.inj spec)
      refine ⟨e, rfl, rfl, named, ⟨_, rfl⟩, inv, ?_⟩
      funext p
      simp only [packets, ← view, StoreSpec.Map.put, QueueSpec.Resident.start]

/-- The decoding does not see a transmission count. -/
theorem table_kept {x y : Rust} {payload : Nat} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : packets x payload = some e)
    (table : packets y = fun p => if p = payload then
      some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
      else packets x p) (p : Nat) :
    (packets y p).map resident = (packets x p).map resident := by
  rw [table]
  by_cases h : p = payload
  · subst h; simp [stored, resident]
  · simp [h]

/-! ## The whole call -/

/-- The fields that no host arm of this file writes, and the one host that it does. -/
structure Framed (x y : Rust) (slot : Usize) (s s' : image.HostState) : Prop where
  read : (states x.hosts)[slot.val]? = some s
  states : states y.hosts = (states x.hosts).set slot.val s'
  indices : indices y.hosts = indices x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  switches : y.switch_states = x.switch_states
  bytes : y.switch_queue_bytes = x.switch_queue_bytes
  orders : y.switch_pfc_orders = x.switch_pfc_orders
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image

/-- What a token does at a host port without control. -/
inductive Took (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before out : alloc.vec.Vec event.Event) (slot : Usize) (s s' : image.HostState) : Prop
  | idle (frame : Framed x y slot s s') (free : s.in_service = none) (empty : s.queue.contents = [])
      (left : s'.queue.contents = [])
      (after : s' = { s with queue := s'.queue, in_service := none, tx_ready_pending := false })
      (packets : y.packets = x.packets) (none : out = before)
  | serve {payload : event.PayloadId} {rest : List event.PayloadId}
      {e : StoreSpec.Entry image.PacketDescriptor} {link : image.LinkDescriptor}
      {target : event.NodeId} {arrival departure : U64}
      (frame : Framed x y slot s s') (free : s.in_service = none)
      (head : s.queue.contents = payload :: rest) (left : s'.queue.contents = rest)
      (after : s' = { s with queue := s'.queue, in_service := some payload, tx_ready_pending := false
                             next_origin_seq := s'.next_origin_seq })
      (stored : packets x payload.val = some e) (named : e.descriptor.id = payload)
      (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
      (table : packets y = fun p => if p = payload.val then
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p)
      (source : link.source = node.id)
      (path : pathOf x.image s.egress_link e.descriptor = some (link, target))
      (arrives : link.arrival_time_ns parent.key.time_ns e.descriptor.size_bytes = ok (.Ok arrival))
      (departs : U64.checked_sub arrival link.propagation_ns = some departure)
      (send : scalar.pfc.egress.Suffix.emit (.Service payload departure arrival (.Ok target)) parent
        s.next_origin_seq before = ok (.Ok (), s'.next_origin_seq, out))

/-- A successful suffix had a target. -/
private theorem targeted {payload : event.PayloadId} {d a cursor last : U64} {parent : event.Event}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Service payload d a target) parent cursor before =
      ok (.Ok (), last, out)) : ∃ t, target = .Ok t := by
  cases target with
  | Ok t => exact ⟨t, rfl⟩
  | Err e =>
    simp only [scalar.pfc.egress.Suffix.emit] at run
    obtain ⟨⟨r, c, b⟩, _, run⟩ := bound run
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- The selection at a port without control takes the head. -/
theorem service {x y : Rust} {node : image.NodeDescriptor} {slot : Usize}
    {chosen : Option (event.LinkId × event.PayloadId)}
    (open_ : ∀ s, (states x.hosts)[slot.val]? = some s → s.pfc = none)
    (run : scalar.host.TransitionState.host_service false x node slot = ok (.Ok chosen, y)) :
    ∃ s q, s.in_service = none ∧ q.contents = s.queue.contents.tail ∧
      chosen = s.queue.contents.head?.map (fun p => (s.egress_link, p)) ∧
      Framed x y slot s { s with queue := q, in_service := s.queue.contents.head?
                                 tx_ready_pending := false } ∧ y.packets = x.packets := by
  unfold scalar.host.TransitionState.host_service at run
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨e, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  have E := entered enter
  have none' := open_ s E.state
  have kept : (indices x.hosts).set slot.val i = indices x.hosts := by
    obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp E.index
    exact List.set_getElem_self fits
  -- With the state in constructor form, the match on its control reduces.
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  dsimp only at none'
  subst none'
  obtain ⟨⟨r, q, busy, token, c⟩, ready, run⟩ := bound run
  cases same run
  cases serving with
  | some id => simp [scalar.pfc.host.ready, core.option.Option.is_some] at ready
  | none =>
  simp only [scalar.pfc.host.ready, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, if_false] at ready
  obtain ⟨⟨first, q'⟩, pop, ready⟩ := bound ready
  have pop : waiting.contents.head? = first ∧ q'.contents = waiting.contents.tail := by
    simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue,
      alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.pop,
      alloc.collections.vec_deque.VecDeque.pop_front] at pop
    exact ⟨pop.1, by rw [← pop.2]⟩
  obtain ⟨rfl, tail⟩ := pop
  refine ⟨.mk link waiting none wake f1 f2 f3 f4 f5 f6 f7 none f8 f9 f10 f11 f12, q, rfl, ?_⟩
  cases head : waiting.contents.head? with
  | none =>
    rw [head] at ready
    cases same ready
    refine ⟨tail, by simp only [head, Option.map_none], ?_, rfl⟩
    exact { read := E.state, states := E.stored _ _
            indices := by rw [← kept, ← E.indexed]
            segments := rfl, switches := rfl, bytes := rfl, orders := rfl, timers := rfl
            whole := rfl, net := rfl }
  | some id =>
    rw [head] at ready
    cases same ready
    refine ⟨tail, by simp only [head, Option.map_some], ?_, rfl⟩
    exact { read := E.state, states := E.stored _ _
            indices := by rw [← kept, ← E.indexed]
            segments := rfl, switches := rfl, bytes := rfl, orders := rfl, timers := rfl
            whole := rfl, net := rfl }

/-- The call as the dispatch interface sees it: Scalar passes no outbound list. -/
def step (HPCC SPRAY : Bool) (x : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event) := do
  let (r, y, out, _) ← scalar.host.TransitionState.host_tx_ready HPCC SPRAY x node parent before none
  ok (r, y, out)

/-- **What the shipped arm does.** -/
theorem took {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (open_ : ∀ s ∈ states x.hosts, s.pfc = none)
    (run : step false false x node parent before = ok (.Ok (), y, out)) :
    ∃ slot s s', slot.val = node.state_slot.val ∧ Took x y node parent before out slot s s' := by
  unfold step at run
  obtain ⟨⟨r, y', out', outbound⟩, run, eq⟩ := bound run
  cases same eq
  unfold scalar.host.TransitionState.host_tx_ready at run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.local_state_slot scalar.state_slot at look
  simp only [whole, lift, bind_ok] at look
  cases same look
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  obtain ⟨⟨r, x1⟩, select, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok chosen =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨s, q, idle, tail, rfl, F, kept⟩ :=
    service (fun s read => open_ s (List.mem_of_getElem? read)) select
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  refine ⟨UScalar.cast .Usize node.state_slot, s, ?_⟩
  cases contents : s.queue.contents with
  | nil =>
    simp only [contents, List.head?_nil, Option.map_none] at run
    cases same run
    rw [contents] at F tail
    exact ⟨_, slotted, .idle F idle contents tail rfl kept rfl⟩
  | cons payload rest =>
  simp only [contents, List.head?_cons, Option.map_some] at run
  rw [contents] at F tail
  simp only [List.head?_cons, List.tail_cons] at F tail
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok link =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  have link' := link_found look
  rw [F.net] at link'
  dsimp only at run
  obtain ⟨other, differ, run⟩ := bound run
  cases other with
  | true => cases same run
  | false =>
  have source := DispatchProof.Route.same_node differ
  simp only [Bool.false_eq_true, if_false] at run
  obtain ⟨⟨r, x2⟩, start, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packet =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨e, stored, rfl, named, ⟨ps, rfl⟩, inv, table⟩ := begun (by rw [kept]; exact store) start
  have before1 : packets x1 = packets x := by simp only [packets, kept]
  rw [before1] at stored table
  dsimp only at run
  obtain ⟨r, arrives, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
             obtain ⟨_, failed, run⟩ := bound run
             cases same run
             obtain ⟨_, _, failed⟩ := bound failed; cases same failed
  | Ok arrival =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  simp only [lift, bind_ok] at run
  cases departs : U64.checked_sub arrival link.propagation_ns with
  | none => simp [departs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some departure =>
  simp only [departs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok] at run
  obtain ⟨target, aim, run⟩ := bound run
  obtain ⟨⟨r, x3, rest3⟩, int, run⟩ := bound run
  simp only [scalar.host.TransitionState.send_host_int, Bool.false_eq_true, if_false] at int
  cases same int
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s1, i⟩ := pair
  obtain ⟨⟨r, last, sent⟩, send, run⟩ := bound run
  cases same run
  have E := entered enter
  have fits := (List.getElem?_eq_some_iff.mp F.read).1
  have at1 : (states x1.hosts)[(UScalar.cast .Usize node.state_slot : Usize).val]? = some s1 := E.state
  rw [F.states, List.getElem?_set_self fits, Option.some.injEq] at at1
  subst at1
  obtain ⟨t, rfl⟩ := targeted send
  have aim : scalar.TransitionState.packet_remote_target_for { x1 with packets := ps } e.descriptor
      link.id = ok (.Ok t) := by
    simpa [scalar.TransitionState.packet_remote_target_for_mode] using aim
  have onward' := target_found aim
  have net : ({ x1 with packets := ps } : Rust).image = x.image := F.net
  rw [net] at onward'
  have kept' : (indices x1.hosts).set (UScalar.cast .Usize node.state_slot : Usize).val i =
      indices x1.hosts := by
    obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp E.index
    exact List.set_getElem_self fits
  refine ⟨{ s with queue := q, in_service := some payload, tx_ready_pending := false
                   next_origin_seq := last }, slotted, .serve ?_ idle contents tail rfl stored named
    inv table source (by simp only [pathOf, link', onward', Option.map_some]) arrives departs send⟩
  exact { read := F.read
          states := by
            have := E.stored { s with queue := q, in_service := some payload
                                      tx_ready_pending := false, next_origin_seq := last } i
            refine this.trans ?_
            rw [F.states, List.set_set]
          indices := (E.indexed _ i).trans (kept'.trans F.indices)
          segments := F.segments, switches := F.switches, bytes := F.bytes, orders := F.orders
          timers := F.timers, whole := F.whole, net := F.net }

end DispatchProof.HostArm
