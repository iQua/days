import Proof.Dispatch.NsccStamp
import Proof.Dispatch.HostPick
import Proof.Dispatch.Serve
import Proof.Dispatch.SwitchArm
import Proof.Dispatch.Target
import Proof.Dispatch.Route
import Proof.Dispatch.SackHostSend

/-! # What `host_tx_ready` does to the real state

`Served` states what the service of a packet does: the packet leaves the queue, its transmission starts, and the two
events of the service are its children. `Took` states the effect of one successful call in which the card takes the
queue, at any host port: without link control, under PFC or with credits, with and without per-packet spraying, with
and without HPCC. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

variable {sentBits : SentBits}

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

/-- `pathOf` for a packet that a sprayed run sent along `via`. A packet without
    a decoded path takes its flow's route. -/
def pathVia (net : image.SimulationImage) (via : Option spray.DecodedPath) (egress : event.LinkId)
    (packet : image.PacketDescriptor) : Option (TimeProof.Hop × U64) :=
  match via with
  | none => pathOf net egress packet
  | some path =>
    match linkOf net egress, flowOf net packet.flow with
    | some l, some f =>
      let route := path.links.val.take path.len.val
      if route.idxOf l.id < route.length then
        let next : Option U64 := match route[route.idxOf l.id + 1]? with
          | some next => (linkOf net next).map (·.source)
          | none => some (if forward packet.kind then f.target else f.source)
        next.map fun t => (l, t)
      else none
    | _, _ => none

/-- Every path leaves over the port's own link. -/
theorem via_link {net : image.SimulationImage} {via : Option spray.DecodedPath} {egress : event.LinkId}
    {packet : image.PacketDescriptor} {l : TimeProof.Hop} {t : U64}
    (path : pathVia net via egress packet = some (l, t)) : linkOf net egress = some l := by
  cases link : linkOf net egress with
  | none => cases via <;> simp [pathVia, pathOf, link] at path
  | some l' =>
    cases via with
    | none =>
      simp only [pathVia, pathOf, link, Option.map_eq_some_iff] at path
      obtain ⟨_, _, eq⟩ := path
      rw [(Prod.mk.inj eq).1]
    | some path' =>
      simp only [pathVia, link] at path
      split at path
      · rename_i l'' _ first _
        split at path
        · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp path
          rw [first, (Prod.mk.inj eq).1]
        · cases path
      · cases path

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

theorem forward_of {kind : image.PacketKind} {b : Bool} (run : image.PacketKind.travels_forward kind = ok b) :
    forward kind = b := same ((travels_forward kind).symm.trans run)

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
    simp only [past, ite_false] at run
    cases same run
    have : route.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [this]
  | succ left ih =>
    intro route link i j size run fits
    rw [scalar.link_position_loop.eq_def] at run
    have inside : i.val < route.val.length := by omega
    have here : i < Slice.len route := by simpa using inside
    simp only [here, ite_true] at run
    obtain ⟨li, read, run⟩ := bound run
    obtain ⟨t, differ, run⟩ := bound run
    have read := DispatchProof.Route.slice_at read
    rw [List.getElem?_eq_getElem inside, Option.some.injEq] at read
    rw [List.drop_eq_getElem_cons inside, read]
    rw [ids_ne differ] at run
    by_cases h : li = link
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at run
      cases same run
      simp [h]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true] at run
      obtain ⟨k, step, run⟩ := bound run
      have next := DispatchProof.Route.next_step step
      have rest := ih (by omega) run (by omega)
      rw [List.idxOf_cons_ne _ h, rest, next]; omega

theorem positioned {route : Slice event.LinkId} {link : event.LinkId} {j : Usize}
    (run : scalar.link_position route link = ok j) : j.val = route.val.idxOf link := by
  have := position_from _ rfl (by simpa [scalar.link_position] using run) (Nat.zero_le _)
  simpa using this

/-- `lp_behind` reads the LP after the link's position on the route. -/
theorem behind_found {x : Rust} {f : image.FlowDescriptor} {kind : image.PacketKind}
    {route : Slice event.LinkId} {egress : event.LinkId} {j : Usize} {t : event.NodeId}
    (at' : j.val = route.val.idxOf egress)
    (run : scalar.TransitionState.lp_behind x f kind route j egress = ok (.Ok t)) :
    route.val.idxOf egress < route.val.length ∧
      (match route.val[route.val.idxOf egress + 1]? with
        | some next => (linkOf x.image next).map (·.source)
        | none => some (if forward kind then f.target else f.source)) = some t := by
  unfold scalar.TransitionState.lp_behind at run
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

theorem next_found {x : Rust} {f : image.FlowDescriptor} {kind : image.PacketKind}
    {route : Slice event.LinkId} {egress : event.LinkId} {t : event.NodeId}
    (run : scalar.TransitionState.next_lp x f kind route egress = ok (.Ok t)) :
    route.val.idxOf egress < route.val.length ∧
      (match route.val[route.val.idxOf egress + 1]? with
        | some next => (linkOf x.image next).map (·.source)
        | none => some (if forward kind then f.target else f.source)) = some t := by
  unfold scalar.TransitionState.next_lp at run
  obtain ⟨j, found, run⟩ := bound run
  exact behind_found (positioned found) run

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
    simp only [ite_true, alloc.vec.Vec.deref, Slice.from_val]
      at inside found ⊢
    exact (ite_eq_left inside).trans found
  | false =>
    obtain ⟨inside, found⟩ := next_found run
    rw [forward_of data] at found
    simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.deref, Slice.from_val]
      at inside found ⊢
    exact (ite_eq_left inside).trans found

theorem target_via {SPRAY : Bool} {x : Rust} {packet : image.PacketDescriptor} {egress : event.LinkId}
    {l : image.LinkDescriptor} {via : Option spray.DecodedPath} {t : event.NodeId}
    (link : linkOf x.image egress = some l) (choice : decodes SPRAY x packet = ok via)
    (run : scalar.TransitionState.packet_remote_target_for_mode SPRAY x packet l.id = ok (.Ok t)) :
    pathVia x.image via egress packet = some (l, t) := by
  unfold scalar.TransitionState.packet_remote_target_for_mode at run
  have plain : ∀ {t}, scalar.TransitionState.packet_remote_target_for x packet l.id = ok (.Ok t) →
      pathVia x.image none egress packet = some (l, t) := by
    intro t run
    simp only [pathVia, pathOf, link, target_found run, Option.map_some]
  cases SPRAY with
  | false =>
    cases same choice
    exact plain (by simpa using run)
  | true =>
  simp only [ite_true] at run
  obtain ⟨o, look, run⟩ := bound run
  obtain rfl : o = via := same (look.symm.trans (by simpa [decodes] using choice))
  cases o with
  | none => exact plain run
  | some path =>
  obtain ⟨r, found, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok f =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨n, cast, run⟩ := bound run
  cases same cast
  obtain ⟨route, cut, run⟩ := bound run
  have cut : route.val = path.links.val.take path.len.val := by
    change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
      ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
        ok route at cut
    split at cut
    · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val]
    · simp at cut
  obtain ⟨inside, next⟩ := next_found run
  rw [cut] at inside next
  simp only [pathVia, link, flow_found found]
  rw [ite_eq_left inside, next]; rfl

/-! ## The packet store -/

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

/-- What a call at a host does to the rows and to the fields that no arm of
    this file writes. `N` is the host's row after it. -/
structure Shifted (sentBits : SentBits) (x y : Rust) (slot : Nat) (N : Row Kept) : Prop where
  own : hosts sentBits y = (hosts sentBits x).set slot N
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  single : Routing.Inventory y.image y.switch_states.val
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  choices : y.spray = x.spray
  calm : Calm x y

/-- The queue of a row, as the policies see it. -/
abbrev Row.seen {T : Type} (x : Rust) (R : Row T) : List Seen :=
  R.queue.map fun p => ((packets x p).map resident).map Resident.seen

/-- HPCC feedback takes its record along. -/
def reply : image.PacketKind → Bool
  | .HpccAck _ | .HpccNack _ => true
  | _ => false

/-- What a packet leaves behind at its host: the state of the link after it is `port`, and its record goes. -/
def Kept.leave (kept : Kept) (port : Option image.HostPfcState) (packet : Seen) : Kept :=
  { kept with state := { kept.state with pfc := port }, records := without kept.records packet,
              options := without kept.options packet, bitmaps := without kept.bitmaps packet }

/-- What a packet of the queue leaves behind: the host pays for it, and the round of the card starts again. -/
def spend (kept : Kept) (packet : Seen) : Kept :=
  kept.leave (billed packet (rounded packet kept.state.pfc)) packet

/-- The LP keeps its state at place `i` of the table for kind `k`. -/
def At (m : NodeDescriptor) (k : NodeKind) (i : Nat) : Prop := m.kind = k ∧ m.stateSlot = i

/-- **The packet at the place `i` of the queue leaves**, from the row `R` to the row `N`. `port` is the state of the
    link after it. -/
structure Served (sentBits : SentBits) (HPCC SPRAY PORTS : Bool) (x y : Rust) (node : image.NodeDescriptor)
    (parent : event.Event) (before out : alloc.vec.Vec event.Event) (seq : U64) (R N : Row Kept)
    (port : Option image.HostPfcState) (i : Nat) (payload : event.PayloadId)
    (e : StoreSpec.Entry image.PacketDescriptor) (link : image.LinkDescriptor) (target : event.NodeId)
    (arrival departure last : U64) (via : Option spray.DecodedPath) : Prop where
  free : R.busy = none
  at' : R.queue[i]? = some payload.val
  after : N = Row.one (R.queue.eraseIdx i) (some payload.val)
    (sentBits .host node.state_slot.val payload.val) false R.departed last.val
    (R.rest.leave port (some (resident e).seen))
  stored : packets x payload.val = some e
  named : e.descriptor.id = payload
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  table : packets y = fun p => if p = payload.val then
    some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
    else packets x p
  lengths : saved y.packets = saved x.packets
  source : link.source = node.id
  choice : decodes SPRAY x e.descriptor = ok via
  path : pathVia x.image via R.rest.state.egress_link e.descriptor = some (link, target)
  arrives : link.arrival_time_ns parent.key.time_ns e.descriptor.size_bytes = ok (.Ok arrival)
  departs : U64.checked_sub arrival link.propagation_ns = some departure
  send : scalar.pfc.egress.Suffix.emit (.Service payload departure arrival (.Ok target)) parent
    seq before = ok (.Ok (), last, out)
  handed : HPCC = true → reply e.descriptor.kind = true →
    ∃ n ∈ x.image.nodes.val, n.id = target ∧ ∃ hops, R.rest.records payload.val = some hops ∧
      (held y (descriptor n) payload.val).1 = some hops
  sacked : PORTS = true → SackTable.carries e.descriptor.kind = true →
    ∃ n ∈ x.image.nodes.val, n.id = target ∧ ∃ v, R.rest.replyAt e.descriptor.kind payload.val = some v ∧
      (held y (descriptor n) payload.val).read (SackTable.tagged v) = some v
  records : ∀ m p, HostArm.held y m p = HostArm.held x m p ∨ p = payload.val ∧
    (At m .host node.state_slot.val ∨
      ∃ n ∈ x.image.nodes.val, n.id = target ∧ At m (descriptor n).kind (descriptor n).stateSlot)
  silent : ledger y = ledger x
  /-- Only HPCC feedback and a SACK ACK can take a record along. -/
  calm : reply e.descriptor.kind = false → SackTable.carries e.descriptor.kind = false → HostArm.held y = HostArm.held x

/-- What a token does at a host port when the card takes the queue or nobody, from the row `R` to the row `N`. -/
inductive Took (sentBits : SentBits) (HPCC SPRAY PORTS : Bool) (x y : Rust) (node : image.NodeDescriptor)
    (parent : event.Event) (before out : alloc.vec.Vec event.Event) (seq : U64) (R N : Row Kept) : Prop
  | idle (free : R.busy = none) (pick : takes R.rest.net R.rest.state (Row.seen x R) = none)
      (after : N = Row.one R.queue R.busy R.sent false R.departed R.cursor R.rest) (packets : y.packets = x.packets) (none : out = before)
      (records : HostArm.held y = HostArm.held x) (silent : ledger y = ledger x)
  | serve {i : Nat} {payload : event.PayloadId}
      {e : StoreSpec.Entry image.PacketDescriptor} {link : image.LinkDescriptor}
      {target : event.NodeId} {arrival departure last : U64} {via : Option spray.DecodedPath}
      (pick : picked R.rest (Row.seen x R) = some i)
      (sent : Served sentBits HPCC SPRAY PORTS x y node parent before out seq R N
        (billed (some (resident e).seen) (rounded (some (resident e).seen) R.rest.state.pfc))
        i payload e link target arrival departure last via)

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

/-- The call as the dispatch interface sees it: Scalar passes no outbound list. -/
def step (HPCC SPRAY PORTS : Bool) (x : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event) := do
  let (r, y, out, _) ← scalar.host.TransitionState.host_tx_ready HPCC SPRAY PORTS x node parent before none
  ok (r, y, out)

/-- The borrowed table and its host, before and after the record leaves. -/
private theorem taken_out {x y : Rust} {node : image.NodeDescriptor} {payload : event.PayloadId}
    {record : hpcc.HpccPacketInt} {s : image.HostState} (whole : x.local_node = none)
    (here : (states x.hosts)[node.state_slot.val]? = some s)
    (away : payload.val ∉ s.queue.contents.map (·.val))
    (run : scalar.host.TransitionState.take_host_int x node payload = ok (.Ok (some record), y)) :
    (∃ hs, y = { x with hosts := hs } ∧ tabled hs = tabled x.hosts) ∧ hosts sentBits y = hosts sentBits x ∧ record.payload = payload ∧
      recordIn (recordsOf s.pfc) payload.val = some record.hops ∧
      ∀ m p, held y m p = held x m p ∨ p = payload.val ∧ At m .host node.state_slot.val := by
  unfold scalar.host.TransitionState.take_host_int at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
  cases same place
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; simp at run
  | some pair =>
  obtain ⟨t, i⟩ := pair
  have E := entered enter
  have at' := E.state
  rw [slotted, here] at at'
  obtain rfl := Option.some.inj at'
  obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
  cases o with
  | none => simp at run
  | some state =>
  obtain ⟨old, wrote⟩ := host_table lend
  obtain ⟨⟨o, v⟩, remove, run⟩ := bound run
  have both := Prod.mk.inj (same run)
  obtain rfl := core.result.Result.Ok.inj both.1
  obtain rfl := both.2
  obtain ⟨port, eq, now, calm⟩ := wrote v
  obtain ⟨named, mine, others⟩ := removed remove
  have written := E.stored (put (some { state with live_int := v })) i
  have kept : HostArm.indices (back (some (put (some { state with live_int := v }), i))) =
      HostArm.indices x.hosts := by
    rw [E.indexed]
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp E.index
    rw [← at']; exact List.set_getElem_self fits
  rw [slotted, eq] at written
  refine ⟨⟨_, rfl, E.formed _ _⟩, ?_, named, by rw [old]; exact mine, ?_⟩
  · simp only [HostArm.hosts]
    rw [eq] at kept ⊢
    rw [written, kept]
    exact set_same here (row_repacked away calm fun q ne => by rw [now, old]; exact others q ne)
  · refine fun m q => or_iff_not_imp_right.mpr fun away => ?_
    rw [eq]
    refine held_host here written rfl (fun kind at' => ?_) (fun _ _ => rfl)
    change recordIn (recordsOf port) q = _
    rw [now, old]; exact others q fun same => away ⟨same, kind, at'⟩

/-- **`send_host_int` changes no row.** With HPCC, feedback leaves its record at
    the next LP. -/
private theorem sent_int {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor} {t : event.NodeId}
    {packet : image.PacketDescriptor} {rest : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {s : image.HostState} (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (here : (states x.hosts)[node.state_slot.val]? = some s)
    (away : packet.id.val ∉ s.queue.contents.map (·.val))
    (absent : reply packet.kind = true → ∀ n ∈ x.image.nodes.val, n.id = t → Absent sentBits x (descriptor n) packet.id.val)
    (run : scalar.host.TransitionState.send_host_int HPCC x node (.Ok t) packet none = ok (.Ok (), y, rest)) :
    (∃ hs ss, y = { x with hosts := hs, switch_states := ss } ∧ tabled hs = tabled x.hosts) ∧ hosts sentBits y = hosts sentBits x ∧
      (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch ∧
      (Routing.Inventory y.image y.switch_states.val) ∧
      (HPCC = true → reply packet.kind = true → ∃ n ∈ x.image.nodes.val, n.id = t ∧
        ∃ hops, recordIn (recordsOf s.pfc) packet.id.val = some hops ∧
          (held y (descriptor n) packet.id.val).1 = some hops) ∧
      (∀ m p, held y m p = held x m p ∨ p = packet.id.val ∧ (At m .host node.state_slot.val ∨
        ∃ n ∈ x.image.nodes.val, n.id = t ∧ At m (descriptor n).kind (descriptor n).stateSlot)) ∧
      (reply packet.kind = false → held y = held x) := by
  unfold scalar.host.TransitionState.send_host_int at run
  cases HPCC with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨⟨_, _, rfl, rfl⟩, rfl, rfl, single, fun off => (by cases off), fun _ _ => .inl rfl, fun _ => rfl⟩
  | true =>
  simp only [ite_true] at run
  cases feedback : reply packet.kind with
  | false =>
    have plain : y = x := by
      cases kind' : packet.kind <;> simp only [kind', reply, reduceCtorEq] at feedback run <;>
        exact (Prod.mk.inj (Prod.mk.inj (same run)).2).1.symm
    subst plain
    exact ⟨⟨_, _, rfl, rfl⟩, rfl, rfl, single, fun _ on => (by cases on), fun _ _ => .inl rfl, fun _ => rfl⟩
  | true =>
  have transfer : scalar.host.TransitionState.transfer_host_hpcc_int x node t packet none =
      ok (.Ok (), y, rest) := by
    cases kind' : packet.kind <;> simp only [kind', reply, Bool.false_eq_true] at feedback run <;>
      exact run
  unfold scalar.host.TransitionState.transfer_host_hpcc_int at transfer
  obtain ⟨⟨r, z⟩, take, run⟩ := bound transfer
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok found =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases found with
  | none => simp at run
  | some record =>
  dsimp only at run
  obtain ⟨⟨hs, rfl, form⟩, rows, named, mine, taken⟩ := taken_out whole here away take
  have absent' : ∀ n ∈ x.image.nodes.val, n.id = t →
      Absent sentBits { x with hosts := hs } (descriptor n) record.payload.val := by
    intro n mem eq
    rw [named]
    exact (absent feedback n mem eq).same rows rfl
  obtain ⟨n, mem, aim, D⟩ := delivered (x := { x with hosts := hs }) whole single (ordinary rfl) absent' run
  obtain ⟨hs', ss, rfl, form'⟩ := D.fields
  refine ⟨⟨_, _, rfl, form'.trans form⟩, D.rows.trans rows, D.switches, D.single, fun _ _ =>
    ⟨n, mem, aim, record.hops, mine, ?_⟩, fun m p => ?_, fun off => (by cases off)⟩
  · rw [← named]; exact congrArg SideRecords.hops D.held
  · rcases D.others m p with same | ⟨same, there⟩
    · rcases taken m p with same' | ⟨same', there⟩
      · exact .inl (same.trans same')
      · exact .inr ⟨same', .inl there⟩
    · exact .inr ⟨by rw [same, named], .inr ⟨n, mem, aim, there⟩⟩

/-- A packet takes at most one of the two kinds of record. -/
private theorem sent_side {HPCC PORTS : Bool} {x z y : Rust} {node : image.NodeDescriptor} {t : event.NodeId}
    {packet : image.PacketDescriptor} {rest : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {s : image.HostState} (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (here : (states x.hosts)[node.state_slot.val]? = some s)
    (away : packet.id.val ∉ s.queue.contents.map (·.val))
    (host : SackTable.carries packet.kind = true → node.kind = .Host)
    (absent : reply packet.kind = true ∨ SackTable.carries packet.kind = true → ∀ n ∈ x.image.nodes.val, n.id = t → Absent sentBits x (descriptor n) packet.id.val)
    (pass : if PORTS then SackTable.Pass x z node (.Ok t) packet else z = x)
    (run : scalar.host.TransitionState.send_host_int HPCC z node (.Ok t) packet none = ok (.Ok (), y, rest)) :
    (∃ hs ss, y = { x with hosts := hs, switch_states := ss } ∧ tabled hs = tabled x.hosts) ∧ hosts sentBits y = hosts sentBits x ∧
      (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch ∧
      (Routing.Inventory y.image y.switch_states.val) ∧
      (HPCC = true → reply packet.kind = true → ∃ n ∈ x.image.nodes.val, n.id = t ∧
        ∃ hops, recordIn (recordsOf s.pfc) packet.id.val = some hops ∧
          (held y (descriptor n) packet.id.val).1 = some hops) ∧
      (PORTS = true → SackTable.carries packet.kind = true → ∃ n ∈ x.image.nodes.val, n.id = t ∧
        ∃ v, (if SackTable.bitmap packet.kind then replyIn (bitmapsOf s.swift_receivers) packet.id.val
          else replyIn (optionsOf s.tcp_receivers) packet.id.val) = some v ∧
          (held y (descriptor n) packet.id.val).read (SackTable.tagged v) = some v) ∧
      (∀ m p, held y m p = held x m p ∨ p = packet.id.val ∧ (At m .host node.state_slot.val ∨
        ∃ n ∈ x.image.nodes.val, n.id = t ∧ At m (descriptor n).kind (descriptor n).stateSlot)) ∧
      (reply packet.kind = false → SackTable.carries packet.kind = false → held y = held x) := by
  by_cases moving : PORTS = true ∧ SackTable.carries packet.kind = true
  · obtain ⟨on, sack⟩ := moving
    simp only [on, SackTable.Pass, sack, ite_true] at pass
    have plain : y = z ∧ reply packet.kind = false := by
      unfold scalar.host.TransitionState.send_host_int at run
      cases HPCC <;> cases k : packet.kind <;>
        simp only [k, SackTable.carries, Bool.false_eq_true] at sack run <;>
        exact ⟨(Prod.mk.inj (Prod.mk.inj (same run)).2).1.symm, rfl⟩
    obtain ⟨rfl, noInt⟩ := plain
    obtain ⟨gone, read⟩ := SackTable.host (sentBits := sentBits) (p := packet.id) (SackTable.bitmap packet.kind) (host sack) here away
    obtain ⟨n, mem, aim, z, v, src, dst⟩ := SackTable.forwarded whole single gone (absent (.inr sack)) pass
    obtain ⟨_, _, rfl, form⟩ := src.fields
    obtain ⟨_, _, rfl, form'⟩ := dst.fields
    refine ⟨⟨_, _, rfl, form'.trans form⟩, dst.rows.trans src.rows, dst.switches.trans src.switches,
      dst.single, fun _ on => absurd (on.symm.trans noInt) (by decide),
      fun _ _ => ⟨n, mem, aim, v, read.symm.trans src.was, dst.now⟩, ?_,
      fun _ off => absurd (off.symm.trans sack) (by decide)⟩
    intro m p
    rcases dst.others m p with same | ⟨eq, loc⟩
    · rcases src.others m p with old | ⟨eq, kind, slot⟩
      · exact .inl (same.trans old)
      · exact .inr ⟨eq, .inl ⟨by simpa only [descriptor, host sack, role] using kind, slot⟩⟩
    · exact .inr ⟨eq, .inr ⟨n, mem, aim, loc⟩⟩
  · have eq : z = x := by
      split at pass
      · rename_i on
        simpa only [SackTable.Pass, ite_eq_right (fun yes => moving ⟨on, yes⟩)] using pass
      · exact pass
    subst z
    obtain ⟨fields, rows, switches, one, handed, moved, calm⟩ :=
      sent_int whole single ordinary here away (fun h => absent (.inl h)) run
    exact ⟨fields, rows, switches, one, handed, fun on yes => (moving ⟨on, yes⟩).elim, moved, fun h _ => calm h⟩

/-- Writing the cursor of a host changes no record. -/
private theorem held_stamped {x y : Rust} {slot : Nat} {s : image.HostState} {last : U64}
    (here : (states x.hosts)[slot]? = some s)
    (wrote : states y.hosts = (states x.hosts).set slot { s with next_origin_seq := last })
    (switches : y.switch_states = x.switch_states) (n : NodeDescriptor) (p : Nat) :
    held y n p = held x n p :=
  held_host here wrote switches (fun _ _ => rfl) (fun _ _ => rfl)

/-- A row's queue, as the card reads it from the state. -/
private theorem seen_row (x : Rust) (s : image.HostState) {ix ledger net slot} :
    Row.seen x (row sentBits ix ledger net slot s) = seenOf x s.queue.contents := by
  simp only [Row.seen, row, Row.queue, PortRow.waiting_one, seenOf, List.map_map]; rfl

/-- **The part of `host_tx_ready` that serves a packet of the queue**: the packet at `position` leaves, its transmission
    starts, and its two events are the last children. The call ends with it both after a choice of the queue and after a
    sender has built its packet. -/
def serve (HPCC SPRAY PORTS : Bool) (x : Rust) (node : image.NodeDescriptor) (parent : event.Event) (slot position : Usize)
    (children : alloc.vec.Vec event.Event) (hpcc_outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event ×
      Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) := do
  let (r3, self3) ←
    scalar.host.TransitionState.host_service x node slot position
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let (egress_link, payload1) := val2
    let r4 ← scalar.TransitionState.link self3 egress_link
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let b ←
        core.cmp.PartialEq.ne.trait_default
          event.NodeId.Insts.CoreCmpPartialEqNodeId val3.source
          node.id
      if b
      then
        ok (core.result.Result.Err
          (scalar.ExecutionError.LinkSourceMismatch val3.id 
          node.id val3.source), self3, children, hpcc_outbound)
      else
        let (r5, self4) ←
          scalar.host.TransitionState.start_host_transmission self3 node.id payload1 parent.key.time_ns
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let r6 ←
            image.LinkDescriptor.arrival_time_ns val3
              parent.key.time_ns val4.size_bytes
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let o ← lift (U64.checked_sub val5 val3.propagation_ns)
            let r7 ←
              core.option.Option.ok_or o (scalar.ExecutionError.Time
                time.TimeError.ArrivalOverflow)
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | core.ops.control_flow.ControlFlow.Continue val6 =>
              let target ←
                scalar.TransitionState.packet_remote_target_for_mode
                  SPRAY self4 val4 val3.id
              SackTable.hand PORTS self4 node target val4 children hpcc_outbound fun z => do
                let (r8, self5, hpcc_outbound1) ←
                  scalar.host.TransitionState.send_host_int HPCC z
                    node target val4 hpcc_outbound
                let cf8 ←
                  core.result.Result.Insts.CoreOpsTry.branch r8
                match cf8 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let (o1, entry_mut_back) ←
                    scalar.HostStore.entry_mut self5.hosts slot
                  match o1 with
                  | none =>
                    let ee ← scalar.invalid_slot node
                    let hs := entry_mut_back none
                    ok (core.result.Result.Err ee,
                      { self5 with hosts := hs }, children,
                      hpcc_outbound1)
                  | some p =>
                    let (state, hss) := p
                    let (r9, i, children1) ←
                      scalar.pfc.egress.Suffix.emit
                        (scalar.pfc.egress.Suffix.Service payload1 val6
                        val5 target) parent state.next_origin_seq
                        children
                    let hs :=
                      entry_mut_back (some
                        ({ state with next_origin_seq := i }, hss))
                    ok (r9, { self5 with hosts := hs }, children1,
                      hpcc_outbound1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      scalar.ExecutionError) residual
                  ok (r9, self5, children, hpcc_outbound1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame scalar.ExecutionError)
                  residual
              ok (r8, self4, children, hpcc_outbound)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit
                scalar.ExecutionError.Insts.CoreConvertFromTimeError
                residual
            ok (r7, self4, children, hpcc_outbound)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame scalar.ExecutionError)
              residual
          ok (r6, self4, children, hpcc_outbound)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
      ok (r5, self3, children, hpcc_outbound)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame scalar.ExecutionError) residual
    ok (r4, self3, children, hpcc_outbound)

/-! ## The proof of the tail -/

/-- **The service of the packet at `position`.** `x0` is the state before it. It differs from `x` in this host only:
    the token is spent, and the state of the link is `port`. `apart` says that feedback does not wait at the next
    LP. -/
theorem served {HPCC SPRAY PORTS : Bool} {x x0 y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} {outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {slot position : Usize} {s : image.HostState} {port : Option image.HostPfcState}
    (slotted : slot.val = node.state_slot.val) (whole : x.local_node = none)
    (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (idle : s.in_service = none)
    (F0 : Framed x x0 slot s { s with tx_ready_pending := false, pfc := port }) (kept0 : x0.packets = x.packets)
    (carry : recordsOf port = recordsOf s.pfc) (distinct : (s.queue.contents.map (·.val)).Nodup)
    (apart : ∀ {payload : event.PayloadId} {e link via} {t : U64}, s.queue.contents[position.val]? = some payload →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok via →
      pathVia x.image via s.egress_link e.descriptor = some (link, t) → link.source = node.id →
      reply e.descriptor.kind = true ∨ SackTable.carries e.descriptor.kind = true →
      (SackTable.carries e.descriptor.kind = true → node.kind = .Host) ∧
        ∀ n ∈ x.image.nodes.val, n.id = t → Absent sentBits x (descriptor n) payload.val)
    (run : serve HPCC SPRAY PORTS x0 node parent slot position before none = ok (.Ok (), y, out, outbound)) :
    ∃ (seq : U64) (N : Row Kept) (payload : event.PayloadId) (e : StoreSpec.Entry image.PacketDescriptor)
      (link : image.LinkDescriptor) (target : event.NodeId) (arrival departure last : U64) (via : Option spray.DecodedPath),
      let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s
      (hosts sentBits x)[node.state_slot.val]? = some R ∧ seq.val = R.cursor ∧ s.queue.contents[position.val]? = some payload ∧
        ∃ z, Shifted sentBits x z node.state_slot.val N ∧
        Served sentBits HPCC SPRAY PORTS x z node parent before out seq R N (unrecorded (billed (some (resident e).seen) port))
          position.val payload e link target arrival departure last via ∧
        AfterStamp x.has_selective_roce parent.key.time_ns (some payload.val) z y := by
  unfold serve at run
  obtain ⟨⟨r, x1⟩, select, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok taken =>
  obtain ⟨egress, payload⟩ := taken
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨s0, q, kept1, at', tail, rfl, F1⟩ := service_at (by rw [kept0]; exact store) select
  obtain rfl := Option.some.inj (F0.now.symm.trans F1.read)
  have F := F0.trans F1
  have kept : x1.packets = x.packets := kept1.trans kept0
  dsimp only at at' tail F run
  have seen0 : seenAt x0 payload = seenAt x payload := by simp only [seenAt, packets, kept0]
  rw [seen0] at F
  let R : Row Kept := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s
  have free : R.busy = none := by simp only [R, row, idle]; rfl
  obtain ⟨old, own, others⟩ : (hosts sentBits x)[node.state_slot.val]? = some R ∧
      hosts sentBits x1 = (hosts sentBits x).set node.state_slot.val
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val
          { s with queue := q, in_service := some payload, tx_ready_pending := false, pfc := billed (seenAt x payload) port }) ∧
      (hostStorage sentBits).rows x1 .switch = (hostStorage sentBits).rows x .switch := by
    have at' := row_at (sentBits := sentBits) F.read
    have own := hosts_set (sentBits := sentBits) F.states F.indices F.segments F.net
    rw [slotted] at at' own
    refine ⟨at', own, ?_⟩
    change x1.switch_states.val.mapIdx (SwitchArm.row sentBits x1.switch_queue_bytes x1.switch_pfc_orders x1.image) = _
    rw [F.switches, F.bytes, F.orders, F.net]; rfl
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
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r, x2⟩, start, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packet =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨z0, d, started, rfl, stamp⟩ := host_start (by rw [kept]; exact store) start
  have lengths := begun_saved (by rw [kept]; exact store) started
  obtain ⟨e, stored, rfl, named, ⟨ps, rfl⟩, inv, table⟩ := begun (by rw [kept]; exact store) started
  obtain ⟨outPS, observed, rfl⟩ := stamp.alone
  let post : Rust := { x1 with packets := outPS, observed_packets := observed }
  let wire := nsccWrite x1.has_selective_roce parent.key.time_ns e.descriptor
  have alike : Alike wire e.descriptor := nscc_alike ..
  have tags : reply wire.kind = reply e.descriptor.kind ∧
      SackTable.carries wire.kind = SackTable.carries e.descriptor.kind := by
    simp only [wire, nsccWrite]
    cases e.descriptor.kind <;> try exact ⟨rfl, rfl⟩
    simp only [nsccKind]
    split <;> first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)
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
  obtain ⟨z, pass, run⟩ := SackTable.hand_ok run
  obtain ⟨⟨r, x4, rest4⟩, int, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s4, i4⟩ := pair
  obtain ⟨⟨r, last, sent⟩, send, run⟩ := bound run
  cases same run
  obtain ⟨t, rfl⟩ := targeted send
  have net : (post : Rust).image = x.image := F.net
  -- The decoded path reads the image and the run's path choices only.
  have decoded : ∀ d, decodes SPRAY post d = decodes SPRAY x d := by
    intro d
    unfold decodes scalar.TransitionState.spray_decoded_path
    rw [show (post : Rust).image = x.image from F.net,
      show (post : Rust).spray = x.spray from F.choices]
  obtain ⟨via, choice⟩ : ∃ via, decodes SPRAY post wire = ok via := by
    cases SPRAY with
    | false => exact ⟨none, rfl⟩
    | true =>
      unfold scalar.TransitionState.packet_remote_target_for_mode at aim
      simp only [ite_true] at aim
      obtain ⟨via, look, _⟩ := bound aim
      exact ⟨via, by simpa [decodes] using look⟩
  have path := target_via (egress := s.egress_link) (by rw [net]; exact link') choice aim
  rw [net] at path
  rw [decoded] at choice
  rw [show decodes SPRAY x wire = decodes SPRAY x e.descriptor by unfold decodes; rw [alike.path]] at choice
  rw [show pathVia x.image via s.egress_link wire = pathVia x.image via s.egress_link e.descriptor by
    cases via <;> simp only [pathVia, pathOf, onward, alike.flow, alike.forward]] at path
  -- The packet left this queue, and it does not wait at the next LP.
  have waits : R.queue[position.val]? = some payload.val := by simp [R, row, Row.queue, at']
  have distinct : R.queue.Nodup := distinct
  have here : e.descriptor.id.val = payload.val := by rw [named]
  have gone : e.descriptor.id.val ∉ q.contents.map (·.val) := by
    rw [here, tail, ← List.eraseIdx_map]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp waits
    change _ ∉ R.queue.eraseIdx position.val
    rw [← List.Nodup.erase_getElem distinct position.val fits, eq]
    exact fun mem => (List.Nodup.mem_erase_iff distinct).mp mem |>.1 rfl
  have clear := apart at' stored named choice path source
  have read1 := F.states
  rw [slotted] at read1
  have fits := (List.getElem?_eq_some_iff.mp F.read).1
  rw [slotted] at fits
  have absent : reply wire.kind = true ∨ SackTable.carries wire.kind = true → ∀ n ∈ (post : Rust).image.nodes.val, n.id = t →
      Absent sentBits post (descriptor n) e.descriptor.id.val := by
    intro back n mem eq
    rw [tags.1, tags.2] at back
    rw [net] at mem
    rw [here] at gone ⊢
    exact ((clear back).2 n mem eq).set (y := post) own others gone
  obtain ⟨⟨hs, ss, rfl, form⟩, rows, switches, single', handed, sacked, moved, calmed⟩ := sent_side (packet := wire) (x := post)
    (by exact F.whole.trans whole) (by
      change Routing.Inventory x1.image x1.switch_states.val
      rw [F.switches, F.net]; exact single) (by rw [net]; exact ordinary)
    (by change (states x1.hosts)[_]? = _; rw [read1, List.getElem?_set_self fits]) gone
    (fun sack => by rw [tags.2] at sack; exact (clear (.inr sack)).1 sack) absent pass int
  rw [tags.1] at handed
  have bit : SackTable.bitmap wire.kind = SackTable.bitmap e.descriptor.kind := by
    simp only [wire, nsccWrite]
    cases e.descriptor.kind <;> try rfl
    simp only [nsccKind]
    split <;> first | rfl | (split <;> rfl)
  rw [tags.2, bit] at sacked
  rw [tags.1, tags.2] at calmed
  -- The last write stamps the cursor.
  have E := entered enter
  have at4 := row_at (sentBits := sentBits) (x := { x1 with packets := ps, hosts := hs, switch_states := ss }) E.state
  have rows : hosts sentBits { x1 with packets := ps, hosts := hs, switch_states := ss } = hosts sentBits x1 := rows
  rw [slotted, rows, own, List.getElem?_set_self (by simpa [HostArm.hosts] using fits)] at at4
  have at4 := Option.some.inj at4
  have written := hosts_set (sentBits := sentBits) (x := { x1 with packets := ps, hosts := hs, switch_states := ss })
    (y := { x1 with packets := ps, switch_states := ss,
                    hosts := back (some ({ s4 with next_origin_seq := last }, i4)) })
    (E.stored { s4 with next_origin_seq := last } i4) (E.kept _) rfl rfl
  rw [slotted, rows, own, List.set_set] at written
  have packetI : seenAt x payload = some (resident e).seen := by
    change ((packets x payload.val).map resident).map Resident.seen = _
    rw [stored]; rfl
  have stamped' := held_stamped (last := last) (x := { x1 with packets := ps, hosts := hs, switch_states := ss })
    (y := { x1 with packets := ps, switch_states := ss,
                    hosts := back (some ({ s4 with next_origin_seq := last }, i4)) })
    (by have := E.state; rwa [slotted] at this)
    (by have := E.stored { s4 with next_origin_seq := last } i4; rwa [slotted] at this) (by rfl)
  let virtual : Rust := { x1 with
    packets := ps, switch_states := ss,
    hosts := back (some ({ s4 with next_origin_seq := last }, i4)) }
  refine ⟨s4.next_origin_seq, _, payload, e, link, t, arrival, departure, last, via, old, (congrArg Row.cursor at4).symm, at', virtual,
    ⟨written, switches.trans others, single', F.timers, F.whole, F.net, F.choices,
      ⟨F.calm.1, F.calm.2, (E.formed _ _).trans (form.trans F.calm.3)⟩⟩,
    ⟨free, waits, ?_, stored, named, inv, table, lengths.trans (congrArg saved kept),
      source, choice, path, arrives, departs, send, ?_, ?_, ?_, F.silent, fun off noSack => ?_⟩,
    by rw [← F.calm.flag]; exact stamp.frame rfl rfl rfl rfl rfl⟩
  · have stamped : row sentBits (indices hs) x1.tcp_sent_segments x1.image node.state_slot.val
        { s4 with next_origin_seq := last } =
        { row sentBits (indices hs) x1.tcp_sent_segments x1.image node.state_slot.val s4 with
          cursor := last.val } := rfl
    refine stamped.trans ?_
    rw [← at4]
    have records : shown (q.contents.map (·.val)) (recordsOf (billed (seenAt x payload) port)) =
        without R.rest.records (some (resident e).seen) := by
      rw [tail, billed_records, carry, ← List.eraseIdx_map]
      exact shown_erase (waits.trans (congrArg some here.symm)) distinct fun _ _ => rfl
    have options : visible (q.contents.map (·.val)) (optionsOf s.tcp_receivers) =
        without R.rest.options (some (resident e).seen) := by
      rw [tail, ← List.eraseIdx_map]
      exact visible_erase (waits.trans (congrArg some here.symm)) distinct fun _ _ => rfl
    have bitmaps : visible (q.contents.map (·.val)) (bitmapsOf s.swift_receivers) =
        without R.rest.bitmaps (some (resident e).seen) := by
      rw [tail, ← List.eraseIdx_map]
      exact visible_erase (waits.trans (congrArg some here.symm)) distinct fun _ _ => rfl
    simp only [row, erase, Kept.leave, R] at records options bitmaps ⊢
    rw [records, options, bitmaps, packetI]
    simp only [Row.queue, PortRow.waiting_one, tail, List.eraseIdx_map]
    rfl
  · intro on feedback
    obtain ⟨n, mem, eq, hops, mine, theirs⟩ := handed on feedback
    rw [net] at mem
    refine ⟨n, mem, eq, hops, ?_, ?_⟩
    · have mine : recordIn (recordsOf (billed (seenAt x payload) port)) e.descriptor.id.val =
          some hops := mine
      rw [billed_records, carry, here] at mine
      change (if payload.val ∈ R.queue then _ else none) = _
      rw [ite_eq_left (List.mem_of_getElem? waits)]; exact mine
    · rw [alike.id, here] at theirs
      exact (congrArg SideRecords.hops (stamped' _ _)).trans theirs
  · intro on sack
    obtain ⟨n, mem, eq, v, mine, theirs⟩ := sacked on sack
    rw [net] at mem
    refine ⟨n, mem, eq, v, ?_, ?_⟩
    · rw [alike.id, here] at mine
      unfold Kept.replyAt
      split <;> rename_i pick <;> simp only [pick, ite_true, ite_false] at mine <;>
        change (if payload.val ∈ R.queue then _ else none) = _ <;>
        rw [ite_eq_left (List.mem_of_getElem? waits)] <;> exact mine
    · rw [alike.id, here] at theirs
      exact (congrArg (·.read (SackTable.tagged v)) (stamped' _ _)).trans theirs
  · intro m p
    rw [stamped' m p]
    have served : held { x1 with packets := ps } m p = held x m p :=
      held_host (y := { x1 with packets := ps }) F.read F.states F.switches (fun _ _ => by
        change recordIn (recordsOf (billed _ _)) p = _
        rw [billed_records, carry]) (fun _ _ => rfl)
    rcases moved m p with same | ⟨same, there⟩
    · exact .inl (same.trans served)
    · refine .inr ⟨same.trans here, there.imp id ?_⟩
      rintro ⟨n, mem, aim⟩
      exact ⟨n, net ▸ mem, aim⟩
  · funext m p
    rw [stamped' m p]
    refine (congrFun (congrFun (calmed off noSack) m) p).trans ?_
    exact held_host (y := { x1 with packets := ps }) F.read F.states F.switches (fun _ _ => by
      change recordIn (recordsOf (billed _ _)) p = _
      rw [billed_records, carry]) (fun _ _ => rfl)

/-- **What the shipped arm does.** If the card takes the queue or nobody, the call is `Took`. Otherwise the card takes a
    sender: it waits at the card, and `host_frame` and `serve` do the rest from the state `x1`, in which the token is
    spent. `apart` says that a packet that the card takes from the queue does not wait at the next LP. -/
theorem took {HPCC SPRAY PORTS : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none) (host : node.kind = .Host)
    (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (seats : ∀ s link, (states x.hosts)[node.state_slot.val]? = some s → s.pfc = some link → Orderly link s.generators.val.length)
    (unique : ∀ R, (hosts sentBits x)[node.state_slot.val]? = some R → R.queue.Nodup)
    (apart : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e link via} {t : U64},
      (hosts sentBits x)[node.state_slot.val]? = some R → takes R.rest.net R.rest.state (Row.seen x R) = some .queue →
      R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok via →
      pathVia x.image via R.rest.state.egress_link e.descriptor = some (link, t) →
      link.source = node.id → ∀ n ∈ x.image.nodes.val, n.id = t → Absent sentBits x (descriptor n) payload.val)
    (run : step HPCC SPRAY PORTS x node parent before = ok (.Ok (), y, out)) :
    ∃ s, let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s
      (hosts sentBits x)[node.state_slot.val]? = some R ∧ R.busy = none ∧
      ((∃ seq N z, seq.val = R.cursor ∧ Shifted sentBits x z node.state_slot.val N ∧
        Took sentBits HPCC SPRAY PORTS x z node parent before out seq R N ∧ AfterStamp x.has_selective_roce parent.key.time_ns N.busy z y) ∨
        ∃ (place class' : Usize) (link : image.HostPfcState) (x1 x2 : Rust) (mid : alloc.vec.Vec event.Event)
            (outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)),
          takes R.rest.net R.rest.state (Row.seen x R) = some (.sender place.val) ∧ s.pfc = some link ∧
          (∃ k : CardSpec.Class, class'.val = k.val ∧ place.val ∈ (card link).waiting k) ∧ x1.packets = x.packets ∧
          Framed x x1 (UScalar.cast .Usize node.state_slot) s { s with tx_ready_pending := false } ∧
          scalar.host.pair.TransitionState.host_frame SPRAY x1 node parent place class' before = ok (.Ok (), x2, mid) ∧
          serve HPCC SPRAY PORTS x2 node parent (UScalar.cast .Usize node.state_slot) 0#usize mid none = ok (.Ok (), y, out, outbound)) := by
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
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  generalize slotAt : UScalar.cast .Usize node.state_slot = slot at run slotted ⊢
  obtain ⟨⟨r, x1⟩, ask, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok chosen =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨s, idle, kept, F, agree, queue, sender⟩ := chosen_at store (by rw [slotted]; exact seats) ask
  let R : Row Kept := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s
  have old : (hosts sentBits x)[node.state_slot.val]? = some R := by
    have at' := row_at (sentBits := sentBits) F.read
    rwa [slotted] at at'
  have free : R.busy = none := by simp only [R, row, idle]; rfl
  have asks : takes R.rest.net R.rest.state (Row.seen x R) = chosen.map choice := by
    rw [agree, show Row.seen x R = seenOf x s.queue.contents from seen_row x s]
    exact takes_erase ..
  refine ⟨s, old, free, ?_⟩
  cases chosen with
  | none =>
    cases same run
    have own := hosts_set (sentBits := sentBits) F.states F.indices F.segments F.net
    rw [slotted] at own
    refine .inl ⟨s.next_origin_seq, _, y, rfl, ⟨own, ?_, by rw [F.switches, F.net]; exact single, F.timers, F.whole, F.net, F.choices, F.calm⟩,
      .idle free asks (by simp only [row]; rfl) kept rfl
        (funext fun m => funext fun p => held_host (slot := node.state_slot.val) (t := s) (t' := { s with tx_ready_pending := false })
          (by simpa [slotted] using F.read) (by simpa [slotted] using F.states) F.switches (fun _ _ => rfl) (fun _ _ => rfl)) F.silent,
      by change AfterStamp _ _ (s.in_service.map _) _ _; rw [idle]; exact .empty _ _ (by rw [kept]; exact store)⟩
    change y.switch_states.val.mapIdx (SwitchArm.row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image) = _
    rw [F.switches, F.bytes, F.orders, F.net]; rfl
  | some c =>
  cases c with
  | Queue i id =>
    obtain ⟨⟨r, x2⟩, turn, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    -- `serve` is the rest of the shipped arm term by term. Without the limit, Lean does not find a difference but runs
    -- out of time.
    replace run : serve HPCC SPRAY PORTS x2 node parent slot i before none = ok (.Ok (), y, out, outbound) := by
      unfold serve; with_reducible_and_instances exact run
    obtain ⟨s1, kept2, F2⟩ := round_at (by rw [kept]; exact store) turn
    obtain rfl := Option.some.inj (F.now.symm.trans F2.read)
    have seen1 : seenAt x1 id = seenAt x id := by simp only [seenAt, packets, kept]
    rw [seen1] at F2
    obtain ⟨first, at'⟩ := queue i id rfl
    obtain ⟨seq, N, payload, e, link, target, arrival, departure, last, via, _, cursor, at2, z, shifted, sent, stamp⟩ :=
      served (sentBits := sentBits) slotted whole single ordinary store idle (F.trans F2) (kept2.trans kept) (rounded_records _ _)
        (unique R old) (fun {payload e link via t} at' stored named choice path source _ =>
          ⟨fun _ => host, apart (i := i.val) old asks (by simp [R, row, Row.queue, at']) stored named choice path source⟩) run
    obtain rfl : id = payload := Option.some.inj (at'.symm.trans at2)
    have pick : picked R.rest (Row.seen x R) = some i.val := by
      have asks : takes R.rest.net R.rest.state (Row.seen x R) = some .queue := asks
      rw [picked, ite_eq_left asks, show Row.seen x R = seenOf x s.queue.contents from seen_row x s, ← first]
      change firstOf x.image (unrecorded s.pfc) _ = _
      rcases s.pfc with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl
    have seen : seenAt x id = some (resident e).seen := by simp only [seenAt, sent.stored, Option.map_some]
    rw [seen, ← billed_unrecorded, ← rounded_unrecorded] at sent
    exact .inl ⟨seq, N, z, cursor, shifted, .serve pick sent, by rw [sent.after]; exact stamp⟩
  | Sender place class' =>
    obtain ⟨⟨r, x2, mid⟩, frame, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨link, is, waits⟩ := sender place class' rfl
    replace run : serve HPCC SPRAY PORTS x2 node parent slot 0#usize mid none = ok (.Ok (), y, out, outbound) := by
      unfold serve; with_reducible_and_instances exact run
    exact .inr ⟨place, class', link, x1, x2, mid, outbound, asks, is, waits, kept, F, frame, run⟩

end DispatchProof.HostArm
