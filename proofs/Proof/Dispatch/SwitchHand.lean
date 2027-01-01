import Proof.Dispatch.SwitchLeave

/-! # What a departing packet takes to the next LP

A reply with SACK blocks gives them to the next LP, and a port with telemetry stamps its packet. Neither
changes a row, but for the byte counter of the port. `left_over` reads both and the launch behind them. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf)
open HostArm.SackTable (carries)
open scoped HostArm

variable {sentBits : SentBits}

/-- A call that changes no row leaves a switch with the same row. -/
theorem same_row {x y : Rust} {slot : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}
    (same : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch)
    (bytes : y.switch_queue_bytes = x.switch_queue_bytes) (orders : y.switch_pfc_orders = x.switch_pfc_orders)
    (net : y.image = x.image)
    (read : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q]) :
    ∃ s' q', y.switch_states.val[slot]? = some s' ∧ s'.queues.val = [q'] ∧ erase q' = erase q ∧
      (waitingPackets q').map (·.val) = (waitingPackets q).map (·.val) ∧
      row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s' =
        row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s := by
  have here := (congrArg (·[slot]?) same).trans (row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) read)
  change (y.switch_states.val.mapIdx (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image))[slot]? = _ at here
  rw [List.getElem?_mapIdx, bytes, orders, net] at here
  obtain ⟨s', at', eq⟩ := Option.map_eq_some_iff.mp here
  have size := congrArg (fun r : Row Kept => r.rest.queues.length) eq
  obtain ⟨q', one⟩ := List.length_eq_one_iff.mp (show s'.queues.val.length = 1 by simpa [row, lone] using size)
  refine ⟨s', q', at', one, ?_, ?_, eq⟩
  · have := congrArg (fun r : Row Kept => r.rest.queues) eq
    simpa [row, one, lone, Row.queue, portRow] using this
  · have := congrArg Row.queue eq
    simpa [row, one, lone, Row.queue, portRow] using this

/-- Two controls that differ in their tables have the same telemetry, up to its records. -/
theorem int_erased {q q' : image.SwitchQueueState} (same : erase q' = erase q) :
    (intOf q'.pfc).map bared = (intOf q.pfc).map bared := by
  have := congrArg (fun q : image.SwitchQueueState => intOf q.pfc) same
  simpa only [erase, intOf_unrecorded] using this

/-- The stamp does not read the records of the port. -/
theorem gauged_bared (int : Option hpcc.SwitchIntState) (first : Option Bool) (waiting : Option U64)
    (packet : image.PacketDescriptor) (now : U64) (record : Option Hops) :
    gauged (int.map bared) first waiting packet now record = gauged int first waiting packet now record := by
  cases int <;> rfl

/-- A launch uses a link of its own LP. -/
private theorem launch_link {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {packet : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    (run : scalar.switch.TransitionState.launch HPCC x node parent port packet target none = ok (.Ok suffix, y, bag)) :
    ∃ link, linkOf x.image port.egress_link = some link ∧ link.source = node.id := by
  unfold scalar.switch.TransitionState.launch at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok link =>
  kept run
  obtain ⟨other, differ, run⟩ := bound run
  cases other with
  | true => cases (Prod.mk.inj (same run)).1
  | false => exact ⟨link, HostArm.link_found look, DispatchProof.Route.same_node differ⟩

/-- The table of an LP is written in place, and the image stays. -/
private theorem live_image {bit : Bool} {x : Rust} {n : image.NodeDescriptor} {r back}
    (run : scalar.sack.TransitionState.live_sack x n bit = ok (r, back)) : ∀ t, (back t).image = x.image := by
  unfold scalar.sack.TransitionState.live_sack at run
  obtain ⟨slot, _, run⟩ := bound run
  cases slot with
  | Err e => cases same run; exact fun _ => rfl
  | Ok slot =>
  dsimp only at run
  cases kind : n.kind <;> rw [kind] at run <;> dsimp only at run
  · obtain ⟨⟨o, put⟩, _, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run; exact fun _ => rfl
    | some p =>
    split at run <;> obtain ⟨⟨o, put⟩, _, run⟩ := bound run <;> cases o
    all_goals first
      | (cases same run; exact fun _ => rfl)
      | (obtain ⟨_, _, run⟩ := bound run; cases same run; exact fun _ => rfl)
  · obtain ⟨⟨s, put⟩, _, run⟩ := bound run
    obtain ⟨⟨q, putQ⟩, _, run⟩ := bound run
    obtain ⟨egress, scheduler, capacity, mark, control, waiting, serving, wake⟩ := q
    rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> first
      | (cases same run; exact fun _ => rfl)
      | (obtain ⟨_, _, run⟩ := bound run; cases same run; exact fun _ => rfl)

/-- The blocks of a reply change no image. -/
theorem forwards_image {TRIM : Bool} {x w : Rust} {node : image.NodeDescriptor} {packet : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError} (pass : Forwards TRIM x w node target packet) :
    w.image = x.image := by
  unfold Forwards HostArm.SackTable.Pass at pass
  split at pass
  swap
  · rw [pass]
  split at pass
  swap
  · rw [pass]
  unfold scalar.sack.TransitionState.forward_sack at pass
  dsimp only at pass
  split at pass
  swap
  · rw [← (Prod.mk.inj (same pass)).2]
  cases target with
  | Err e => rw [← (Prod.mk.inj (same pass)).2]
  | Ok t =>
  dsimp only at pass
  obtain ⟨_, _, pass⟩ := bound pass
  obtain ⟨⟨r, z⟩, take, pass⟩ := bound pass
  have first : z.image = x.image := by
    unfold scalar.sack.TransitionState.take_sack at take
    obtain ⟨⟨r', back⟩, live, take⟩ := bound take
    have keep := live_image live
    cases r' with
    | Err e => cases same take; exact keep _
    | Ok t =>
      obtain ⟨⟨o, next⟩, _, take⟩ := bound take
      obtain ⟨_, _, take⟩ := bound take
      cases same take; exact keep _
  cases r with
  | Err e => stopped pass
  | Ok v =>
  kept pass
  obtain ⟨r, _, pass⟩ := bound pass
  cases r with
  | Err e => stopped pass
  | Ok n =>
  kept pass
  obtain ⟨⟨r, u⟩, put, pass⟩ := bound pass
  have second : u.image = z.image := by
    simp only [scalar.sack.TransitionState.put_sack, image.SackReply.is_bitmap, bind_ok] at put
    obtain ⟨⟨r', back⟩, live, put⟩ := bound put
    have keep := live_image live
    cases r' with
    | Err e => cases same put; exact keep _
    | Ok t =>
      obtain ⟨⟨o, next⟩, _, put⟩ := bound put
      cases o <;> cases same put <;> exact keep _
  cases r with
  | Err e => stopped pass
  | Ok _ =>
  kept pass
  cases same pass
  exact second.trans first

/-- **The launch with its handovers.** `x` is the state before the packet's SACK blocks leave, and `v` the
    state after the launch. The telemetry `left` is computed in `x`. -/
theorem left_over {HPCC TRIM : Bool} {x w v : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {packet : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    (whole : x.local_node = none) (single : Routing.Inventory x.image x.switch_states.val)
    (ordinary : HPCC = true → Routing.adaptive x.image = false)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (home : port.state_slot.val = node.state_slot.val) (switch : node.kind = .Switch)
    (zero : port.queue_slot.val = 0) (gone : packet.id.val ∉ (waitingPackets q).map (·.val))
    (absent : ∀ t, target = .Ok t → ∀ link, linkOf x.image port.egress_link = some link → link.source = node.id → ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent sentBits x (descriptor n) packet.id.val)
    (pass : Forwards TRIM x w node target packet)
    (run : scalar.switch.TransitionState.launch HPCC w node parent port packet target none = ok (.Ok suffix, v, bag)) :
    (∃ link arrival departure, linkOf x.image port.egress_link = some link ∧ link.source = node.id ∧
      link.arrival_time_ns parent.key.time_ns packet.size_bytes = ok (.Ok arrival) ∧
      U64.checked_sub arrival link.propagation_ns = some departure ∧
      suffix = .Service packet.id departure arrival target) ∧ ((∃ t, target = .Ok t) ∨ v = x) ∧
    ∀ t, target = .Ok t → ∃ left, Departed sentBits x v port.state_slot.val s q t packet.id.val left ∧
      left = gauged (if HPCC then intOf q.pfc else none) (begins x.image port.egress_link packet)
        (x.switch_queue_bytes.val[port.state_slot.val]?.bind (·.val[0]?)) packet parent.key.time_ns
        (recordIn (recordsOf q.pfc) packet.id.val) ∧
      (left = none → (if HPCC then intOf q.pfc else none) = none) ∧
      (TRIM = true → carries packet.kind = true → ∃ n ∈ x.image.nodes.val, n.id = t ∧
        ∃ r, replyIn (optionsOf q.pfc) packet.id.val = some r ∧ (HostArm.held v (descriptor n) packet.id.val).read (HostArm.SackTable.tagged r) = some r) := by
  by_cases sends : TRIM = true ∧ carries packet.kind = true ∧ ∃ t, target = .Ok t
  swap
  · have still : w = x := by
      cases TRIM with
      | false => exact pass
      | true =>
        simp only [Forwards, HostArm.SackTable.Pass, ite_true] at pass
        split at pass
        · rename_i on
          cases target with
          | Ok t => exact absurd ⟨rfl, on, t, rfl⟩ sends
          | Err e =>
            simp only [scalar.sack.TransitionState.forward_sack, whole, core.option.Option.is_none, Option.isNone_none, ite_true] at pass
            exact ((Prod.mk.inj (same pass)).2).symm
        · exact pass
    subst still
    obtain ⟨times, went⟩ := launched_int (q := q) (fun _ => ⟨s, read, by rw [lone, zero]; rfl⟩) run
    refine ⟨times, went.elim (fun h => .inr h.1) (fun ⟨t, aim, _⟩ => .inl ⟨t, aim⟩), fun t aim => ?_⟩
    obtain ⟨left, D, is, quiet, _⟩ := departed (sentBits := sentBits) (HPCC := HPCC) (node := node.id) (target := t)
      (now := parent.key.time_ns) (bag := bag) whole single ordinary read lone zero gone (by
        obtain ⟨link, _, _, linked, source, _⟩ := times
        exact absent t aim link linked source) (by
        rcases went with ⟨eq, quiet⟩ | ⟨t', aim', on, int, run⟩
        · exact .inl ⟨eq, quiet t aim⟩
        · obtain rfl := core.result.Result.Ok.inj (aim.symm.trans aim')
          exact .inr ⟨on, int, run⟩)
    exact ⟨left, D, is, quiet, fun on carry => absurd ⟨on, carry, t, aim⟩ sends⟩
  obtain ⟨rfl, carry, t, rfl⟩ := sends
  have absent : ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent sentBits x (descriptor n) packet.id.val := by
    obtain ⟨link, linked, source⟩ := launch_link run
    exact absent t rfl link (forwards_image pass ▸ linked) source
  simp only [Forwards, HostArm.SackTable.Pass, carry, ite_true] at pass
  -- The reply leaves the table of the port and enters the one of the next LP.
  have away : HostArm.Absent sentBits x (descriptor node) packet.id.val := by
    obtain ⟨id, k, slot⟩ := node
    dsimp only at switch home
    subst switch
    intro (r : Row Kept) found
    have mine := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) read
    rw [home] at mine
    obtain rfl := Option.some.inj (found.symm.trans mine)
    simpa [row, lone, Row.queue, portRow] using gone
  have here : ∀ p, HostArm.held x (descriptor node) p = SideRecords.port (recordIn (recordsOf q.pfc) p) (replyIn (optionsOf q.pfc) p) := by
    intro p
    have kind : (descriptor node).kind = .switch := by simp only [descriptor, switch]; rfl
    have slot : (descriptor node).stateSlot = port.state_slot.val := home.symm
    simp only [HostArm.held, kind, slot, read, Option.bind_some, lone, List.head?_cons]
  obtain ⟨n, mem, aim, z, r, src, dst⟩ := HostArm.SackTable.forwarded whole single away absent pass
  obtain ⟨hz, sz, rfl, form⟩ := src.fields
  obtain ⟨hw, sw, rfl, form'⟩ := dst.fields
  have rows := dst.switches.trans src.switches
  obtain ⟨s', q', read', lone', shape, waits, same⟩ := same_row (x := x) rows rfl rfl rfl read lone
  obtain ⟨times, went⟩ := launched_int (q := q') (fun _ => ⟨s', read', by rw [lone', zero]; rfl⟩) run
  refine ⟨times, .inl ⟨t, rfl⟩, fun t' aim' => ?_⟩
  obtain rfl := core.result.Result.Ok.inj aim'
  obtain ⟨left, D, is, quiet, replies⟩ := departed (sentBits := sentBits) (HPCC := HPCC) (node := node.id) (target := t)
    (x := { x with hosts := hw, switch_states := sw })
    (now := parent.key.time_ns) (bag := bag) whole dst.single ordinary read' lone' zero (waits ▸ gone)
    (fun n mem eq => (absent n mem eq).same (dst.rows.trans src.rows) rows) (by
      rcases went with ⟨eq, quiet⟩ | ⟨t', aim', on, int, run⟩
      · exact .inl ⟨eq, quiet t rfl⟩
      · obtain rfl := core.result.Result.Ok.inj aim'
        exact .inr ⟨on, int, run⟩)
  have ints := int_erased shape
  have moved : ∀ m p, HostArm.held { x with hosts := hw, switch_states := sw } m p = HostArm.held x m p ∨
      p = packet.id.val ∧ (HostArm.At m .switch port.state_slot.val ∨
        ∃ n ∈ x.image.nodes.val, n.id = t ∧ HostArm.At m (descriptor n).kind (descriptor n).stateSlot) := by
    intro m p
    rcases dst.others m p with same | ⟨eq, loc⟩
    · rcases src.others m p with old | ⟨eq, kind, slot⟩
      · exact .inl (same.trans old)
      · exact .inr ⟨eq, .inl ⟨kind.trans (by simp only [descriptor, switch]; rfl), slot.trans home.symm⟩⟩
    · exact .inr ⟨eq, .inr ⟨n, mem, aim, loc⟩⟩
  have records : ∀ m p, (HostArm.held { x with hosts := hw, switch_states := sw } m p).1 = (HostArm.held x m p).1 := by
    intro m p
    have first : (HostArm.held { x with hosts := hz, switch_states := sz } m p).1 = (HostArm.held x m p).1 := by
      rcases src.others m p with old | ⟨rfl, kind, slot⟩
      · rw [old]
      · rw [held_at _ kind slot, held_at _ kind slot, src.telemetry]
    refine Eq.trans ?_ first
    rcases dst.others m p with old | ⟨rfl, kind, slot⟩
    · rw [old]
    · rw [held_at _ kind slot, held_at _ kind slot, dst.telemetry]
  have same' : recordIn (recordsOf q'.pfc) packet.id.val = recordIn (recordsOf q.pfc) packet.id.val := by
    have now := records (descriptor node) packet.id.val
    have kind : (descriptor node).kind = .switch := by simp only [descriptor, switch]; rfl
    have slot : (descriptor node).stateSlot = port.state_slot.val := home.symm
    rw [here] at now
    simpa only [HostArm.held, kind, slot, read', Option.bind_some, lone', List.head?_cons, SideRecords.port] using now
  have ints' : (if HPCC then intOf q'.pfc else none).map bared = (if HPCC then intOf q.pfc else none).map bared := by
    cases HPCC <;> [rfl; exact ints]
  obtain ⟨hv, sv, rfl, form''⟩ := D.fields
  refine ⟨left, { fields := ⟨_, _, rfl, form''.trans (form'.trans form)⟩, hosts := D.hosts.trans (dst.rows.trans src.rows)
                  single := D.single, port := ?_, records := fun m p => ?_, handed := D.handed }, ?_, fun no => ?_, fun _ _ => ?_⟩
  · refine D.port.trans ?_
    change (sw.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set _ _ = _
    rw [show sw.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) = _ from rows]
    have eq : ∀ {R R' : Row Kept} {e e'}, R = R' → e = e' →
        { R with rest := { R.rest with queues := [counted (left.map Prod.fst) e] } } =
          { R' with rest := { R'.rest with queues := [counted (left.map Prod.fst) e'] } } := by
      rintro _ _ _ _ rfl rfl; rfl
    exact congrArg (List.set _ _) (eq same shape)
  · rcases D.records m p with same | there
    · rcases moved m p with old | there
      · exact .inl (same.trans old)
      · exact .inr there
    · exact .inr there
  · rw [is, same', ← gauged_bared, ints', gauged_bared]
  · have := quiet no
    rw [this] at ints'
    exact Option.map_eq_none_iff.mp ints'.symm
  · exact ⟨n, mem, aim, r, by have := src.was; rwa [here, SideRecords.read_port] at this,
      by rw [replies, dst.now]⟩

end DispatchProof.SwitchReady
