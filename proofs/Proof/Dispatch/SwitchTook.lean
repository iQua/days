import Proof.Dispatch.SwitchTelemetry

/-! # The effect of `switch_tx_ready` on the rows

`serve_took` reads the whole call once: what `serve` did to the port, the launch
with its telemetry, and the children. Each way to serve supplies only what
`serve` did. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (nodes frameOf joined)
open HostArm (linkOf pathVia decodes Paths Carried without shown_erase)
open scoped HostArm

/-- The host rows of the arms: `HostArm.lean`'s. -/
abbrev H := HostArm.Kept

variable {sentBits : SentBits}

/-- One switch row changes, and no host row. -/
structure Moved (sentBits : SentBits) (x y : Rust) (slot : Nat) (R N : Row Kept) : Prop where
  old : ((hostStorage sentBits).rows x .switch)[slot]? = some R
  new : (hostStorage sentBits).rows y .switch = ((hostStorage sentBits).rows x .switch).set slot N
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  hosts : HostArm.hosts sentBits y = HostArm.hosts sentBits x
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  paths : KeepsPaths x y
  calm : HostArm.Calm x y

/-- **A switch port** under `policy`. With HPCC the port counts the bytes that
    leave, and a record goes to the next LP. `other` is the host's part. -/
def switchPort (HPCC : Bool) (carried : Carried) (via : Paths) (policy : Policy) (other : Port (Role H)) : Port (Role H) where
  pick k := match k with
    | .host => other.pick .host
    | .switch => fun kept _ queue seen => policy.pick kept queue seen
  path k := match k with
    | .host => other.path .host
    | .switch => fun kept packet => wayOut (via packet.id) kept packet
  start k := match k with
    | .host => other.start .host
    | .switch => (counting HPCC policy).start
  hands k := match k with
    | .host => other.hands .host
    | .switch => fun kept seen i v => handsOver HPCC carried kept seen i v ∧ policy.owes kept seen i v.parent
  ahead k := match k with
    | .host => other.ahead .host
    | .switch => fun kept seen i a seq => (policy.sends kept seen i a seq).map (·.1)

/-- **What a token does at a switch port** under `policy`. -/
inductive Took (sentBits : SentBits) (HPCC SPRAY : Bool) (policy : Policy) (x y : Rust)
    (node : image.NodeDescriptor) (parent : event.Event) (before out : alloc.vec.Vec event.Event)
    (slot : Nat) (R N : Row Kept) : Prop
  | idle (moved : Moved sentBits x y slot R N) (free : R.busy = none)
      (nothing : policy.pick R.rest R.queue (seenIn x R.queue) = none)
      (after : N = { R with wake := false }) (packets : y.packets = x.packets) (none : out = before)
      (records : ∀ m p, HostArm.held y m p = HostArm.held x m p)
      (silent : ledger y = ledger x)
  | serve {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
      {link : image.LinkDescriptor} {target : event.NodeId} {arrival departure first cursor last : U64}
      {way : Option spray.DecodedPath} {mid : alloc.vec.Vec event.Event}
      {frame : Option (Recorded × image.PacketDescriptor)}
      (moved : Moved sentBits x y slot R N) (free : R.busy = none)
      (picks : policy.pick R.rest R.queue (seenIn x R.queue) = some i)
      (at' : R.queue[i]? = some payload.val) (fits : i ≤ Usize.max)
      (after : N = { queue := R.queue.eraseIdx i, busy := some payload.val
                     sent := sentBits .switch slot payload.val, wake := false
                     departed := R.departed, cursor := last.val
                     rest := (counting HPCC policy).start R.rest (seenIn x R.queue) i parent })
      (stored : packets x payload.val = some e) (named : e.descriptor.id = payload)
      (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
      (sends : policy.sends R.rest (seenIn x R.queue) i parent first = frame)
      (novel : ∀ f ∈ frame, packets x f.1.event.payload.val = none)
      (table : packets y = joined parent (fun p => if p = payload.val then
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p) frame)
      (source : link.source = node.id)
      (choice : decodes SPRAY x e.descriptor = ok way)
      (path : wayOut way R.rest e.descriptor = some (link, target))
      (arrives : link.arrival_time_ns parent.key.time_ns e.descriptor.size_bytes = ok (.Ok arrival))
      (departs : U64.checked_sub arrival link.propagation_ns = some departure)
      (started : R.cursor = first.val)
      (prior : Batch parent first before (frame.map (·.1)).toList cursor mid)
      (send : scalar.pfc.egress.Suffix.emit (.Service payload departure arrival (.Ok target)) parent
        cursor mid = ok (.Ok (), last, out))
      (records : ∀ m p, HostArm.held y m p = HostArm.held x m p ∨ p = payload.val ∧ (HostArm.At m .switch slot ∨
        ∃ n ∈ x.image.nodes.val, n.id = target ∧ HostArm.At m (descriptor n).kind (descriptor n).stateSlot))
      (handed : HPCC = true →
        (∀ q int, R.rest.queues = [q] → intOf q.pfc = some int →
          departing R.rest (seenIn x R.queue) i parent.key.time_ns ≠ none) ∧
        ∀ int hops, departing R.rest (seenIn x R.queue) i parent.key.time_ns = some (int, some hops) →
          ∃ n ∈ x.image.nodes.val, n.id = target ∧ HostArm.held y (descriptor n) payload.val = some hops)
      (settled : policy.owes R.rest (seenIn x R.queue) i parent)
      (silent : ledger y = ledger x)

/-- A changed entry changes its own image. -/
theorem mapped_set {α β : Type} {f : Nat → α → β} {l : List α} {i : Nat} {a : α} :
    (l.set i a).mapIdx f = (l.mapIdx f).set i (f i a) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : i = j
  · subst here
    by_cases fits : i < l.length <;> simp [fits]
  · simp only [here, ite_false]

/-- A changed switch state changes its own row. -/
theorem moved_of {x y : Rust} {slot : Nat} {s s' : image.SwitchState}
    (read : x.switch_states.val[slot]? = some s)
    (states : y.switch_states.val = x.switch_states.val.set slot s')
    (bytes : ∀ i, i ≠ slot → y.switch_queue_bytes.val[i]? = x.switch_queue_bytes.val[i]?)
    (orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i)
    (one : s'.queues.val.length = 1)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (hosts' : y.hosts = x.hosts) (timers : y.superseded_timers = x.superseded_timers)
    (whole : y.local_node = x.local_node) (net : y.image = x.image) (paths : KeepsPaths x y)
    (calm : HostArm.Calm x y) :
    Moved sentBits x y slot (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s)
      (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image slot s') where
  old := row_at read
  new := by
    change y.switch_states.val.mapIdx (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image) =
      (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot _
    rw [states, mapped_set]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases here : slot = i
    · simp [here]
    · simp only [here, ite_false]
      refine congrArg (Option.map · _) (funext fun t => ?_)
      simp only [row, bytes i (Ne.symm here), orders i (Ne.symm here), net]
  single := by
    intro t mem
    rw [states] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact single t old
    · exact one
  hosts := HostArm.hosts_agree _ _ hosts' calm.ledger net
  timers := timers
  whole := whole
  net := net
  paths := paths
  calm := calm

theorem set_found {α : Type} {l : List α} {i j : Nat} {a b : α} (at' : (l.set i a)[j]? = some b) :
    b = a ∨ l[j]? = some b := by
  rw [List.getElem?_set] at at'
  split at at'
  · split at at'
    · exact .inl (Option.some.inj at').symm
    · cases at'
  · exact .inr at'

/-- A packet that left the row waits nowhere it did not wait before. -/
theorem Moved.absent {x y : Rust} {slot : Nat} {R N : Row Kept} (M : Moved sentBits x y slot R N) {p : Nat}
    (gone : p ∉ N.queue) {n : NodeDescriptor} (absent : HostArm.Absent sentBits x n p) :
    HostArm.Absent sentBits y n p := by
  obtain ⟨id, k, place⟩ := n
  cases k with
  | host => exact fun r found => absent r ((congrArg (·[place]?) M.hosts).symm.trans found)
  | switch =>
    intro (r : Row Kept) found
    have rows : (hostStorage sentBits).rows y .switch =
        List.set (α := Row Kept) ((hostStorage sentBits).rows x .switch) slot N := M.new
    have found : (List.set (α := Row Kept) ((hostStorage sentBits).rows x .switch) slot N)[place]? = some r :=
      (congrArg (fun l : List (Row Kept) => l[place]?) rows).symm.trans found
    rcases set_found found with rfl | found
    · exact gone
    · exact absent r found

/-- **The next LP does not hold the packet that goes there**, for each packet that waits at
    `node`: its course visits each LP once. -/
def Ahead (sentBits : SentBits) (SPRAY : Bool) (x : Rust) (node : image.NodeDescriptor) : Prop :=
  ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {way : Option spray.DecodedPath} {link : image.LinkDescriptor} {t : event.NodeId},
    ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some R → R.queue[i]? = some payload.val →
    packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok way →
    wayOut way R.rest e.descriptor = some (link, t) → link.source = node.id →
    ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent sentBits x (descriptor n) payload.val

/-! ## The telemetry of a start -/

/-- The stamp does not read the records of the port. -/
theorem gauged_bared (int : Option hpcc.SwitchIntState) (first : Option Bool) (waiting : Option U64)
    (packet : image.PacketDescriptor) (now : U64) (record : Option Hops) :
    gauged (int.map bared) first waiting packet now record = gauged int first waiting packet now record := by
  cases int <;> rfl

/-- **The telemetry that the policy computes is the one of the launch.** -/
theorem departing_gauged {x : Rust} {R : Row Kept} {q : image.SwitchQueueState} {i : Nat} {t : Option Nat}
    {packet : image.PacketDescriptor} {now : U64} {egress : event.LinkId} {waits : Option (alloc.vec.Vec U64)}
    (queues : R.rest.queues = [erase q]) (link : q.egress_link = some egress) (onNet : R.rest.net = x.image)
    (seen : (seenIn x R.queue)[i]? = some (some (t, { packet with ecn_marked := false })))
    (bytes : charged R.rest.bytes (seenIn x R.queue) i = waits)
    (records : R.rest.records packet.id.val = recordIn (recordsOf q.pfc) packet.id.val) :
    departing R.rest (seenIn x R.queue) i now =
      gauged (intOf q.pfc) (begins x.image egress packet) (waits.bind (·.val[0]?)) packet now
        (recordIn (recordsOf q.pfc) packet.id.val) := by
  have link' : (erase q).egress_link = some egress := link
  have int' : intOf (erase q).pfc = (intOf q.pfc).map bared := intOf_unrecorded _
  simp only [departing, queues, seen, Option.join_some, link', int', gauged_bared, onNet, bytes, Option.bind_some]
  rw [records]; rfl

/-- **The effect of a start**, from what it did to the port, its launch and what it published. -/
theorem started_took {HPCC SPRAY : Bool} {policy : Policy} {x x1 x2 x3 y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q q' : image.SwitchQueueState} {i : Nat}
    {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {suffix : scalar.pfc.egress.Suffix} {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {plan : U64 → Option (Recorded × image.PacketDescriptor)}
    (real : Real (hostStorage sentBits) x) (at' : x.switch_states.val[port.state_slot.val]? = some s)
    (lone : s.queues.val = [q]) (home : port.state_slot.val = node.state_slot.val) (zero : port.queue_slot.val = 0)
    (free : q.in_service = none) (link' : q.egress_link = some port.egress_link)
    (unique : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.Nodup)
    (ahead : Ahead sentBits SPRAY x node)
    (F : Started SPRAY x x1 port.state_slot.val s q q' port.egress_link i payload e target)
    (picks : policy.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) = some i)
    (start : policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
        (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent =
      { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i with
        queues := [erase q'], order := orderAt x1.switch_pfc_orders port.state_slot.val })
    (sends : ∀ first, policy.sends
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent
      first = plan first)
    (settled : policy.owes (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent)
    (note : Rowed x1 x2)
    (launch : scalar.switch.TransitionState.launch HPCC x2 node parent port e.descriptor target none =
      ok (.Ok suffix, x3, bag))
    (publishes : ∀ s', x3.image = x.image → x3.switch_states.val[port.state_slot.val]? = some s' →
      StoreProof.StoreInv StoreProof.payloadOf x3.packets →
      Published x3 y port.state_slot.val parent suffix before out s' (plan s'.next_origin_seq)) :
    ∃ R N, Took sentBits HPCC SPRAY policy x y node parent before out node.state_slot.val R N := by
  rw [← home]
  have old := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  obtain ⟨states1, bytes1, ps, orders1, probe, rfl⟩ := F.frame
  obtain ⟨mechanism, rfl⟩ := note
  obtain ⟨s', one, shape, written⟩ := F.states
  obtain ⟨w, b0, b1, w', atBytes, atByte, less, charge, bytesOut⟩ := F.bytes
  dsimp only at written bytesOut
  have fits := (List.getElem?_eq_some_iff.mp at').1
  have at1 : states1.val[port.state_slot.val]? = some s' := by rw [written, List.getElem?_set_self fits]
  have origin : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  have bytesFit := (List.getElem?_eq_some_iff.mp atBytes).1
  have at2 : bytes1.val[port.state_slot.val]? = some w' := by rw [bytesOut, List.getElem?_set_self bytesFit]
  have waits : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue[i]? =
      some payload.val := by rw [queueR, List.getElem?_map, F.at']; rfl
  have left' : q'.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).eraseIdx i := by
    rw [F.left, List.eraseIdx_map]
  have gone : payload.val ∉ q'.queue.contents.map (·.val) := by
    rw [left', ← queueR]
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp waits
    rw [← eq, ← List.Nodup.erase_getElem unique i inside]; exact unique.not_mem_erase
  -- The port after `serve`.
  let f := row sentBits bytes1 orders1 x.image
  have M : ∀ {z : Rust}, z.switch_states = states1 → z.switch_queue_bytes = bytes1 → z.switch_pfc_orders = orders1 →
      z.image = x.image → z.hosts = x.hosts → z.superseded_timers = x.superseded_timers →
      z.local_node = x.local_node → z.spray = x.spray → HostArm.Calm x z →
      Moved sentBits x z port.state_slot.val
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s)
        (f port.state_slot.val s') := by
    rintro z rfl rfl rfl net hosts timers whole spray calm
    have := moved_of (sentBits := sentBits) at' written
      (fun i ne => by rw [bytesOut, List.getElem?_set_ne (Ne.symm ne)]) F.orders (by rw [one]; rfl) real.single hosts
      timers whole net (.of net spray) calm
    rwa [net] at this
  have M2 := M (z := { x with
      switch_states := states1, switch_queue_bytes := bytes1, switch_pfc_orders := orders1, packets := ps
      pfc_service_probe := probe, mechanism_transitions := mechanism })
    rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
  have size : (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue)[i]? =
      some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
    simp only [seenIn, List.getElem?_map, waits, Option.map_some, F.stored]; rfl
  have counted' : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.bytes =
      some w := atBytes
  have charged' : charged (some w) (seenIn x
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i = some w' := by
    simp only [charged, size, atByte, less, Option.some.injEq]
    exact alloc.vec.Vec.ext _ _ (by simp [charge])
  have recordsR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.records =
      shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue
        (recordsOf q.pfc) := by simp [row, lone]
  -- The row after `serve` is the one that the policy computes, before the telemetry of the launch.
  have served : f port.state_slot.val s' =
      { queue := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.eraseIdx i
        busy := some payload.val, sent := sentBits .switch port.state_slot.val payload.val, wake := false
        departed := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).departed
        cursor := s.next_origin_seq.val
        rest := policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i
          parent } := by
    rw [start]
    have records := shown_erase (before := recordsOf q.pfc) (after := recordsOf q.pfc) (i := i)
      (packet := (e.sourceTime, { e.descriptor with ecn_marked := false }))
      (queue := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue)
      (by rw [waits, ← F.named]) unique (fun _ _ => rfl)
    have rest : ∀ kept : Kept, kept.bytes = some w → kept.records =
        shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue
          (recordsOf q.pfc) →
        leaving kept (seenIn x
          (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i =
        { kept with
          bytes := some w'
          records := shown ((q.queue.contents.map (·.val)).eraseIdx i) (recordsOf q.pfc) } := by
      intro kept one two
      unfold leaving
      rw [one, two, charged', size, Option.join_some, ← records, queueR]
    rw [rest _ counted' recordsR, queueR, shape]
    simp only [f, row, one, List.head?_cons, Option.map_some, Option.getD_some, Option.bind_some,
      Option.any_some, F.busy, F.wake, F.records, left', at2, List.map_cons, List.map_nil]
  -- The launch.
  have recorded : recordIn (recordsOf q'.pfc) e.descriptor.id.val = recordIn (recordsOf q.pfc) e.descriptor.id.val := by
    rw [F.records]
  obtain ⟨⟨link, arrival, departure, linked, source, arrives, departs, rfl⟩, went⟩ :=
    launched_int (s := s') (q := q') (by exact at1) one zero launch
  have clear : ∀ t, target = .Ok t → ∃ way, decodes SPRAY x e.descriptor = ok way ∧
      wayOut way (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
        e.descriptor = some (link, t) ∧
      ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent sentBits x (descriptor n) payload.val := by
    intro t aim
    obtain ⟨way, choice, path⟩ := F.step t link linked aim
    have path : wayOut way (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
        e.descriptor = some (link, t) := by
      have link'' : (erase q).egress_link = some port.egress_link := link'
      simp only [wayOut, queues, link'', Option.bind_some]
      exact path
    exact ⟨way, choice, path, ahead (home ▸ old) waits F.stored F.named choice path source⟩
  have depart := fun {t bag} (aim : target = .Ok t) run =>
    departed (sentBits := sentBits) (HPCC := HPCC) (x := { x with
        switch_states := states1, switch_queue_bytes := bytes1, switch_pfc_orders := orders1, packets := ps
        pfc_service_probe := probe, mechanism_transitions := mechanism })
      (y := x3) (node := node.id) (port := port) (target := t) (packet := e.descriptor) (now := parent.key.time_ns)
      (bag := bag) (s := s') (q := q') real.whole M2.single at1 one zero (by rw [F.named]; exact gone)
      (fun n mem eq => M2.absent (by rw [served]; rw [left', ← queueR] at gone; exact F.named ▸ gone)
        (by rw [F.named]; exact (clear t aim).choose_spec.2.2 n mem eq)) run
  obtain ⟨t, rfl, left, D, is, quiet⟩ : ∃ t, target = .Ok t ∧ ∃ left, Departed sentBits { x with
        switch_states := states1, switch_queue_bytes := bytes1, switch_pfc_orders := orders1, packets := ps
        pfc_service_probe := probe, mechanism_transitions := mechanism } x3 port.state_slot.val s' q' t
      e.descriptor.id.val left ∧ left = gauged (if HPCC then intOf q'.pfc else none)
        (begins x.image port.egress_link e.descriptor) (bytes1.val[port.state_slot.val]?.bind (·.val[0]?))
        e.descriptor parent.key.time_ns (recordIn (recordsOf q'.pfc) e.descriptor.id.val) ∧
      (left = none → (if HPCC then intOf q'.pfc else none) = none) := by
    rcases went with ⟨rfl, quiet⟩ | ⟨t, aim, on, int, run⟩
    · obtain ⟨_, _, _, _, _, _, emit, _⟩ := publishes s' rfl at1 F.store
      obtain ⟨t, aim⟩ := targeted emit
      exact ⟨t, aim, depart (bag := none) aim (.inl ⟨rfl, quiet t aim⟩)⟩
    · exact ⟨t, aim, depart aim (.inr ⟨on, int, run⟩)⟩
  obtain ⟨way, choice, path, _⟩ := clear t rfl
  obtain ⟨hs, ss, rfl, form⟩ := D.fields
  have ports : ss.val.mapIdx f = (states1.val.mapIdx f).set port.state_slot.val
      { f port.state_slot.val s' with
        rest := { (f port.state_slot.val s').rest with queues := [counted (left.map (·.1)) (erase q')] } } := D.port
  obtain ⟨s3, at3, row3⟩ : ∃ s3, ss.val[port.state_slot.val]? = some s3 ∧ f port.state_slot.val s3 =
      { f port.state_slot.val s' with
        rest := { (f port.state_slot.val s').rest with queues := [counted (left.map (·.1)) (erase q')] } } := by
    have := congrArg (·[port.state_slot.val]?) ports
    have inside : port.state_slot.val < (states1.val.mapIdx f).length := by
      rw [List.length_mapIdx]; exact (List.getElem?_eq_some_iff.mp at1).1
    simp only [List.getElem?_set_self inside, List.getElem?_mapIdx] at this
    obtain ⟨s3, at3, eq⟩ := Option.map_eq_some_iff.mp this
    exact ⟨s3, at3, eq⟩
  have cursor3 : s3.next_origin_seq = s.next_origin_seq := by
    have := congrArg Row.cursor row3
    exact (UScalar.eq_of_val_eq this).trans origin
  obtain ⟨mid, cursor, last, states2, ps2, prior, emit, novel, rfl, kept, joins, final⟩ :=
    publishes s3 rfl at3 F.store
  rw [cursor3] at prior novel joins
  rw [F.named] at emit
  dsimp only at final
  have novel : ∀ f ∈ plan s.next_origin_seq, packets x f.1.event.payload.val = none := by
    intro f mem
    have := (congrFun F.table f.1.event.payload.val).symm.trans (novel f mem)
    dsimp only at this
    split at this
    · cases this
    · exact this
  -- What the policy computes for the telemetry is what the launch did.
  have gauge : (if HPCC then departing
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i
      parent.key.time_ns else none) = left := by
    rw [is]
    cases HPCC with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [departing_gauged queues link' rfl size (by rw [counted', charged']) (by
        rw [recordsR]
        exact ite_eq_left (by rw [F.named]; exact List.mem_of_getElem? waits)), F.gauge, at2, F.records]
  have counts : (counting HPCC policy).start
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent =
      { policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i
          parent with queues := [counted (left.map (·.1)) (erase q')] } := by
    simp only [counting, gauge, start]
    cases left with
    | none => rfl
    | some v => rfl
  have rowN : row sentBits bytes1 orders1 x.image port.state_slot.val { s3 with next_origin_seq := last } =
      { f port.state_slot.val s3 with cursor := last.val } := rfl
  have singles : ∀ t ∈ states2.val, t.queues.val.length = 1 := by
    intro t mem
    rw [final] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact D.single t old
    · exact D.single s3 (List.mem_of_getElem? at3)
  have helds : ∀ m p, HostArm.held { x with
      hosts := hs, switch_states := states2, switch_queue_bytes := bytes1, switch_pfc_orders := orders1
      packets := ps2, pfc_service_probe := probe, mechanism_transitions := mechanism } m p = HostArm.held { x with
      hosts := hs, switch_states := ss, switch_queue_bytes := bytes1, switch_pfc_orders := orders1, packets := ps
      pfc_service_probe := probe, mechanism_transitions := mechanism } m p :=
    fun m p => HostArm.held_switch at3 final rfl fun _ _ => rfl
  refine ⟨_, _, .serve (i := i) (payload := payload) (e := e) (link := link) (target := t)
    (N := { f port.state_slot.val s3 with cursor := last.val })
    { old := M2.old
      new := ?_
      single := singles
      hosts := D.hosts.trans M2.hosts
      timers := rfl, whole := rfl, net := rfl, paths := .of rfl rfl, calm := ⟨rfl, rfl, form⟩ }
    (by simp [row, lone, free]) picks waits F.fits ?_ F.stored F.named kept (sends _) novel
    (joins.trans (congrArg (fun t => joined parent t (plan s.next_origin_seq)) F.table)) source choice path
    arrives departs rfl prior emit (fun m p => ?_) (fun on => ⟨fun q0 int one0 has none' => ?_, fun int hops dep => ?_⟩) settled rfl⟩
  · change states2.val.mapIdx f = _
    rw [final, mapped_set, ports, List.set_set]
    have := M2.new
    change states1.val.mapIdx f = _ at this
    rw [this]; exact List.set_set (α := Row Kept) ..
  · rw [row3, served, counts]
  · rw [helds]
    rcases D.records m p with same | ⟨same, there⟩
    · refine .inl (same.trans ?_)
      exact HostArm.held_switch at' written rfl fun _ _ => by
        simp only [one, lone, List.head?_cons, Option.bind_some, F.records]
    · exact .inr ⟨by rw [same, F.named], there⟩
  · have quiet := quiet (by rw [← gauge, on]; exact none')
    rw [on, ite_eq_left rfl, F.gauge] at quiet
    obtain rfl := List.singleton_inj.mp (queues.symm.trans one0)
    rw [show intOf (erase q).pfc = (intOf q.pfc).map bared from intOf_unrecorded _, quiet] at has
    cases has
  · obtain ⟨n, mem, aim, holds⟩ := D.handed int hops (by rw [← gauge, on]; exact dep)
    exact ⟨n, mem, aim, (helds _ _).trans (by rw [← F.named]; exact holds)⟩

/-- **The effect of the shipped arm** at a port without credits, from the effect
    of its `serve`. -/
theorem serve_took {HPCC SPRAY : Bool} {policy : Policy} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (free' : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      ∀ q, r.rest.queues = [erase q] → creditOf q.pfc = none)
    (serves : ∀ {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
      {served y}, x.switch_states.val[port.state_slot.val]? = some s → s.queues.val = [q] →
      port.state_slot.val = node.state_slot.val →
      port.queue_slot.val = 0 → q.egress_link = some port.egress_link →
      ((row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.Nodup ∧
        Named x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) →
      scalar.switch.TransitionState.serve HPCC SPRAY x node parent port = ok (.Ok served, y) →
      let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s
      q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
        (policy.pick R.rest R.queue (seenIn x R.queue)) (fun i u q' =>
          policy.start R.rest (seenIn x R.queue) i parent =
            { leaving R.rest (seenIn x R.queue) i with
              queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val } ∧
          (∀ first, policy.sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
          policy.owes R.rest (seenIn x R.queue) i parent) served)
    (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY policy x y node parent before out node.state_slot.val R N := by
  unfold step at run
  obtain ⟨⟨r, y', out', bag⟩, run, eq⟩ := bound run
  cases same eq
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨a, b⟩, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨home, zero, s, q, at', lone⟩ := port_found real.whole real.single port
  dsimp only at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  have old := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.queues = [erase q] := by
    simp [row, lone]
  have noCredit : image.SwitchLinkControl.credit_in HPCC q.pfc = ok none := by
    have := free' _ (home ▸ old) q queues
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [creditOf, image.SwitchLinkControl.credit_in]
  cases link' : q.egress_link with
  | none => rw [link'] at run; cases same run
  | some egress =>
  rw [link'] at run
  simp only [noCredit, bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false] at run
  obtain ⟨⟨r, x1⟩, serve, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨served, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  have holds := single _ (home ▸ old)
  have unique := holds.1
  obtain ⟨free, effect⟩ := serves (port := ⟨a, b, egress⟩) at' lone home zero link' holds serve
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  cases served with
  | none =>
    rw [← home]
    obtain ⟨nothing, s', states, one, shape, rfl, written⟩ := effect
    cases same run
    refine ⟨_, _, .idle (moved_of at' written (fun _ _ => rfl) (fun _ _ => rfl) (by rw [one]; rfl)
      real.single rfl rfl rfl rfl (.of rfl rfl) ⟨rfl, rfl, rfl⟩) (by simp [row, lone, free]) nothing ?_ rfl rfl
      (fun m p => HostArm.held_switch at' written rfl fun _ _ => by rw [one, lone]; rfl) rfl⟩
    rw [shape]
    simp [row, lone, one, erase]
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨start, sends, settled⟩, packet, F⟩ := effect
    dsimp only at run
    simp only [packet] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, x2⟩, note, run⟩ := bound run
    replace note := observed note
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨⟨r, x3, bag'⟩, send, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨suffix, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨⟨r, x4, sent⟩, publish, run⟩ := bound run
    cases same run
    exact started_took (port := ⟨a, b, egress⟩) real at' lone home zero free link' unique ahead F picks start sends settled note
      send fun s' net at2 inv => by rw [← net]; exact published at2 inv publish

/-- The effect at a port without PFC or credits that serves its head. -/
theorem head_took {HPCC SPRAY : Bool} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x)
    (plain : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Plain r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY heads x y node parent before out node.state_slot.val R N := by
  refine serve_took real single
    (fun r here q queues => by
    simpa only [erase, creditOf_unrecorded] using (plain r here _ queues).2.1) ?_ ahead run
  intro port s q served y at' lone home zero _ _ run
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  obtain ⟨noPfc, _, headed'⟩ :=
    plain _ (home ▸ row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at') (erase q) queues
  have noPfc : image.SwitchLinkControl.pfc_in HPCC q.pfc = ok none := by
    simp only [erase, pfcOf_unrecorded] at noPfc
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [pfcOf, image.SwitchLinkControl.pfc_in]
  have serves : scalar.scheduler_serves_head q.scheduler = ok true := by
    change servesHead (erase q) = true at headed'
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at headed'
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  unfold scalar.switch.TransitionState.serve at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  simp only [serves, noPfc, bind_ok, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ite_false, ite_true] at run
  obtain ⟨free, effect⟩ := served_head real.store at' lone zero run
  refine ⟨free, ?_⟩
  rw [← queueR] at effect
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨rfl, plan, order, shape⟩, packet, F⟩ := effect
    refine ⟨0, q', payload, e, picks, ⟨?_, fun _ => by rw [plan]; rfl, trivial⟩, packet, F⟩
    change leaving _ _ _ = _
    have same' : erase q' = erase q := by rw [shape]; rfl
    rw [same', ← queues, order]; rfl

end DispatchProof.SwitchReady
