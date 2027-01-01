import Proof.Dispatch.ServicePublication
import Proof.Dispatch.SwitchHand
import Proof.Dispatch.SwitchPause

/-! # The effect of `switch_tx_ready` on the rows

`serve_took` reads the whole call once: what `serve` did to the port, the launch
with its telemetry, and the children. Each way to serve supplies only what
`serve` did. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame (nodes frameOf joined)
open HostArm (linkOf pathVia decodes Paths Carried without shown_erase visible_erase SackTable.carries)
open scoped HostArm

/-- The host rows of the arms: `HostArm.lean`'s. -/
abbrev H := HostArm.Kept

variable {sentBits : SentBits}

/-- One switch row changes, and no host row. -/
structure Moved (sentBits : SentBits) (x y : Rust) (slot : Nat) (R N : Row Kept) : Prop where
  old : ((hostStorage sentBits).rows x .switch)[slot]? = some R
  new : (hostStorage sentBits).rows y .switch = ((hostStorage sentBits).rows x .switch).set slot N
  single : Routing.Inventory y.image y.switch_states.val
  hosts : HostArm.hosts sentBits y = HostArm.hosts sentBits x
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  paths : KeepsPaths x y
  calm : HostArm.Calm x y

/-! ## What the port decides for a packet that leaves -/

/-- The policy that marks the packet at position `i` as it leaves, and this packet. A port that trims does
    not mark a header. -/
def leavesBy (kept : Kept) (seen : List Seen) (i : Nat) : Option (model.EcnRampPolicy × image.PacketDescriptor) :=
  match kept.queues, seen[i]?.join with
  | [q], some (_, packet) =>
    if (trimOf q.pfc).isNone || EcnProof.data packet.kind then (atDeparture q.drop_mark).map (·, packet) else none
  | _, _ => none

/-- Whether the packet at position `i` gets its CE bit as it leaves: the decision on the bytes that `policy`
    leaves in the counter. -/
def marksLeaving (policy : Policy) (kept : Kept) (seen : List Seen) (i : Nat) (a : Raw) (slot : U64 := 0#u64) : Bool :=
  match leavesBy kept seen i, (policy.start kept seen i a).bytes.bind (·.val[0]?) with
  | some (ramp, packet), some behind => marksAt kept.net a.target behind packet ramp slot
  | _, _ => false

/-- An adaptive service must publish every selected request. An empty
    prefix is allowed exactly when no frame survives the sibling test. -/
def Confirmed (via : Paths) (k next : Kept) (line : List Seen) (i : Nat) (a : Raw)
    (frame : Option Recorded) : Prop :=
  Routing.adaptive k.net = true →
    frame.isSome = (AdaptiveProof.Publication.publishPlan next.queues (proposal via k line i a)).isSome

/-- **A switch port** under `policy`. With HPCC the port counts the bytes that
    leave, and a record goes to the next LP. With SACK the blocks of a reply go there. A port that marks at
    departure records the packet. `other` is the host's part. -/
def switchPort (HPCC TRIM : Bool) (carried : Carried) (via : Paths) (policy : Policy) (other : Port (Role H))
    (slot : Raw → Nat) : Port (Role H) where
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
    | .switch => fun kept seen i v => handsOver HPCC carried kept seen i v ∧
        (TRIM = true → ∀ p, seen[i]?.join = some p → SackTable.carries p.2.kind = true →
          HostArm.SackTable.Delivered (carried v.payload.val v.target.val) (kept.options v.payload.val)) ∧
        policy.owes kept seen i v.parent
  ahead k := match k with
    | .host => other.ahead .host
    | .switch => fun kept seen i a seq => (policy.sends kept seen i a seq).map (·.1)
  confirmed k := match k with
    | .host => other.confirmed .host
    | .switch => Confirmed via
  aheadAt k := match k with
    | .host => other.aheadAt .host
    | .switch => fun r j seen i a seq => (policy.shared r j (r.focus j) seen i a seq).map (·.1)
  departure k := match k with
    | .host => other.departure .host
    | .switch => @marksLeaving policy
  notes k := match k with
    | .host => other.notes .host
    | .switch => fun kept seen i => (leavesBy kept seen i).isSome
  sends k := match k with
    | .host => other.sends .host
    | .switch => fun seen _ => seen
  slot := slot
  focus k := match k with
    | .host => other.focus .host
    | .switch => Kept.focus
  install k := match k with
    | .host => other.install .host
    | .switch => Kept.install

/-- What a run knows of each port: the parts of its link control fit together, and a run without `TRIM` has no
    port that trims or marks at departure. -/
structure Fitted (TRIM : Bool) (kept : Kept) : Prop where
  mix : ∀ q, kept.queues = [q] → SwitchArm.Compatible q.pfc
  plain : TRIM = false → ∀ q, kept.queues = [q] → atDeparture q.drop_mark = none ∧ trimOf q.pfc = none

/-- The packet that leaves, with the CE bit that it has then. -/
def remarkedAt (packet : image.PacketDescriptor) (bit : Bool) : image.PacketDescriptor :=
  { packet with ecn_marked := packet.ecn_marked || bit }

/-- **What a token does at a switch port** under `policy`. -/
inductive TookOn (tag : U64) (placement : Prop) (sentBits : SentBits) (HPCC SPRAY TRIM : Bool) (policy : Policy) (x y : Rust)
    (node : image.NodeDescriptor) (parent : event.Event) (before out : alloc.vec.Vec event.Event)
    (slot : Nat) (R N : Row Kept) : Prop
  | idle (moved : placement) (free : R.busy = none)
      (nothing : policy.pick R.rest R.queue (seenIn x R.queue) = none)
      (after : N = Row.one R.queue R.busy R.sent false R.departed R.cursor R.rest) (packets : y.packets = x.packets) (none : out = before)
      (records : ∀ m p, HostArm.held y m p = HostArm.held x m p)
      (silent : ledger y = ledger x)
  | serve {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
      {link : image.LinkDescriptor} {target : event.NodeId} {arrival departure first cursor last : U64}
      {way : Option spray.DecodedPath} {mid : alloc.vec.Vec event.Event}
      {frame : Option (Recorded × image.PacketDescriptor)}
      (moved : placement) (free : R.busy = none)
      (picks : policy.pick R.rest R.queue (seenIn x R.queue) = some i)
      (at' : R.queue[i]? = some payload.val) (fits : i ≤ Usize.max)
      (after : N = Row.one (R.queue.eraseIdx i) (some payload.val)
        (sentBits .switch slot payload.val) false R.departed last.val
        ((counting HPCC policy).start R.rest (seenIn x R.queue) i parent))
      (stored : packets x payload.val = some e) (named : e.descriptor.id = payload)
      (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
      (sends : policy.sends R.rest (seenIn x R.queue) i parent first = frame)
      (novel : ∀ f ∈ frame, packets x f.1.event.payload.val = none)
      (table : packets y = joined parent (fun p => if p = payload.val then
        some { e with
          descriptor := remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i parent tag)
          resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p) frame)
      (lengths : saved y.packets = saved x.packets)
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
          ∃ n ∈ x.image.nodes.val, n.id = target ∧ (HostArm.held y (descriptor n) payload.val).1 = some hops)
      (sacked : TRIM = true → SackTable.carries e.descriptor.kind = true →
        ∃ n ∈ x.image.nodes.val, n.id = target ∧ ∃ r, R.rest.options payload.val = some r ∧
          (HostArm.held y (descriptor n) payload.val).read (HostArm.SackTable.tagged r) = some r)
      (settled : policy.owes R.rest (seenIn x R.queue) i parent)
      (wrote : Wrote (if (leavesBy R.rest (seenIn x R.queue) i).isSome then
        [.noted (remarkedAt e.descriptor (marksLeaving policy R.rest (seenIn x R.queue) i parent tag))] else []) x y)

/-- The whole row is the port at a switch with one queue. -/
abbrev Took (sentBits : SentBits) (HPCC SPRAY TRIM : Bool) (policy : Policy) (x y : Rust)
    (node : image.NodeDescriptor) (parent : event.Event) (before out : alloc.vec.Vec event.Event)
    (slot : Nat) (R N : Row Kept) :=
  TookOn 0#u64 (Moved sentBits x y slot R N) sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N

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
    (single : Routing.Inventory x.image x.switch_states.val) (ordinary : Routing.adaptive x.image = false)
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
      cases at_i : x.switch_states.val[i]? with
      | none => rfl
      | some t =>
        obtain ⟨q, shape⟩ := List.length_eq_one_iff.mp ((Routing.Inventory.one ordinary).mp single t (List.mem_of_getElem? at_i))
        simp only [Option.map_some, row_one _ _ _ _ _ shape, bytes i (Ne.symm here), orders i (Ne.symm here), net]
  single := by
    rw [net, states, Routing.Inventory.one ordinary]
    intro t mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact (Routing.Inventory.one ordinary).mp single t old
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

/-- **The CE decision of a start**, in the terms of the row: `bit` is the decision of the port, and the call
    records the packet exactly if the port decides. -/
theorem decided_row {j : Nat} {tag : U64} {SPRAY TRIM : Bool} {policy : Policy} {x x1 x2 : Rust} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q q' : image.SwitchQueueState} {i : Nat} {payload : event.PayloadId}
    {e : StoreSpec.Entry image.PacketDescriptor} {target : core.result.Result event.NodeId scalar.ExecutionError}
    {wire : image.PacketDescriptor} {kept : Kept} {seen : List Seen} {t : Option Nat}
    (F : StartedAt j SPRAY x x1 port.state_slot.val s q q' port.egress_link i payload e target)
    (index : port.queue_slot.val = j) (tagged : UScalar.cast .U64 port.queue_slot = tag)
    (fitted : Fitted TRIM kept) (queues : kept.queues = [erase q]) (net : kept.net = x1.image)
    (size : seen[i]? = some (some (t, { e.descriptor with ecn_marked := false })))
    (bytes : (policy.start kept seen i parent).bytes.bind (·.val[0]?) =
      (x1.switch_queue_bytes.val[port.state_slot.val]?).bind (·.val[j]?))
    (state : ∃ s', s'.queues.val[j]? = some q' ∧ x1.switch_states.val[port.state_slot.val]? = some s')
    (decides : Decides TRIM x1 parent port e.descriptor x2 wire) :
    wire = remarkedAt e.descriptor (marksLeaving policy kept seen i parent tag) ∧
      (∃ ps aqm, Recorded { x1 with packets := ps, aqm_transitions := aqm } x2) ∧
      StoreProof.StoreInv StoreProof.payloadOf x2.packets ∧ saved x2.packets = saved x1.packets ∧
      packets x2 = marking (packets x1) payload.val (marksLeaving policy kept seen i parent tag) ∧
      Wrote (if (leavesBy kept seen i).isSome then [.noted wire] else []) x1 x2 := by
  obtain ⟨s', one, at1⟩ := state
  have drop : (erase q).drop_mark = q'.drop_mark := F.mark.symm
  have trims : (trimOf (erase q).pfc).isNone = (trimOf q'.pfc).isNone := by
    have := congrArg Tuning.trims (F.tuned.trans (tuningOf_erase q).symm)
    simp only [tuningOf] at this
    rw [← Option.not_isSome, ← Option.not_isSome, this]
  have by' : leavesBy kept seen i = if (trimOf q'.pfc).isNone || EcnProof.data e.descriptor.kind then
      (atDeparture q'.drop_mark).map (·, { e.descriptor with ecn_marked := false }) else none := by
    simp only [leavesBy, queues, size, Option.join_some, drop, trims]
  cases decides with
  | none quiet =>
    have silent : leavesBy kept seen i = none := by
      rw [by']
      cases on : TRIM with
      | false => rw [← drop, (fitted.plain on _ queues).1]; simp
      | true =>
        rcases quiet on s' q' at1 (by rw [index]; exact one) with none' | ⟨some', other⟩
        · rw [none']; simp
        · have : (trimOf q'.pfc).isNone = false := by cases h : trimOf q'.pfc <;> [exact absurd h some'; rfl]
          rw [this, other]; rfl
    have no : marksLeaving policy kept seen i parent tag = false := by simp only [marksLeaving, silent]
    rw [no, silent, marking_none]
    exact ⟨by simp [remarkedAt], ⟨x1.packets, x1.aqm_transitions, .refl x1⟩, F.store, rfl, rfl, .refl x1⟩
  | @mark _ _ s2 queue ramp bit on state at' which takes run =>
    obtain rfl := Option.some.inj (at1.symm.trans state)
    obtain rfl : q' = queue := by rw [index] at at'; exact Option.some.inj (one.symm.trans at')
    have N := noted_leaving F.store run
    have some' : leavesBy kept seen i = some (ramp, { e.descriptor with ecn_marked := false }) := by
      have : ((trimOf q'.pfc).isNone || EcnProof.data e.descriptor.kind) = true := by
        rcases takes with h | h <;> simp [h]
      rw [by', this, which]; rfl
    obtain ⟨behind, there, is⟩ := N.bit
    rw [index] at there
    rw [tagged] at is
    have yes : marksLeaving policy kept seen i parent tag = bit := by
      simp only [marksLeaving, some', bytes, there, net]
      exact is.symm
    rw [yes, some']
    exact ⟨N.packet, N.frame, N.store, N.lengths, F.named ▸ N.table, N.wrote⟩

/-- The packet of a start, as the policy sees it. -/
theorem seen_first {SPRAY : Bool} {x y : Rust} {slot : Nat} {s : image.SwitchState} {q q' : image.SwitchQueueState}
    {egress : event.LinkId} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    (F : Started SPRAY x y slot s q q' egress i payload e target) (lone : s.queues.val = [q]) {bytes orders net} :
    (seenIn x (row sentBits bytes orders net slot s).queue)[i]? =
      some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
  have waits : (row sentBits bytes orders net slot s).queue[i]? = some payload.val := by
    simp only [Row.queue, row, lone, List.map_cons, List.map_nil, PortRow.waiting_one, portRow, Option.map_some, List.getElem?_map, F.at']
  simp only [seenIn, List.getElem?_map, waits, Option.map_some, F.stored]; rfl

/-- The bytes that the policy of the data packets leaves are the bytes of the port after the start. -/
theorem leaving_bytes {SPRAY : Bool} {x y : Rust} {slot : Nat} {s : image.SwitchState} {q q' : image.SwitchQueueState}
    {egress : event.LinkId} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    (F : Started SPRAY x y slot s q q' egress i payload e target) (low : high q.pfc = []) {kept : Kept} {seen : List Seen}
    (counter : kept.bytes = x.switch_queue_bytes.val[slot]?) {t : Option Nat}
    (size : seen[i]? = some (some (t, { e.descriptor with ecn_marked := false }))) :
    charged kept.bytes seen i = y.switch_queue_bytes.val[slot]? := by
  rcases F.bytes with ⟨_, v, b, b', v', atBytes, atByte, less, charge, bytes⟩ | ⟨some', _⟩
  · rw [bytes, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atBytes).1, counter, atBytes]
    simp only [charged, size, atByte, less, Option.some.injEq]
    exact alloc.vec.Vec.ext _ _ (by simp [charge])
  · exact absurd low some'

/-- A port that trims has no telemetry. -/
theorem trimmed_plain {q : image.SwitchQueueState} (mix : SwitchArm.Compatible q.pfc) (trims : (trimOf q.pfc).isSome = true) :
    intOf q.pfc = none := by
  revert mix trims
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> simp [trimOf, intOf, SwitchArm.Compatible]
  intro mix trims
  exact (mix (by rintro none'; rw [none'] at trims; cases trims)).2

/-- The table after a start and its CE decision. -/
theorem marking_started (table : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) (bit : Bool)
    (e : StoreSpec.Entry image.PacketDescriptor) :
    marking (fun q => if q = p then some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
      else table q) p bit = fun q => if q = p then
        some { e with descriptor := remarkedAt e.descriptor bit
                      resident := { e.resident with transmitters := e.resident.transmitters + 1 } } else table q := by
  funext q
  unfold marking
  by_cases here : q = p
  · simp only [here, ite_true, Option.map_some]; rfl
  · simp only [here, ite_false]

/-- **The effect of a start**, from what it did to the port, its launch and what it published. -/
theorem started_took {HPCC SPRAY TRIM : Bool} {policy : Policy} {x x1 x2 x3 x4 x5 y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q q' : image.SwitchQueueState} {i : Nat}
    {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor} {wire : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {suffix : scalar.pfc.egress.Suffix} {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    {plan : U64 → Option (Recorded × image.PacketDescriptor)}
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false) (switch : node.kind = .Switch)
    (at' : x.switch_states.val[port.state_slot.val]? = some s)
    (lone : s.queues.val = [q]) (home : port.state_slot.val = node.state_slot.val) (zero : port.queue_slot.val = 0)
    (free : q.in_service = none) (link' : q.egress_link = some port.egress_link)
    (fitted : Fitted TRIM (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest)
    (unique : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.Nodup)
    (ahead : Ahead sentBits SPRAY x node)
    (F : Started SPRAY x x1 port.state_slot.val s q q' port.egress_link i payload e target)
    (picks : policy.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) = some i)
    (start : policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent =
      { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i with
        bytes := x1.switch_queue_bytes.val[port.state_slot.val]?
        queues := [erase q'], order := orderAt x1.switch_pfc_orders port.state_slot.val })
    (sends : ∀ first, policy.sends (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent first = plan first)
    (settled : policy.owes (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent)
    (decides : Decides TRIM x1 parent port e.descriptor x2 wire) (note : Rowed x2 x3)
    (pass : Forwards TRIM x3 x4 node target wire)
    (launch : scalar.switch.TransitionState.launch HPCC x4 node parent port wire target none =
      ok (.Ok suffix, x5, bag))
    (publishes : ∀ s', x5.image = x.image → x5.switch_states.val[port.state_slot.val]? = some s' →
      s'.queues.val.length ≤ 1 → StoreProof.StoreInv StoreProof.payloadOf x5.packets →
      Published x5 y port.state_slot.val parent suffix before out s' (plan s'.next_origin_seq)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM policy x y node parent before out node.state_slot.val R N := by
  rw [← home]
  have old := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues = [erase q] := by simp [row, lone, Row.queue, portRow]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue = (waitingPackets q).map (·.val) := by simp [row, lone, Row.queue, portRow]
  have mix : SwitchArm.Compatible q.pfc := (compatible_unrecorded _).mp (fitted.mix _ queues)
  obtain ⟨states1, bytes1, ps, orders1, probe, rfl⟩ := F.frame
  obtain ⟨s', one, shape, written⟩ := F.states
  rw [lone] at one
  change s'.queues.val = [q'] at one
  dsimp only at written start
  have fits := (List.getElem?_eq_some_iff.mp at').1
  have at1 : states1.val[port.state_slot.val]? = some s' := by rw [written, List.getElem?_set_self fits]
  have origin : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  have elsewhere : ∀ j, j ≠ port.state_slot.val → bytes1.val[j]? = x.switch_queue_bytes.val[j]? := by
    intro j ne
    rcases F.bytes with ⟨_, w, b0, b1, w', _, _, _, _, bytesOut⟩ | ⟨_, same, _⟩
    · dsimp only at bytesOut
      rw [bytesOut, List.getElem?_set_ne (Ne.symm ne)]
    · dsimp only at same
      rw [same]
  have waits : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue[i]? = some payload.val := by rw [queueR, List.getElem?_map, F.at']; rfl
  have left' : (waitingPackets q').map (·.val) = ((waitingPackets q).map (·.val)).eraseIdx i := by
    rw [F.left, List.eraseIdx_map]
  have gone : payload.val ∉ (waitingPackets q').map (·.val) := by
    rw [left', ← queueR]
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp waits
    rw [← eq, ← List.Nodup.erase_getElem unique i inside]; exact unique.not_mem_erase
  have size : (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue)[i]? = some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
    simp only [seenIn, List.getElem?_map, waits, Option.map_some, F.stored]; rfl
  -- The CE decision.
  obtain ⟨dressed, ⟨ps', aqm, frame⟩, store2, lengths2, table2, wrote2⟩ :=
    decided_row (policy := policy) (tag := 0#u64) F zero (UScalar.eq_of_val_eq (by simp [zero]))
      fitted queues rfl size (by rw [start]) ⟨s', by rw [one]; rfl, at1⟩ decides
  obtain ⟨summary, seen', departures, mechanism, rfl⟩ := frame
  obtain ⟨mechanism, rfl⟩ := note
  dsimp only at store2 lengths2
  have kindW : wire.kind = e.descriptor.kind := by rw [dressed]; rfl
  have idW : wire.id = e.descriptor.id := by rw [dressed]; rfl
  have sizeW : wire.size_bytes = e.descriptor.size_bytes := by rw [dressed]; rfl
  -- The port after `serve`.
  let f := row sentBits bytes1 orders1 x.image
  have M : ∀ {z : Rust}, z.switch_states = states1 → z.switch_queue_bytes = bytes1 → z.switch_pfc_orders = orders1 →
      z.image = x.image → z.hosts = x.hosts → z.superseded_timers = x.superseded_timers →
      z.local_node = x.local_node → z.spray = x.spray → HostArm.Calm x z →
      Moved sentBits x z port.state_slot.val (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) (f port.state_slot.val s') := by
    rintro z rfl rfl rfl net hosts timers whole spray calm
    have := moved_of (sentBits := sentBits) at' written elsewhere F.orders (by rw [one]; rfl) real.single ordinary hosts
      timers whole net (.of net spray) calm
    rwa [net] at this
  let x3 : Rust := { x with
      switch_states := states1, switch_queue_bytes := bytes1, switch_pfc_orders := orders1, packets := ps'
      pfc_service_probe := probe, aqm_transitions := aqm, summary := summary, observed_packets := seen'
      departures := departures, mechanism_transitions := mechanism }
  have M2 := M (z := x3) rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
  have recordsR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.records = shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue (recordsOf q.pfc) := by simp [row, lone, Row.queue, portRow]
  have optionsR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.options = visible (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue (optionsOf q.pfc) := by simp [row, lone, Row.queue, portRow]
  -- The row after `serve` is the one that the policy computes, before the telemetry of the launch.
  have served : f port.state_slot.val s' =
      Row.one ((row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.eraseIdx i)
        (some payload.val) (sentBits .switch port.state_slot.val payload.val) false
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).departed s.next_origin_seq.val
        (policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent) := by
    rw [start]
    have records := shown_erase (before := recordsOf q.pfc) (after := recordsOf q.pfc) (i := i)
      (packet := (e.sourceTime, { e.descriptor with ecn_marked := false }))
      (queue := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) (by rw [waits, ← F.named]) unique (fun _ _ => rfl)
    have options := visible_erase (before := optionsOf q.pfc) (after := optionsOf q.pfc) (i := i)
      (packet := (e.sourceTime, { e.descriptor with ecn_marked := false }))
      (queue := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) (by rw [waits, ← F.named]) unique (fun _ _ => rfl)
    have rest : ∀ kept : Kept, kept.records = shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue (recordsOf q.pfc) → kept.options = visible (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue (optionsOf q.pfc) →
        leaving kept (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i =
        { kept with
          bytes := charged kept.bytes (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i
          records := shown (((waitingPackets q).map (·.val)).eraseIdx i) (recordsOf q.pfc)
          options := visible (((waitingPackets q).map (·.val)).eraseIdx i) (optionsOf q.pfc) } := by
      intro kept two three
      unfold leaving
      rw [two, three, size, Option.join_some, ← records, ← options, queueR]
    rw [rest _ recordsR optionsR, queueR, shape]
    simp only [f, row, one, lone, Row.one, portRow, List.head?_cons, Option.map_some, Option.getD_some, Option.bind_some,
      Option.any_some, F.busy, F.wake, F.records, F.options, left', List.map_cons, List.map_nil, List.tail_cons, List.mapIdx_nil]
  -- The launch.
  have clear : ∀ t, target = .Ok t → ∀ link, linkOf x.image port.egress_link = some link → link.source = node.id →
      ∃ way, decodes SPRAY x e.descriptor = ok way ∧ wayOut way (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest e.descriptor = some (link, t) ∧
        ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent sentBits x (descriptor n) payload.val := by
    intro t aim link linked source
    obtain ⟨way, choice, path⟩ := F.step t link linked aim
    have path : wayOut way (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest e.descriptor = some (link, t) := by
      have link'' : (erase q).egress_link = some port.egress_link := link'
      simp only [wayOut, queues, link'', Option.bind_some]
      exact path
    exact ⟨way, choice, path, ahead (home ▸ old) waits F.stored F.named choice path source⟩
  obtain ⟨⟨link, arrival, departure, linked, source, arrives, departs, rfl⟩, went, depart⟩ :=
    left_over (sentBits := sentBits) (x := x3) (s := s') (q := q') real.whole M2.single (fun _ => ordinary) at1 one home switch zero
      (by rw [idW, F.named]; exact gone)
      (fun t aim link linked source n mem eq => M2.absent (by rw [served]; rw [left', ← queueR] at gone; rw [idW, F.named]; exact gone) (by
        rw [idW, F.named]
        exact (clear t aim link linked source).choose_spec.2.2 n mem eq)) pass launch
  rw [idW] at depart
  rw [sizeW] at arrives
  rw [idW, F.named] at publishes
  obtain ⟨t, rfl⟩ : ∃ t, target = .Ok t := by
    rcases went with aim | rfl
    · exact aim
    · obtain ⟨_, _, _, _, _, _, emit, _⟩ := publishes s' rfl at1 (by rw [one]; exact le_rfl) store2
      exact targeted emit
  obtain ⟨left, D, is, quiet, sacked⟩ := depart t rfl
  obtain ⟨way, choice, path, _⟩ := clear t rfl link linked source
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
  obtain ⟨mid, cursor, last, states2, ps2, prior, emit, novel, rfl, kept, joins, lengths3, final⟩ :=
    publishes s3 rfl at3 (by
      have eq := congrArg (fun r => r.rest.queues.length) row3
      simpa only [f, row, List.length_map, List.length_singleton] using eq.le) store2
  rw [cursor3] at prior novel joins
  dsimp only at final lengths3
  have tableS : packets { x3 with hosts := hs, switch_states := ss } = fun p => if p = payload.val then
      some { e with
        descriptor := remarkedAt e.descriptor (marksLeaving policy (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent)
        resident := { e.resident with transmitters := e.resident.transmitters + 1 } } else packets x p := by
    refine Eq.trans ?_ (marking_started _ _ _ e)
    refine table2.trans ?_
    rw [← F.table]
  have novel : ∀ f ∈ plan s.next_origin_seq, packets x f.1.event.payload.val = none := by
    intro f mem
    have := (congrFun tableS f.1.event.payload.val).symm.trans (novel f mem)
    dsimp only at this
    split at this
    · cases this
    · exact this
  -- What the policy computes for the telemetry is what the launch did.
  have gauge : (if HPCC then departing (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent.key.time_ns else none) = left := by
    rw [is]
    cases HPCC with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [departing_gauged queues link' rfl size rfl (by
        rw [recordsR]
        exact ite_eq_left (by rw [F.named]; exact List.mem_of_getElem? waits)), F.gauge, F.records]
      rcases F.bytes with ⟨low, _⟩ | ⟨_, _, trims⟩
      · rw [leaving_bytes F low rfl size, dressed]; rfl
      · rw [trimmed_plain mix trims]; rfl
  have counts : (counting HPCC policy).start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent =
      { policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) i parent with queues := [counted (left.map (·.1)) (erase q')] } := by
    simp only [counting, gauge, start]
    cases left with
    | none => rfl
    | some v => rfl
  have singles : Routing.Inventory x.image states2.val := by
    rw [final]
    exact Routing.Inventory.replace D.single at3 rfl
  have helds : ∀ m p, HostArm.held { x3 with hosts := hs, switch_states := states2, packets := ps2 } m p =
      HostArm.held { x3 with hosts := hs, switch_states := ss } m p :=
    fun m p => HostArm.held_switch at3 final rfl (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨_, _, .serve (i := i) (payload := payload) (e := e) (link := link) (target := t)
    (N := { f port.state_slot.val s3 with cursor := last.val })
    { old := M2.old
      new := ?_
      single := singles
      hosts := D.hosts.trans M2.hosts
      timers := rfl, whole := rfl, net := rfl, paths := .of rfl rfl, calm := ⟨rfl, rfl, form⟩ }
    (by simp [row, lone, free, Row.busy, portRow]) picks waits F.fits ?_ F.stored F.named kept (sends _) novel
    (joins.trans (congrArg (fun t => joined parent t (plan s.next_origin_seq)) tableS))
    (lengths3.trans (lengths2.trans F.lengths)) source choice path
    arrives departs rfl prior emit (fun m p => ?_) (fun on => ⟨fun q0 int one0 has none' => ?_, fun int hops dep => ?_⟩)
    (fun on carry => ?_) settled ?_⟩
  · change states2.val.mapIdx f = _
    rw [final, mapped_set, ports, List.set_set]
    have := M2.new
    change states1.val.mapIdx f = _ at this
    rw [this]; exact List.set_set (α := Row Kept) ..
  · rw [row3, served, counts]; rfl
  · rw [helds]
    rcases D.records m p with same | ⟨same, there⟩
    · refine .inl (same.trans ?_)
      exact HostArm.held_switch at' written rfl
        (fun _ _ => by simp only [one, lone, List.head?_cons, Option.bind_some, F.records])
        (fun _ _ => by simp only [one, lone, List.head?_cons, Option.bind_some, F.options])
    · exact .inr ⟨by rw [same, F.named], there⟩
  · have quiet := quiet (by rw [← gauge, on]; exact none')
    rw [on, ite_eq_left rfl, F.gauge] at quiet
    obtain rfl := List.singleton_inj.mp (queues.symm.trans one0)
    rw [show intOf (erase q).pfc = (intOf q.pfc).map bared from intOf_unrecorded _, quiet] at has
    cases has
  · obtain ⟨n, mem, aim, holds⟩ := D.handed int hops (by rw [← gauge, on]; exact dep)
    exact ⟨n, mem, aim, (congrArg SideRecords.hops (helds _ _)).trans (by rw [← F.named]; exact holds)⟩
  · obtain ⟨n, mem, aim, r, was, now⟩ := sacked on (by rw [kindW]; exact carry)
    refine ⟨n, mem, aim, r, ?_, (congrArg (·.read (HostArm.SackTable.tagged r)) (helds _ _)).trans (by rw [← F.named]; exact now)⟩
    rw [optionsR]
    exact (ite_eq_left (List.mem_of_getElem? waits)).trans (by rw [← F.options, ← F.named]; exact was)
  · rw [← dressed]
    exact wrote2.frame rfl rfl

/-- **The effect of the shipped arm** at a port without credits, from the effect
    of its `serve`. -/
theorem serve_took {HPCC SPRAY TRIM : Bool} {policy : Policy} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false) (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (free' : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      ∀ q, r.rest.queues = [erase q] → creditOf q.pfc = none)
    (serves : ∀ {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
      {served y}, x.switch_states.val[port.state_slot.val]? = some s → s.queues.val = [q] →
      port.state_slot.val = node.state_slot.val →
      port.queue_slot.val = 0 → q.egress_link = some port.egress_link →
      ((row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.Nodup ∧ Named x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) →
      scalar.switch.TransitionState.serve HPCC SPRAY TRIM x node parent port = ok (.Ok served, y) →
      let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s
      q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
        (policy.pick R.rest R.queue (seenIn x R.queue)) (fun i u q' =>
          policy.start R.rest (seenIn x R.queue) i parent =
            { leaving R.rest (seenIn x R.queue) i with
              bytes := y.switch_queue_bytes.val[port.state_slot.val]?
              queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val } ∧
          (∀ first, policy.sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
          policy.owes R.rest (seenIn x R.queue) i parent) served)
    (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM policy x y node parent before out node.state_slot.val R N := by
  obtain ⟨port, s, q, served, x1, home, zero, at', lone, link', serve, rest⟩ :=
    arm_served real.whole (real.one ordinary) (fun s q at' lone => by
      have := free' _ (row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at') q (by simp [row, lone, Row.queue, portRow])
      cases h : q.pfc with
      | none => rfl
      | some c => cases c <;> simp_all [creditOf, image.SwitchLinkControl.credit_in]) run
  have old := row_at (sentBits := sentBits) (hosts := HostArm.hosts sentBits) at'
  have holds := single (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) (home ▸ old)
  obtain ⟨free, effect⟩ := serves at' lone home zero link' holds serve
  cases served with
  | none =>
    rw [← home]
    obtain ⟨nothing, s', states, one, shape, rfl, written⟩ := effect
    rw [lone] at one
    change s'.queues.val = [{ q with tx_ready_pending := false }] at one
    obtain ⟨rfl, rfl⟩ := rest
    refine ⟨_, _, .idle (moved_of at' written (fun _ _ => rfl) (fun _ _ => rfl) (by rw [one]; rfl)
      real.single ordinary rfl rfl rfl rfl (.of rfl rfl) ⟨rfl, rfl, rfl⟩) (by simp [row, lone, free, Row.busy, portRow]) nothing ?_ rfl rfl
      (fun m p => HostArm.held_switch at' written rfl (fun _ _ => by rw [one, lone]; rfl) (fun _ _ => by rw [one, lone]; rfl)) rfl⟩
    rw [shape]
    simp [row, lone, one, erase, waitingPackets, Row.one, Row.queue, Row.busy, Row.sent, portRow]
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨start, sends, settled⟩, packet, F⟩ := effect
    obtain ⟨x2, wire, decides, x3, x4, x5, bag, suffix, note, pass, send, publish⟩ := rest
    rw [packet] at decides
    exact started_took real ordinary switch at' lone home zero free link' (fitted _ (home ▸ old)) holds.1 ahead F picks start sends
      settled decides (observed note) pass send fun s' net at2 single inv => by
        rw [← net]
        simpa only [AdaptiveProof.Publication.single_queue single] using published at2 inv publish

/-- The high FIFO is the one of the part that trims. -/
theorem high_trim (control : Option image.SwitchLinkControl) :
    high control = ((trimOf control).map (·.high.contents)).getD [] := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

@[simp] theorem high_erase (q : image.SwitchQueueState) : high (erase q).pfc = high q.pfc := by
  obtain ⟨_, _, _, _, control, _, _, _⟩ := q
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rfl

/-- **`serve` takes the head of the high FIFO.** Only if there is none, the discipline of the data packets chooses. -/
theorem serve_split {HPCC SPRAY TRIM : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q : image.SwitchQueueState} {served : Option scalar.switch.ServedPacket}
    (at' : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q) (none' : TRIM = false → high q.pfc = [])
    (run : scalar.switch.TransitionState.serve HPCC SPRAY TRIM x node parent port = ok (.Ok served, y)) :
    (high q.pfc = [] ∧ (do
      let b ← scalar.scheduler_serves_head q.scheduler
      if b then
        let o ← image.SwitchLinkControl.pfc_in HPCC q.pfc
        if core.option.Option.is_some o then scalar.switch.TransitionState.serve_first HPCC SPRAY x node parent port
        else scalar.switch.TransitionState.serve_head SPRAY x parent port
      else scalar.switch.TransitionState.serve_round_robin HPCC SPRAY x node parent port) = ok (.Ok served, y)) ∨
    ∃ head rest v, high q.pfc = head :: rest ∧ served = some v ∧
      scalar.switch.TransitionState.serve_high SPRAY x parent port head = ok (.Ok v, y) := by
  unfold scalar.switch.TransitionState.serve at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    exact Option.some.inj (found.symm.trans (looked readQ))
  obtain ⟨next, peek, run⟩ := bound run
  have is : next = (high q.pfc).head? := by
    cases TRIM with
    | false => rw [none' rfl]; exact (same peek).symm
    | true =>
      rw [high_trim]
      simp only [ite_true, trim_read, bind_ok] at peek
      cases trims : trimOf q.pfc with
      | none => rw [trims] at peek; exact (same peek).symm
      | some state =>
        rw [trims] at peek
        simp only [trim.next_high, alloc.collections.vec_deque.VecDeque.front, bind_ok] at peek
        simp only [Option.map_some, Option.getD_some]
        cases order : state.high.contents <;> rw [order] at peek <;> exact (same peek).symm
  cases order : high q.pfc with
  | nil => rw [order] at is; subst is; exact .inl ⟨rfl, run⟩
  | cons head rest =>
    rw [order] at is; subst is
    dsimp only [List.head?_cons] at run
    obtain ⟨⟨r, z⟩, call, run⟩ := bound run
    cases r with
    | Err e => stopped run
    | Ok v =>
    kept run
    cases same run
    exact .inr ⟨head, rest, v, rfl, rfl, call⟩

/-- The effect at a port without PFC or credits that serves its head. -/
theorem head_took {HPCC SPRAY TRIM : Bool} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false) (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (low : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → headers r.rest = 0)
    (plain : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Plain r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM heads x y node parent before out node.state_slot.val R N := by
  refine serve_took real ordinary switch fitted single
    (fun r here q queues => by
    simpa only [erase, creditOf_unrecorded] using (plain r here _ queues).2.1) ?_ ahead run
  intro port s q served y at' lone home zero _ holds run
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues = [erase q] := by simp [row, lone, Row.queue, portRow]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue = (waitingPackets q).map (·.val) := by simp [row, lone, Row.queue, portRow]
  have here : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := by
    rw [← home]; exact row_at at'
  obtain ⟨noPfc, _, headed'⟩ := plain _ here (erase q) queues
  have empty : high q.pfc = [] := by
    have := low _ here
    simpa only [headers, queues, high_erase, List.length_eq_zero_iff] using this
  have noPfc : image.SwitchLinkControl.pfc_in HPCC q.pfc = ok none := by
    simp only [erase, pfcOf_unrecorded] at noPfc
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [pfcOf, image.SwitchLinkControl.pfc_in, core.option.Option.as_deref]
  have serves : scalar.scheduler_serves_head q.scheduler = ok true := by
    change servesHead (erase q) = true at headed'
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at headed'
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  rcases serve_split at' (q := q) (by rw [lone, zero]; rfl) (fun _ => empty) run with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [empty] at more; cases more
  simp only [serves, noPfc, bind_ok, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ite_false, ite_true] at run
  obtain ⟨free, effect⟩ := served_head real.store at' (q := q) (by rw [lone, zero]; rfl) empty run
  rw [zero] at effect
  refine ⟨free, ?_⟩
  rw [← queueR] at effect
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨rfl, plan, order, shape⟩, packet, F⟩ := effect
    refine ⟨0, q', payload, e, picks, ⟨?_, fun _ => by rw [plan]; rfl, trivial⟩, packet, F⟩
    have same' : erase q' = erase q := by rw [shape]; rfl
    rw [← leaving_bytes F empty (kept := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest) (seen := seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) rfl (seen_first F lone), same', ← queues, order]; rfl

/-! ## Ports that trim -/

/-- The port serves the head of its high FIFO. The bytes of the data queue stay. -/
def headersFirst : Policy where
  pick _ _ _ := some 0
  start kept seen i _ := { leaving kept seen i with
    bytes := kept.bytes
    queues := kept.queues.map fun q => match seen[i]?.join with
      | some (_, packet) => { q with pfc := shortened packet.size_bytes q.pfc }
      | none => q }

/-- **The policy of a port that may trim**: a header or a reply in the high FIFO goes first, and `data` chooses
    among the data packets. -/
def trimmed (data : Policy) : Policy where
  pick kept := if headers kept = 0 then data.pick kept else headersFirst.pick kept
  start kept := if headers kept = 0 then data.start kept else headersFirst.start kept
  sends kept := if headers kept = 0 then data.sends kept else headersFirst.sends kept
  owes kept := if headers kept = 0 then data.owes kept else headersFirst.owes kept

theorem Took.policy {HPCC SPRAY TRIM : Bool} {policy policy' : Policy} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {before out : alloc.vec.Vec event.Event} {slot : Nat} {R N : Row Kept}
    (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N)
    (pick : policy.pick R.rest = policy'.pick R.rest) (start : policy.start R.rest = policy'.start R.rest)
    (sends : policy.sends R.rest = policy'.sends R.rest) (owes : policy.owes R.rest = policy'.owes R.rest) :
    Took sentBits HPCC SPRAY TRIM policy' x y node parent before out slot R N := by
  have counts : (counting HPCC policy).start R.rest = (counting HPCC policy').start R.rest := by
    funext seen i a; simp only [counting, start]
  have marks : @marksLeaving policy R.rest = @marksLeaving policy' R.rest := by
    funext seen i a j; simp only [marksLeaving, start]
  cases T with
  | idle moved free nothing after packets none records silent =>
    exact .idle moved free (pick ▸ nothing) after packets none records silent
  | serve moved free picks at' fits after stored named store frame novel table lengths source choice path arrives departs
      started prior send records handed sacked settled wrote =>
    exact .serve moved free (pick ▸ picks) at' fits (counts ▸ after) stored named store (sends ▸ frame) novel (marks ▸ table)
      lengths source choice path arrives departs started prior send records handed sacked (owes ▸ settled) (marks ▸ wrote)

/-- **The effect at a port with a packet in its high FIFO.** -/
theorem high_took {HPCC SPRAY TRIM : Bool} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false) (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (some' : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → headers r.rest ≠ 0)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM headersFirst x y node parent before out node.state_slot.val R N := by
  have trims : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      ∀ q, r.rest.queues = [erase q] → high q.pfc ≠ [] := by
    intro r here q queues none'
    have := some' r here
    simp only [headers, queues, high_erase, none'] at this
    exact this rfl
  refine serve_took real ordinary switch fitted single (fun r here q queues => ?_) ?_ ahead run
  · have := trims r here q queues
    revert this
    rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [high, creditOf]
  intro port s q served y at' lone home zero _ holds run
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues = [erase q] := by simp [row, lone, Row.queue, portRow]
  have here : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := by
    rw [← home]; exact row_at at'
  have full := trims _ here q queues
  rcases serve_split at' (q := q) (by rw [lone, zero]; rfl) (fun off => by
      have := ((fitted _ here).plain off _ queues).2
      rw [← high_erase, high_trim, this]; rfl) run with ⟨empty, _⟩ | ⟨head, rest, v, order, rfl, call⟩
  · exact absurd empty full
  obtain ⟨free, q', e, packet, plan, orders, shape, F⟩ := served_high real.store at' (q := q) (by rw [lone, zero]; rfl) order call
  rw [zero] at F
  refine ⟨free, 0, q', head, e, rfl, ⟨?_, fun _ => by rw [plan]; rfl, trivial⟩, packet, F⟩
  have bytes : y.switch_queue_bytes = x.switch_queue_bytes := by
    rcases F.bytes with ⟨empty, _⟩ | ⟨_, same, _⟩
    · exact absurd empty full
    · exact same
  simp only [headersFirst, queues, List.map_cons, List.map_nil, seen_first F lone, Option.join_some, bytes, orders, shape]
  rfl

end DispatchProof.SwitchReady
