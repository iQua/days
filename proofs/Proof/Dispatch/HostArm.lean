import Proof.Dispatch.HostReady
import Proof.Dispatch.ReadyCopies
import Proof.Dispatch.Split
import Proof.Dispatch.Telemetry

/-! # The arm `host_tx_ready` at D1g's interface

`ready_writes` covers every host: with and without PFC, credits and HPCC. Per-packet spraying may be on or off.
`ready_plain` is the case in which the dispatcher writes nothing into the packet that leaves. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

/-! ## Facts of the run and of the image -/

variable {image : SimulationImage (family (Role Kept))}

/-- The image's packet table describes this packet. -/
abbrev Agrees := Wiring.Tells (S := family (Role Kept))

/-- The path that a sprayed run chose for each packet. It is fixed when the
    packet is injected, before it waits at its host. Without spraying, and for
    a packet that is not sprayed, there is none. -/
abbrev Paths := event.PayloadId → Option spray.DecodedPath

/-- The paths that the run chose, from the values of the run. -/
def pathsOf (chosen : Nat → Option (Option spray.DecodedPath)) : Paths := fun id => (chosen id.val).join

/-- **The packet tables of the image hold what the run fixed for each packet.**
    The model image of a run takes these tables from the run's log. -/
structure Listed (image : SimulationImage (family (Role Kept))) (identity : Nat → Option Facts) : Prop where
  bytes : ∀ {p t}, identity p = some t → image.payloadBytes p = t.size.val
  packet : ∀ {p t}, identity p = some t → image.packetIdentity p = ⟨p, t.flow.val, t.size.val, t.kind⟩

/-- The host always sends the intact descriptor. -/
theorem Listed.agrees {identity : Nat → Option Facts} (listed : Listed image identity)
    {d : RustTime.image.PacketDescriptor} (known : identity d.id.val = some (factsOf d))
    (plain : kindOf d.kind ≠ .roceTrimmed) : Agrees image d :=
  ⟨fun _ => listed.bytes known, fun h => absurd h plain, by rw [listed.packet known]; rfl,
    by rw [listed.packet known, forward_kind]; simp [factsOf, plain]⟩

/-- At a switch the outgoing copy may have the header length. -/
theorem Listed.copy {identity : Nat → Option Facts} (listed : Listed image identity)
    {net : RustTime.image.SimulationImage} {d : RustTime.image.PacketDescriptor}
    (known : identity d.id.val = some ((factsOf d).original net))
    (header : kindOf d.kind = .roceTrimmed → ∃ t, image.trimming = some t ∧
      (image.packetIdentity d.id.val).header t.sizeBytes = copyOf d.id.val d) : Agrees image d := by
  refine ⟨fun plain => ?_, fun marked => ?_, ?_, ?_⟩
  · rw [listed.bytes known, Facts.intact (show (factsOf d).kind ≠ .roceTrimmed from plain)]
    rfl
  · obtain ⟨t, setting, size⟩ := header marked
    refine ⟨t, setting, ?_⟩
    rw [listed.packet known] at size
    rw [listed.bytes known]
    exact congrArg PacketIdentity.sizeBytes size
  · rw [listed.packet known, Facts.original_flow]; rfl
  · rw [listed.packet known]; exact original_data net d

/-- Two LPs of the image do not share a place in the state tables. -/
theorem sole {m n : NodeDescriptor} (owned : ExactStateOwnership image) (left : m ∈ image.nodes)
    (right : n ∈ image.nodes) (same : At m n.kind n.stateSlot) : m = n := by
  obtain ⟨_, _, _, _, one⟩ := (owned.2 _ _).mp (owned.1 n right)
  exact (one m left same.1 same.2).trans (one n right rfl rfl).symm

/-- **The run has stored the packet `p`**, in a state that it reaches. The premise on
    channels is only about these packets: what the maker of a packet owes for it
    (`Reads.fits`) is known once the packet is stored, and not before. -/
def Known {H : Type} (reached : Reached H) (p : Nat) : Prop := ∃ x s, reached x s ∧ packets x p ≠ none

/-- **The run knows the packet `p`**: it is one of the image, or its maker kept `fits`. This holds for a stored packet, and
    for one that a call builds and sends. -/
def Identified (net : RustTime.image.SimulationImage) (fits : Facts → Prop) (identity : Nat → Option Facts) (p : Nat) : Prop :=
  ∃ t, identity p = some t ∧ (Given net t ∨ fits t)

/-- **What the validator checks of the routes.** A packet that leaves a node
    over a link of its route, or of the path `via` that it was sprayed on, reaches
    the next LP of its course. A declared channel covers it, if it is `used`. -/
structure Wired (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (via : Paths) (course : Course) (used : Nat → Prop) : Prop where
  nodes : ∀ n ∈ net.nodes.val, descriptor n ∈ image.nodes
  link : ∀ id l, linkOf net id = some l → TimeProof.link l ∈ image.links
  onward : ∀ {d : RustTime.image.PacketDescriptor} {egress : event.LinkId} {l : RustTime.image.LinkDescriptor}
    {t : U64}, Agrees image d → pathVia net (via d.id) egress d = some (l, t) → used d.id.val →
    (image.packetIdentity d.id.val).kind.deliveryLane = some .service →
    Wiring.Crosses image net d l →
    (∃ peer ∈ image.nodes, t.val = peer.id) ∧ Next course d.id.val l.source.val t.val ∧
      Declares image l t.val d.size_bytes.val

/-- The same wiring, for fewer packets. -/
theorem Wired.mono {net : RustTime.image.SimulationImage} {via : Paths} {course : Course} {used some' : Nat → Prop}
    (wired : Wired image net via course used) (less : ∀ p, some' p → used p) : Wired image net via course some' :=
  ⟨wired.nodes, wired.link, fun agrees path here => wired.onward agrees path (less _ here)⟩

/-- **A host port** when the card takes a packet of the queue: `picked` names its place, and a credited port pays for it.
    HPCC and SACK feedback take their records to the next LP. `other` is the
    switch's part. -/
def hostPort (HPCC : Bool) (carried : Carried) (via : Paths) (other : Port (Role Kept)) : Port (Role Kept) where
  pick k := match k with
    | .host => fun kept _ _ seen => picked kept seen
    | .switch => other.pick .switch
  path k := match k with
    | .host => fun kept packet => pathVia kept.net (via packet.id) kept.state.egress_link packet
    | .switch => other.path .switch
  start k := match k with
    | .host => fun kept seen i _ => spend kept seen[i]?.join
    | .switch => other.start .switch
  hands k := match k with
    | .host => fun kept seen i v => ∀ p, seen[i]?.join = some p →
        (HPCC = true → reply p.2.kind = true → (carried v.payload.val v.target.val).1 = kept.records v.payload.val) ∧
        (SackTable.carries p.2.kind = true → (carried v.payload.val v.target.val).2 = kept.options v.payload.val)
    | .switch => other.hands .switch
  ahead k := match k with
    | .host => fun _ _ _ _ _ => none
    | .switch => other.ahead .switch
  departure k := match k with
    | .host => fun _ _ _ _ => false
    | .switch => other.departure .switch
  notes k := match k with
    | .host => fun _ _ _ => false
    | .switch => other.notes .switch

/-! ## `Real` after the call -/

variable {sentBits : SentBits} {HPCC SPRAY : Bool} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {parent : event.Event}
  {before out : alloc.vec.Vec event.Event} {seq : U64} {R N : Row Kept}

/-- The table that every LP decodes does not change. -/
theorem Took.table (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) (p : Nat) :
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p := by
  cases T with
  | idle _ _ _ same => change (packets y p).map _ = _; simp only [packets, same]; rfl
  | serve _ sent => exact table_kept sent.stored sent.table p

theorem Took.content (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) :
    SwitchArm.content y = SwitchArm.content x := by
  cases T with
  | idle _ _ _ same => unfold SwitchArm.content; simp only [packets, same]
  | serve _ sent => exact content_kept sent.stored sent.table

/-- The call changes no descriptor and stores no new packet. -/
theorem Took.same (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) (p : Nat)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  cases T with
  | idle _ _ _ same => exact ⟨e', by simpa only [packets, same] using now, .refl _⟩
  | serve _ sent =>
    rw [sent.table] at now
    beta_reduce at now
    split at now
    · rename_i here; subst here
      obtain rfl := Option.some.inj now
      exact ⟨_, sent.stored, .refl _⟩
    · exact ⟨e', now, .refl _⟩

/-- The start of a service records nothing. -/
theorem Took.silent (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) : ledger y = ledger x := by
  cases T with
  | idle _ _ _ _ _ _ silent => exact silent
  | serve _ sent => exact sent.silent

theorem Took.free (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) : R.busy = none := by
  cases T with
  | idle free => exact free
  | serve _ sent => exact sent.free

/-- **`Real` survives the call.** -/
theorem Took.real (T : Took sentBits HPCC SPRAY x y node parent before out seq R N)
    (F : Shifted sentBits x y node.state_slot.val N) (old : (hosts sentBits x)[node.state_slot.val]? = some R)
    (real : Real (hostStorage sentBits) x) : Real (hostStorage sentBits) y := by
  have rows : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set node.state_slot.val N :=
    F.own
  have old : ((hostStorage sentBits).rows x .host)[node.state_slot.val]? = some R := old
  have entry : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧
      e'.resident.terminal = e.resident.terminal ∧
      e.resident.transmitters + (if N.busy = some p then 1 else 0) = e'.resident.transmitters := by
    intro p e' stored'
    cases T with
    | idle free _ after same =>
      refine ⟨e', by simpa only [packets, same] using stored', rfl, ?_⟩
      have : N.busy = none := by rw [after]; exact free
      simp [this]
    | @serve _ payload e _ _ _ _ _ _ _ sent =>
      have busy : N.busy = some payload.val := by rw [sent.after]
      have stored := sent.stored
      rw [sent.table] at stored'
      by_cases h : p = payload.val
      · subst h
        simp only [ite_true, Option.some.injEq] at stored'
        subst stored'
        exact ⟨e, stored, rfl, by simp [busy]⟩
      · simp only [h, ite_false] at stored'
        exact ⟨e', stored', rfl, by simp [busy, Ne.symm h]⟩
  have shorter : ∀ p ∈ N.queue, p ∈ R.queue := by
    cases T with
    | idle _ _ after => rw [after]; exact fun _ mem => mem
    | serve _ sent => rw [sent.after]; exact fun _ mem => List.mem_of_mem_eraseIdx mem
  refine ⟨F.whole.trans real.whole, F.single, ?_, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ same => rw [same]; exact real.store
    | serve _ sent => exact sent.store
  · intro p e' stored'
    obtain ⟨e, stored, _, more⟩ := entry p e' stored'
    have counted := real.counted p e stored
    have count := countP_replaced (P := fun r : Row (Role Kept .host) => decide (r.busy = some p))
      (b := N) old
    simp only [T.free, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero,
      decide_eq_true_eq] at count
    simp only [serving, F.switches, rows] at counted ⊢
    omega
  · intro p e' stored' gone k r mem
    obtain ⟨e, stored, same, _⟩ := entry p e' stored'
    rw [same] at gone
    cases k with
    | switch => exact real.idle p e stored gone .switch r (F.switches ▸ mem)
    | host =>
      rw [rows] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact real.idle p e stored gone .host r old'
      · exact fun waits => real.idle p e stored gone .host _ (List.mem_of_getElem? old) (shorter p waits)
  · intro p e' stored' gone
    obtain ⟨e, stored, same, more⟩ := entry p e' stored'
    have := real.leaves p e stored (same ▸ gone)
    omega

/-! ## A write into the packet that leaves

After the common handler, the dispatcher of a Swift run writes the time into the packet that
leaves. `write` is this step. The other runs have none. -/

/-- The write changes the header of the packet, and nothing that the run fixes. -/
structure HeaderWrites (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) : Prop where
  alike : ∀ t d, Alike (write t d) d
  bit : ∀ t d, (write t d).ecn_marked = d.ecn_marked
  plain : ∀ t d b, write t { d with ecn_marked := b } = { write t d with ecn_marked := b }

/-- The packet in service at the host. -/
def serviced (x : Rust) (n : RustTime.image.NodeDescriptor) : Option Nat :=
  (states x.hosts)[n.state_slot.val]?.bind fun s => s.in_service.map (·.val)

theorem serviced_row {x : Rust} {n : RustTime.image.NodeDescriptor} {R : Row Kept}
    (at' : (hosts sentBits x)[n.state_slot.val]? = some R) : serviced x n = R.busy := by
  rw [hosts, List.getElem?_mapIdx] at at'
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp at'
  simp only [serviced, here, Option.bind_some, row]

/-- The run `y` is `x` after the write to the packet `p`, if there is one. -/
structure Written (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) (x y : Rust)
    (p : Option Nat) (now : U64) : Prop where
  alone : ∃ ps observed, y = { x with packets := ps, observed_packets := observed }
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  table : packets y = fun q => (packets x q).map fun e =>
    if p = some q then { e with descriptor := write now e.descriptor } else e
  lengths : saved y.packets = saved x.packets
  /-- The retained packet of `p` gets the new header too. -/
  noted : y.observed_packets = x.observed_packets ∨ ∃ q e, p = some q ∧ packets x q = some e ∧
    Restamped x.observed_packets y.observed_packets q (write now e.descriptor)

/-- On a wake at a host, `dispatch_into` clears its buffer, calls the common handler and makes the write. -/
def ReadyRoutes {A Y : Type} (d : Driver A Rust Y)
    (step : Rust → RustTime.image.NodeDescriptor → event.Event → Children →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × Children))
    (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) : Prop :=
  ∀ {x n a old y out}, n.kind = .Host → a.kind = .TxReady → d.ops.dispatch_into x n .HostTxReady a old = ok (.Ok (), y, out) →
    ∃ blank x1, blank.val = [] ∧ step x n a blank = ok (.Ok (), x1, out) ∧
      (x1.local_node = none → StoreProof.StoreInv StoreProof.payloadOf x1.packets → Written write x1 y (serviced x1 n) a.key.time_ns)

section Written

variable {write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor} {z : Rust}
  {left : Option Nat} {now : U64}

theorem Written.shifted (W : Written write x z left now) {w : Rust} {slot : Nat} {N : Row Kept}
    (F : Shifted sentBits w x slot N) : Shifted sentBits w z slot N := by
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
  exact ⟨F.own, F.switches, F.single, F.timers, F.whole, F.net, F.choices, ⟨F.calm.1, F.calm.2, F.calm.3⟩⟩

theorem Written.held (W : Written write x z left now) : HostArm.held z = HostArm.held x := by
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; rfl

theorem Written.elsewhere (W : Written write x z left now) {p : Nat} (other : left ≠ some p) :
    packets z p = packets x p := by
  rw [W.table]; simp [other]

theorem Written.same (W : Written write x z left now) (writes : HeaderWrites write) (p : Nat)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (stored : packets z p = some e') :
    ∃ e, packets x p = some e ∧ e'.resident = e.resident ∧ Alike e'.descriptor e.descriptor := by
  rw [W.table] at stored
  obtain ⟨e, old, rfl⟩ := Option.map_eq_some_iff.mp stored
  refine ⟨e, old, ?_⟩
  split
  · exact ⟨rfl, writes.alike _ _⟩
  · exact ⟨rfl, .refl _⟩

theorem Written.real (W : Written write x z left now) (writes : HeaderWrites write)
    (real : Real (hostStorage sentBits) x) : Real (hostStorage sentBits) z := by
  have same := W.same writes
  have store := W.store
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
  refine ⟨real.whole, real.single, store, fun p e' stored => ?_, fun p e' stored gone k r mem => ?_, fun p e' stored gone => ?_⟩
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    rw [eq]; exact real.counted p e old
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    exact real.idle p e old (eq ▸ gone) k r mem
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    rw [eq] at gone ⊢; exact real.leaves p e old gone

/-- **The write changes no record.** The model does not have the header field. The packet has a CE bit
    only if its record has it (`Reports.marks`). -/
theorem Written.reports {s : MachineState (family (Role Kept))}
    (W : Written write x z left now) (writes : HeaderWrites write)
    (packet : ∀ {q e}, left = some q → packets x q = some e → ∀ d ∈ s.observedPackets,
      d.id = q → d.identity = copyOf q e.descriptor)
    (reports : Reports x s) : Reports z s := by
  have table := W.table
  have noted := W.noted
  have was : ∀ {p e'}, packets z p = some e' →
      ∃ e, packets x p = some e ∧ e.descriptor.ecn_marked = e'.descriptor.ecn_marked := by
    intro p e' stored
    rw [table] at stored
    obtain ⟨e, old, rfl⟩ := Option.map_eq_some_iff.mp stored
    refine ⟨e, old, ?_⟩
    split
    · exact (writes.bit _ _).symm
    · rfl
  have names : ∀ {q e}, left = some q → packets x q = some e → (write now e.descriptor).id.val = q := by
    intro q e is stored
    refine stored_id (e := { e with descriptor := write now e.descriptor }) W.store ?_
    rw [table]; simp [stored, is]
  refine ⟨?_, fun p e' stored mark known => ?_, fun b mem done e' stored => ?_⟩
  · obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
    refine ⟨reports.same.counts, fun full => ?_⟩
    have mirror := reports.same.rows full
    refine ⟨mirror.full, mirror.counts, fun i => ?_, mirror.departures, mirror.arrivals, mirror.forms⟩
    have old := mirror.packets i
    change _ = (retainedIn _ i).map _
    change _ = (retainedIn _ i).map _ at old
    rcases noted with same | ⟨q, e, is, stored, restamped⟩
    · rw [same]; exact old
    rcases restamped i with same | ⟨rfl, r, was', now'⟩
    · rw [same]; exact old
    rw [was', Option.map_some] at old
    rw [now', Option.map_some, old]
    obtain ⟨inside, id⟩ := Trace.found old
    have facts := packet is stored _ inside id
    have alike := writes.alike now e.descriptor
    have named : (write now e.descriptor).id.val = i.val := names is stored
    have bit : r.ecn_marked = ((write now e.descriptor).ecn_marked || r.ecn_marked) := by
      rw [writes.bit]
      cases on : e.descriptor.ecn_marked with
      | false => rfl
      | true =>
        obtain ⟨q, look, mark⟩ := reports.marks _ e stored on (by change Trace.lookup i.val (observe s).packets ≠ none; rw [old]; simp)
        obtain rfl := Option.some.inj (old.symm.trans look)
        rw [Bool.true_or]; exact mark
    simp only [Trace.descriptor, DaysExecutor.PacketDescriptor.identity, copyOf, factsOf, PacketIdentity.mk.injEq] at facts
    simp only [Trace.descriptor, alike.size, alike.flow, alike.kind, facts, ← bit, named]
  · obtain ⟨e, old, same⟩ := was stored
    exact reports.marks p e old (same.trans mark) known
  · obtain ⟨e, old, same⟩ := was stored
    exact (reports.serves b mem done e old).imp same.symm.trans id

end Written

/-- The host port when the dispatcher makes this write. -/
def writing (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor)
    (port : Port (Role Kept)) : Port (Role Kept) :=
  { port with sends := fun k => match k with
      | .host => fun seen a => seen.map (·.map fun s => (s.1, write a.key.time_ns s.2))
      | .switch => port.sends .switch }

theorem writing_none {port : Port (Role Kept)} (plain : port.sends .host = fun seen _ => seen) :
    writing (fun _ d => d) port = port := by
  obtain ⟨pick, path, start, hands, ahead, departure, notes, sends⟩ := port
  simp only [writing, Port.mk.injEq, true_and]
  funext k seen a
  cases k with
  | host => simp only at plain; simp [plain]
  | switch => rfl

/-- **Where a packet with a write in its header is.** A host is the first LP of the packets
    that it sends, and each row belongs to a declared LP. So no other LP holds the packet. -/
structure Lone (image : SimulationImage (family (Role Kept))) (course : Course) (sentBits : SentBits)
    (reached : Reached Kept) : Prop where
  first : ∀ {p t : Nat} {m : NodeDescriptor}, m ∈ image.nodes → m.kind = .host → Next course p m.id t →
    (course p).head? = some m.id
  filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage sentBits).rows x k).length = (image.stateArena k).length

/-! ## The arm -/

/-- One successful emission stamps its proposal and adds it. -/
theorem emitted_one {parent : event.Event} {op : scalar.ChildEmission} {node : event.NodeId}
    {seq last : U64} {before out : Children} (owner : node = parent.target)
    (run : scalar.switch.ChildEmission.emit op node seq parent before = ok (.Ok (), last, out)) :
    ∃ phase : U16, phase.val = DaysExecutor.eventPhase (kind op.kind) ∧
      Wrote parent ⟨⟨op.time_ns, phase, parent.target, seq⟩, op.target, op.kind, op.payload⟩ seq
        before last out := by
  subst owner
  let proposal : event.Event := ⟨{ parent.key with time_ns := op.time_ns }, op.target, op.kind, op.payload⟩
  have send := PfcControl.Switch.emit_eq parent proposal seq before
  change scalar.switch.ChildEmission.emit op parent.target seq parent before = _ at send
  rw [send] at run
  by_cases full : seq.val = U64.max
  · rw [EventProof.overflow _ _ _ _ full] at run; simp at run
  have room : seq.val < U64.max := by scalar_tac
  obtain ⟨n, phase, inc, _, named, step⟩ := EventProof.emit_exact parent proposal seq before room
  dsimp only at step
  split at step
  · rename_i later
    split at step
    · obtain ⟨sent, ran, grown⟩ := step
      rw [ran] at run
      cases same run
      have fits : before.val.length < Usize.max := by assumption
      refine ⟨phase, named, ?_⟩
      obtain ⟨last', out', wrote⟩ := (can_write parent (stamped parent proposal seq phase) seq before).mpr
        ⟨room, fits, rfl, rfl, named, later⟩
      obtain ⟨_, count', grown'⟩ := wrote_spec wrote
      obtain rfl : last' = last := UScalar.eq_of_val_eq (count'.trans inc.symm)
      obtain rfl : out' = out := alloc.vec.Vec.ext _ _ (grown'.trans grown.symm)
      exact wrote
    · rw [step] at run; simp at run
  · rw [step] at run; simp at run

/-- **The token as it is sent.** -/
theorem token_sent {a : Raw} {next : Option event.PayloadId} {seq last : U64} {before out : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Wake next) a seq before = ok (.Ok (), last, out)) :
    last.val = seq.val + next.toList.length ∧
      Batch a seq before (next.toList.map fun id => Host.wake { a with payload := id } seq) last out := by
  cases next with
  | none => cases same run; exact ⟨rfl, .nil ..⟩
  | some id =>
    simp only [scalar.pfc.egress.Suffix.emit] at run
    obtain ⟨phase, named, wrote⟩ := emitted_one rfl run
    have two : phase = 2#u16 := UScalar.eq_of_val_eq named
    subst two
    exact ⟨(EventProof.wrote_spec wrote).2.1, .cons wrote (.nil ..)⟩

/-- **The two children of a service**, from the emitter's success alone. -/
theorem service_sent {v : Service} {before out : Children} {d arr last : U64}
    (arrives : v.link.arrival_time_ns v.start v.bytes = ok (.Ok arr))
    (departs : U64.checked_sub arr v.link.propagation_ns = some d)
    (run : scalar.pfc.egress.Suffix.emit (.Service v.payload d arr (.Ok v.target)) v.parent v.seq
      before = ok (.Ok (), last, out)) :
    ∃ next, Sent v before d arr next last out := by
  simp only [scalar.pfc.egress.Suffix.emit] at run
  obtain ⟨⟨r, next, mid⟩, first, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨one, phase1, wrote1⟩ := emitted_one rfl first
  obtain ⟨two, phase0, wrote2⟩ := emitted_one rfl run
  obtain rfl : one = 1#u16 := UScalar.eq_of_val_eq phase1
  obtain rfl : two = 0#u16 := UScalar.eq_of_val_eq phase0
  exact ⟨next, arrives, departs, .cons wrote1 (.cons wrote2 (.nil ..))⟩

/-- The marks of the wire after the packet at position `i` left the queue. -/
theorem remarked {q : List Nat} {i id : Nat} (at' : q[i]? = some id) (unique : q.Nodup) (bit : Nat → Bool) :
    (q.eraseIdx i ++ [id]).filter bit = remark (q.filter bit) id := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have rest : q.eraseIdx i = q.filter (· != q[i]) := by
    rw [← List.Nodup.erase_getElem unique i fits, unique.erase_eq_filter]
  rw [List.filter_append, rest, remark, List.filter_filter, List.filter_filter]
  congr 1
  · exact List.filter_congr fun _ _ => Bool.and_comm ..
  · cases on : bit q[i] <;> simp [on]

/-- The same with a new CE bit for the packet that leaves. It keeps an old one. -/
theorem remarked_at {q : List Nat} {i id : Nat} (at' : q[i]? = some id) (unique : q.Nodup) (bit : Nat → Bool) (now : Bool)
    (keeps : (q.filter bit).contains id = true → now = true) :
    (q.eraseIdx i).filter bit ++ [id].filter (fun _ => now) = remark (atService (q.filter bit) id now) id := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have rest : q.eraseIdx i = q.filter (· != q[i]) := by
    rw [← List.Nodup.erase_getElem unique i fits, unique.erase_eq_filter]
  have less : (q.eraseIdx i).filter bit = (q.filter bit).filter (· != q[i]) := by
    rw [rest, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm ..
  rw [less]
  unfold atService remark
  cases now with
  | false =>
    have off : (q.filter bit).contains q[i] = false := by
      cases h : (q.filter bit).contains q[i] with
      | false => rfl
      | true => cases keeps h
    simp only [off, List.filter_cons, List.filter_nil, Bool.false_eq_true, false_and, ite_false]
  | true =>
    by_cases old : q[i] ∈ q.filter bit
    · simp only [old, not_true_eq_false, and_false, ite_false]
      simp only [List.contains_iff_mem.mpr old, List.filter_cons, List.filter_nil, ite_true]
    · simp only [old, not_false_eq_true, and_self, ite_true]
      simp

/-- The host port with the paths and the records that the run fixed. -/
abbrev portOf (HPCC : Bool) (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (other : Port (Role Kept)) :
    Port (Role Kept) := hostPort HPCC fix.carried (pathsOf fix.chosen) other

/-- **The card of the host takes a sender**, which then builds its packet. -/
def SenderNext (sentBits : SentBits) (x : Rust) (n : RustTime.image.NodeDescriptor) : Prop :=
  ∃ R, (hosts sentBits x)[n.state_slot.val]? = some R ∧ ∃ p, takes R.rest.net R.rest.state (Row.seen x R) = some (.sender p)

/-- `SenderNext`, from the state of the LP. -/
def TakesSender (n : NodeDescriptor) (_ : Raw) (s : RoleState (family (Role Kept)) n.kind) : Prop :=
  match n.kind, s with
  | .host, s => ∃ p, takes s.privateState.rest.net s.privateState.rest.state s.privateState.waiting = some (.sender p)
  | .switch, _ => False

/-- A packet that leaves changes nothing of the card but the place of the next round. -/
theorem spend_others (kept : Kept) (packet : Seen) (round : (othersOf kept).turns = true) :
    othersOf (spend kept packet) = othersOf kept := by
  have card : waitingOf (billed packet (rounded packet kept.state.pfc)) = waitingOf kept.state.pfc ∧
      turnsOf kept.state.generators.val.length (billed packet (rounded packet kept.state.pfc)) =
        turnsOf kept.state.generators.val.length kept.state.pfc := by
    have round : turnsOf kept.state.generators.val.length kept.state.pfc = true := round
    rw [round]
    revert round
    rcases kept.state.pfc with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rcases packet with _ | p <;>
      simp only [billed, rounded, bill, waitingOf, turnsOf, Option.map_none, Option.map_some, Option.all_none, Option.all_some,
        decide_eq_true_eq, true_and, implies_true] <;>
      split <;> simp
  unfold othersOf spend Kept.leave
  exact congrArg₂ (fun w t => (⟨_, _, _, _, _, _, _, w, t, _⟩ : Others)) card.1 card.2

/-- **The arm `host_tx_ready`** when the card takes the queue or nobody, at every host port, with and without PFC,
    credits and HPCC, with a write into the packet that leaves. -/
theorem ready_writes {HPCC SPRAY : Bool}
    {write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor} {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {fits : Facts → Prop} {body : Body (family (Role Kept))}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (writes : HeaderWrites write)
    (lone : (∃ t d, write t d ≠ d) → Lone image course fix.sent reached)
    (routes : ReadyRoutes d (step HPCC SPRAY) write)
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxReady body reached)
    (into : ∀ {n a mark s seq rows req r}, ¬TakesSender n a s →
      Serves image (writing write (portOf HPCC fix other)) .HostTxReady n a mark s seq rows req r → body .HostTxReady n a mark s seq rows req r)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)) :
    HandlesCase buf image body fix.marks .HostTxReady fun x n _ => ¬SenderNext fix.sent x n := by
  intro x shown before n h a old children slot this queue sync wf live mem owner role call read ran
  subst this
  let via := pathsOf fix.chosen
  have call' : Call d image fix.marks (hostStorage fix.sent).timers x shown before n .HostTxReady a old
      children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have here' := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, trace⟩ := sync.valid
  have shape : handler .HostTxReady = (.host, .txReady) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxReady := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have isHost : n.kind = .Host := by
    cases k : n.kind with
    | Host => rfl
    | Switch => simp only [descriptor, k] at kindN; cases kindN
  obtain ⟨blank, x1, empty, arm, wrote⟩ := routes isHost kindA ran
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here' call'
  have point := run.cuts here' call'
  have told := run.marked here' call'
  have begun := fun {seq rows req r} => run.begun (seq := seq) (rows := rows) (req := req) (r := r) here' call'
  have sends := run.sent here' call'
  have given := run.hands here' call'
  have rowAt : ∀ m ∈ image.nodes, ∀ r, ((hostStorage fix.sent).rows x m.kind)[m.stateSlot]? = some r →
      before.localState m = decode (R := Role Kept) ((hostStorage fix.sent).table x) r :=
    fun m mem r at3 => SwitchArm.input (sync.arena m mem) at3
  have onNet : x.image = net := (run.still trace).1
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  -- The values that the run fixed for a packet that waits here.
  have intact : ∀ p ∈ (before.localState mid).serviceQueue, ¬IsHeader x p := by
    intro p waits marked
    have here := (point.state.queued mid mem p waits).mpr marked
    exact NodeKind.noConfusion (point.state.port mid mem p waits here)
  have uncutHere : ∀ {R : Row Kept} {i p : Nat}, (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue[i]? = some p →
      image.headerAt id p = false := by
    intro R i p at3 waits
    have here : p ∈ (before.localState mid).serviceQueue := by
      rw [rowAt mid mem R at3]; exact List.mem_of_getElem? waits
    exact Bool.eq_false_iff.mpr fun h => intact _ here ((point.state.queued mid mem _ here).mp h)
  have known : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e},
      (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      kindOf e.descriptor.kind ≠ .roceTrimmed ∧ Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v → v = via e.descriptor.id := by
    intro R i payload e at3 waits stored named
    have here : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [rowAt mid mem R at3]; exact List.mem_of_getElem? waits
    have plain : kindOf e.descriptor.kind ≠ .roceTrimmed := fun h => intact _ here ⟨e, stored, h⟩
    have identity : fix.identity payload.val = some (factsOf e.descriptor) :=
      run.known trace _ _ (by
        change (packets x payload.val).map (fun e => (factsOf e.descriptor).original net) = _
        rw [stored, Option.map_some, Facts.intact (show (factsOf e.descriptor).kind ≠ .roceTrimmed from plain)])
    obtain ⟨⟨t, is, travels⟩, path⟩ := run.waits trace mid mem _ here
    obtain rfl := Option.some.inj (identity.symm.trans is)
    obtain ⟨w, now, fixed⟩ := path (by
      change (packets x payload.val).map _ ≠ none
      rw [stored]; simp)
    refine ⟨plain, listed.agrees (by rw [named]; exact identity) plain, by rw [listed.packet identity]; exact travels, fun decoded => ?_⟩
    rw [chosen_decodes stored now decoded, named]
    simp only [via, pathsOf, fixed, Option.join_some]
  have recorded : ∀ {payload : event.PayloadId} {e}, packets x payload.val = some e →
      Known reached payload.val := fun stored => ⟨x, before, trace, by rw [stored]; simp⟩
  have single : ∀ R, (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue.Nodup := by
    intro R at3
    have := sound.copies _ mem
    rw [rowAt mid mem R at3] at this
    exact (List.nodup_append.mp this).1
  -- The packet that leaves reaches the next LP of its course.
  have ahead : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e link via'} {t : U64},
      (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok via' →
      pathVia x.image via' R.rest.state.egress_link e.descriptor = some (link, t) → link.source = n.id →
      via' = via e.descriptor.id ∧ Next course payload.val id t.val := by
    intro R i payload e link via' t at3 waits stored named decoded path source
    obtain ⟨plain, agrees, lane, path'⟩ := known at3 waits stored named
    obtain rfl := path' decoded
    have onward := wired.onward agrees (onNet ▸ path) (by rw [named]; exact recorded stored)
      (by rw [named]; exact lane) ⟨fun h => absurd h plain, fun _ => by
        rw [named, source, show n.id.val = id from owner'.trans owner.symm]; exact uncutHere at3 waits⟩
    refine ⟨rfl, ?_⟩
    have next := onward.2.1
    rw [named, source, show n.id.val = id from owner'.trans owner.symm] at next
    exact next
  have apart : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e link via'} {t : U64},
      (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok via' →
      pathVia x.image via' R.rest.state.egress_link e.descriptor = some (link, t) →
      link.source = n.id → ∀ n' ∈ x.image.nodes.val, n'.id = t → Absent fix.sent x (descriptor n') payload.val := by
    intro R i payload e link via' t at3 waits stored named decoded path source n' declared aim r there holds
    have onward := (ahead at3 waits stored named decoded path source).2.after (distinct _)
    have member := wired.nodes n' (onNet ▸ declared)
    have here : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [rowAt mid mem R at3]; exact List.mem_of_getElem? waits
    have copy : payload.val ∈ (before.localState (descriptor n')).wireCopies := by
      rw [rowAt _ member r there]; exact List.mem_append_left _ holds
    have named' : (descriptor n').id = t.val := congrArg UScalar.val aim
    have back := (on.queued mid mem _ here).1 _ member (fun eq => onward.ne (by rw [← named', eq])) copy
    rw [named'] at back
    exact Nat.lt_asymm back.2.2 onward.2.2
  obtain ⟨seq0, R, N, oldRow, first, F1, T⟩ : ∃ seq0 R N, (hosts fix.sent x)[n.state_slot.val]? = some R ∧
      seq0.val = R.cursor ∧ Shifted fix.sent x x1 n.state_slot.val N ∧
        Took fix.sent HPCC SPRAY x x1 n a blank children seq0 R N := by
    obtain ⟨_, old, _, ⟨seq, N, first, F, T⟩ | ⟨place, _, _, _, _, _, _, picks, _⟩⟩ := took real.whole isHost real.single real.store
      (fun _ link here port => (run.still trace).orderly here link port) single (fun at3 _ => apart at3) arm
    · exact ⟨seq, _, N, old, first, F, T⟩
    · exact absurd ⟨_, old, _, picks⟩ queue
  have input : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table x) R :=
    rowAt mid mem R oldRow
  have off : ¬TakesSender mid a (before.localState mid) := fun ⟨p, picks⟩ => queue ⟨R, oldRow, p, by rw [input] at picks; exact picks⟩
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : fix.marks a = false :=
    run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have busyR : R.busy = none := T.free
  let p := (decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table x) R).privateState
  let bits := (decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    rw [input]; simp only [decode, busyR, p, bits, Option.toList_none]
  have unique : R.queue.Nodup := single R oldRow
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := hostStorage fix.sent) ids range mem
  have opened : R.rest.net = net := by
    have := List.mem_of_getElem? oldRow
    obtain ⟨i, inside, eq⟩ := List.getElem_of_mem this
    simp only [hosts, List.getElem_mapIdx] at eq
    rw [← eq]; exact onNet
  have start : seq0.val = cursorAt (hostStorage fix.sent) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 : ((hostStorage fix.sent).rows x .host)[n.state_slot.val]? = some R := oldRow
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]; exact first
  have real1 := T.real F1 oldRow real
  have W := wrote real1.whole real1.store
  have F := W.shifted F1
  -- The packet that leaves waited here, and this LP is not the end of its course.
  have left : serviced x1 n = N.busy := serviced_row (by
    rw [F1.own, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldRow).1])
  have went : ∀ {q : Nat}, serviced x1 n = some q →
      q ∈ (before.localState mid).serviceQueue ∧ (∃ t, Next course q id t) ∧ ∃ e ∈ children.val, e.payload.val = q := by
    intro q is
    cases T with
    | idle _ _ after => rw [left, after] at is; exact absurd (is.symm.trans busyR) nofun
    | @serve i payload e link target arrival departure last via' pick sent' =>
      obtain ⟨_, at'', after, stored, named, store, table, lengths, source, choice, path, arrives, departs, send, handed, sacked, records, _⟩ := sent'
      let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, seq0, 0, false⟩
      obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
      obtain ⟨_, _, _, _, grown⟩ := sent_result sent
      have grown : children.val = _ := grown
      rw [left, after] at is
      obtain rfl : payload.val = q := Option.some.inj is
      rw [input]
      exact ⟨List.mem_of_getElem? (show R.queue[i]? = _ from at''), ⟨_, (ahead oldRow at'' stored named choice path source).2⟩,
        _, grown ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
  have previous : ∀ p e', packets shown p = some e' → ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
    intro p e' now
    obtain ⟨e1, mid1, _, one⟩ := W.same writes p e' now
    obtain ⟨e0, old, two⟩ := T.same p e1 mid1
    exact ⟨e0, old, one.id.trans two.id, one.size.trans two.size, one.flow.trans two.flow,
      one.kind.trans two.kind, one.edge.trans two.edge, one.dated.trans two.dated, one.choice.trans two.choice⟩
  have ready : (project fix.marks a).kind = .txReady := by change kind a.kind = _; rw [kindA]; rfl
  have valid : EventCopyValid image (wire a false) := by
    have h := point.valid (by rw [ready]; decide)
    rwa [project, silent] at h
  have early : ∀ {q e}, q ∈ (before.localState mid).serviceQueue → packets x q = some e →
      BeforeCut image (project fix.marks a) (children.val.map (project fix.marks)) q := by
    intro q e waits old
    refine point.before q (.inl ?_) (intact q waits) ?_
    · change (packets x q).map _ ≠ none
      rw [old]; simp
    · rintro ⟨e', now, marked⟩
      obtain ⟨v, was, alike⟩ := previous _ _ now
      exact intact q waits ⟨v, was, alike.kind.symm.trans marked⟩
  have lengths : saved shown.packets = saved x.packets := by
    rw [W.lengths]
    cases T with
    | idle _ _ _ same => rw [same]
    | serve _ sent => exact sent.lengths
  have clean := lining.2.ready sound live ready
  have serving : ∀ q, ((hostStorage fix.sent).table shown).serving q =
      (((hostStorage fix.sent).table shown) q).map Resident.seen :=
    fun q => serving_clear _ _ _ ((congrFun lengths q).trans (clean q))
  have elsewhere : ∀ {q : Nat}, serviced x1 n ≠ some q →
      (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q := by
    intro q other
    refine Eq.trans ?_ (T.table q)
    change (packets shown q).map _ = (packets x1 q).map _
    rw [W.elsewhere other]
  have foreign : ∀ (k : NodeKind) (i : Nat) (r : Row (Role Kept k)), ((hostStorage fix.sent).rows x k)[i]? = some r →
      ¬(k = mid.kind ∧ i = mid.stateSlot) → ∀ q ∈ r.wire,
      (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q := by
    intro k i r at3 other q inside
    by_cases here : serviced x1 n = some q
    swap; · exact elsewhere here
    by_cases changes : ∃ t d, write t d ≠ d
    · obtain ⟨waits, ⟨t, next'⟩, _⟩ := went here
      obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
      rw [(lone changes).filled trace k] at fits'
      obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
      have copy : q ∈ (before.localState m).wireCopies := by rw [rowAt m declared' r at3]; exact inside
      have back := (on.queued mid mem _ waits).1 m declared' (fun eq => other (by subst eq; exact ⟨rfl, rfl⟩)) copy
      have head := (lone changes).first mem rfl next'
      obtain ⟨rest'', eq⟩ := List.head?_eq_some_iff.mp head
      have low := back.2.2
      have zero : (course q).idxOf id = 0 := by rw [eq]; exact List.idxOf_cons_self
      exact absurd low (by change ¬(course q).idxOf m.id < (course q).idxOf id; rw [zero]; exact Nat.not_lt_zero _)
    · have same : ∀ t d, write t d = d := fun t d => by_contra fun ne => changes ⟨t, d, ne⟩
      refine Eq.trans ?_ (T.table q)
      change (packets shown q).map _ = (packets x1 q).map _
      rw [W.table]
      simp only [same, ite_self, Option.map_id']
  have rows' : (hostStorage fix.sent).rows shown .host =
      ((hostStorage fix.sent).rows x .host).set n.state_slot.val N := F.own
  have stateN : Wrote (hostStorage fix.sent) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact F.switches
      others := fun k i r at' other => .of (foreign k i r at' other) fun q busy => by
        rw [serving, serving_clear _ _ _ (clean q), foreign k i r at' other q (List.mem_append_right _ busy)] }
  have real' := W.real writes real1
  have issuedN : N.rest.payloads = R.rest.payloads := by
    cases T with
    | idle _ _ after => rw [after]
    | serve _ sent => rw [sent.after]; rfl
  have quiet : Quiet x shown := senders_kept oldRow F.own (by
    cases T with
    | idle _ _ after => rw [after]; exact ⟨rfl, rfl⟩
    | serve _ sent => rw [sent.after]; exact ⟨rfl, spend_others _ _ ((run.still trace).attended.row oldRow).2⟩) (switches_kept (.inl F.switches)) F.calm
  have waits : p.waiting = Row.seen x R := rfl
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role Kept)) mid.kind},
      Serves image (writing write (portOf HPCC fix other)) .HostTxReady mid a (fix.marks a) (before.localState mid)
        seq rows none r → seq.val = cursorAt (hostStorage fix.sent) image x id →
      children.val = rows.map Recorded.event →
      decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table shown) N = r.nextState →
      N.cursor = seq.val + rows.length →
      (∀ {i : Nat} {v : Service} {arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        (v.arrival arr nxt).wire ∈ r.children →
        Next course v.payload.val mid.id v.target.val) →
      (∀ row ∈ rows, fix.marks row.event = row.marked) →
      (∀ m ∈ image.nodes, ∀ p, HostArm.held shown m p = HostArm.held x m p ∨
        m = mid ∧ (p ∈ r.nextState.wireCopies ∨ Arrives (project fix.marks a) ∧ a.payload.val = p) ∨
        ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id) →
      (∀ c ∈ r.children, Arrives c → SwitchArm.content shown c.payload ≠ none) →
      ∃ seq rows req r, Shown buf image body fix.marks before x shown mid .HostTxReady a children seq rows req r := by
    intro seq rows r body started batch written advanced forwards marked records alive
    refine ⟨seq, rows, none, r, ⟨into off body, started, batch, marked, ?_, ?_, ?_, ?_, fun sees => ?_,
      .none (.of F.net F.choices) (by rw [show r.observedPackets = [] from congrArg Ledger.Notes.packets (Serves.silent (fun _ _ _ => rfl) body)]; rfl)⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [F.timers, List.append_nil]
    · change Model.arena (hostStorage fix.sent) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem advanced
    · have travels := body.travels course forwards mem
      have wire := body.effects before
      have grows : payloads (before.localState mid) ≤ payloads r.nextState := by
        rw [← written, input]
        exact Nat.le_of_eq issuedN.symm
      have on' := on.step distinct wf.1 ids mem live.1 owner travels
      have issued' := issued.step (e := project fix.marks a) wf.1 ids mem (body.issues issued mem grows)
      have keeps := body.keeps on distinct mem owner travels
      have moves : Moves image (counters payloads) course before mid (project fix.marks a) r := by
        have old : ∀ p, (p ∈ r.nextState.serviceQueue ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) →
            ¬Unused image before p := fun p used unused =>
          unused.1 mid mem (List.mem_append_left _ (body.old p (used.imp (List.mem_append_left _) fun sent => sent)))
        exact ⟨travels, fun p waits unused => absurd unused (old p (.inl waits)),
          fun c inside came unused => absurd unused (old _ (.inr ⟨c, inside, came, rfl⟩)),
          fun c inside timer => absurd timer.1 (body.untimed c inside), keeps.starts,
          fun c inside => ⟨fun came => absurd came (body.sourceless c inside), fun came => absurd came (body.untimed c inside)⟩, grows, keeps.copies, on, issued,
          on', issued'⟩
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued',
        ⟨lining.1.step trivial, lining.2.service (net := net) wf.1 sound live ready point.state mem
          (fun p e held => listed.packet (run.known trace _ _ (by
            change (packets x p).map _ = _
            rw [held]; rfl))) previous lengths body.completes⟩,
        next (into off body) (started.trans (congrFun sync.cursor id)) batch marked
          ((congrArg (fun t => t.val) F.timers).trans sync.valid.1)
          (stores (s := before) (n := mid) (r := r) (e := project fix.marks a)
            (run.still trace) F.net quiet (.of F.net F.choices) real'.store previous grows
            (fun p waits => body.old p (.inl (List.mem_append_left _ waits))) records
            (fun p => by
              by_cases here : serviced x1 n = some p
              · exact .inr (.inl (went here).1)
              · refine .inl (Eq.trans ?_ (congrFun T.content p))
                unfold SwitchArm.content
                rw [W.elsewhere here]) alive (fun c inside timer => body.untimed c inside timer.1)
             (fun c inside kind => body.old _ (.inr ⟨c, inside, .inl kind, rfl⟩)) mem body.portUse
             (body.resides (reads := reads SPRAY net fits payloads) (x := x) (y := shown) (fun p other => by
               refine Eq.trans ?_ (congrFun T.content p)
               change SwitchArm.content shown p = _
               unfold SwitchArm.content
               rw [W.elsewhere fun is => ?_]
               obtain ⟨c, inside, eq⟩ := (went is).2.2
               rw [batch] at inside
               obtain ⟨row, here, rfl⟩ := List.mem_map.mp inside
               exact other row.wire (by rw [body.wires]; exact List.mem_map_of_mem here) eq) alive)) moves⟩
      · intro r inside; exact fine r (F.switches ▸ inside)
      · exact sound.step wf.1 ids mem live.1 owner wire.wire keeps
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
    · -- The common handler records nothing, and the write changes no record.
      have none' : r.observedPackets = [] := congrArg Ledger.Notes.packets (Serves.silent (fun _ _ _ => rfl) body)
      have marks1 : ∀ {p e'}, packets x1 p = some e' →
          ∃ e, packets x p = some e ∧ e.descriptor.ecn_marked = e'.descriptor.ecn_marked := by
        intro p e' now
        have same : (packets x1 p).map _ = (packets x p).map _ := T.table p
        rw [now] at same
        obtain ⟨e, old, eq⟩ := Option.map_eq_some_iff.mp same.symm
        exact ⟨e, old, congrArg Model.Resident.marked eq⟩
      refine W.reports writes (fun {q e1} sent now => ?_) (Reports.step sees wf (.of (es := []) (Serves.silent (fun _ _ _ => rfl) body).symm) (.silent T.silent)
        (fun p e' now => .inr (.inr ⟨fun _ q mem => (by rw [none'] at mem; cases mem), .inl (marks1 now)⟩))
        fun c inside done e' now => ?_)
      · obtain ⟨e0, old, alike⟩ := T.same q e1 now
        have waits := (went sent).1
        have uncut := early waits old
        have prev := point.state.retained _ point.pending q uncut.original uncut.earlier
        have plain : (factsOf e0.descriptor).kind ≠ .roceTrimmed := fun h => intact q waits ⟨_, old, h⟩
        have known := run.known trace q ((factsOf e0.descriptor).original net) (by
          change (packets x q).map _ = _
          rw [old]; rfl)
        rw [Facts.intact plain] at known
        intro d mem id
        change d ∈ r.observedPackets.foldl _ _ at mem
        rw [none', List.foldl_nil] at mem
        rw [prev d mem id, listed.packet known, copyOf, alike.facts]
      · refine .trans ?_ (begun (into off body) (started.trans (congrFun sync.cursor id)) batch marked c inside done)
        change _ = (packets shown c.payload).any _
        rw [W.table]; beta_reduce; rw [now]
        simp only [Option.map_some, Option.any_some]
        split
        · exact (writes.bit _ _).symm
        · rfl
  cases T with
  | idle _ pick after same none' records =>
    refine finish (seq := seq0) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, ⟨localMarks, valid⟩, rfl, ?_⟩
      start ?_ ?_ ?_ ?_ (by simp) (fun _ _ _ => .inl (by rw [W.held, records]))
      fun c inside => absurd inside List.not_mem_nil
    · rw [show (writing write (portOf HPCC fix other)).pick mid.kind p.rest a R.queue p.waiting = none by
        change picked R.rest (Row.seen x R) = none
        simp [picked, pick]]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · have tables : ∀ q, (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q :=
        fun q => elsewhere (by rw [left, after]; exact fun is => absurd (is.symm.trans busyR) nofun)
      rw [after]
      simp only [decode, idleFrame, spent, p, bits, busyR, Option.toList_none, List.map_nil, tables]
    · rw [after, first]; rfl
    · intro i v _ _ _ _ none''
      simp [idleFrame] at none''
  | @serve i payload e link target arrival departure last via' pick sent' =>
    obtain ⟨_, at'', after, stored, named, store, table, lengths, source, choice, path, arrives, departs, send, handed, sacked, records, _⟩ := sent'
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, seq0, 0, bits.contains payload.val⟩
    have atR : R.queue[i]? = some payload.val := at''
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    obtain ⟨_, _, _, count, grown⟩ := sent_result sent
    have waitsHere : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [input]; exact List.mem_of_getElem? atR
    have entry : (hostStorage fix.sent).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨plain, agrees, lane, _⟩ := known oldRow atR stored named
    have wireless : blank = noChildren := alloc.vec.Vec.ext _ _ empty
    obtain ⟨rfl, forwards⟩ := ahead oldRow atR stored named choice path source
    have forwarded : ∀ {d : RustTime.image.PacketDescriptor}, d.flow = e.descriptor.flow →
        d.kind = e.descriptor.kind → pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link d =
          pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link e.descriptor := by
      intro d flow kind'; simp only [pathVia, pathOf, onward, flow, kind']
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain ⟨peer, _, channel⟩ := wired.onward agrees (onNet ▸ path) (by rw [here]; exact recorded stored)
      (by rw [here]; exact lane) ⟨fun h => absurd h plain, fun _ => by
        rw [here, source, show n.id.val = id from owner'.trans owner.symm]; exact uncutHere oldRow atR⟩
    have ours : link.source = a.target := by rw [source]; exact UScalar.eq_of_val_eq owner'
    have linked : linkOf net R.rest.state.egress_link = some link := by
      rw [← onNet]; exact via_link path
    have uncut := early waitsHere stored
    have whole : image.headerAt id payload.val = false := Bool.eq_false_iff.mpr fun h =>
      intact _ waitsHere ((point.state.queued mid mem _ waitsHere).mp h)
    have fromHost : image.headerAt a.target.val payload.val = false := owner ▸ whole
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := fun _ _ => by
          have bytes := agrees.size plain
          rw [here] at bytes
          unfold SimulationImage.wireBytes
          exact (ite_eq_right (show ¬image.headerAt a.target.val payload.val = true by rw [fromHost]; decide)).trans bytes
        lane := lane, path := channel }
    have waitI : p.waiting[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((hostStorage fix.sent).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, atR]; simp [entry]
    -- The record that feedback hands to the next LP is the run's.
    have hands' : (writing write (portOf HPCC fix other)).hands .host p.rest p.waiting i v := by
      intro q is
      rw [waitI, Option.join_some] at is
      obtain rfl := Option.some.inj is
      constructor
      · intro on feedback
        obtain ⟨n', declared, aim, hops, mine, theirs⟩ := handed on feedback
        have arrival' := given (v.arrival arrival nxt).event (by rw [grown]; simp)
          (.inl rfl) (.inl ⟨waitsHere, forwards⟩) _ (wired.nodes n' (onNet ▸ declared)) (congrArg UScalar.val aim)
        have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
        change (fix.carried payload.val target.val).1 = R.rest.records payload.val
        rw [mine, ← aimed]
        exact (congrArg Prod.fst (arrival'.trans (congrFun (congrFun W.held _) _))).trans theirs
      · intro ack
        obtain ⟨n', declared, aim, reply, mine, theirs⟩ := sacked ack
        have arrival' := given (v.arrival arrival nxt).event (by rw [grown]; simp)
          (.inl rfl) (.inl ⟨waitsHere, forwards⟩) _ (wired.nodes n' (onNet ▸ declared)) (congrArg UScalar.val aim)
        have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
        change (fix.carried payload.val target.val).2 = R.rest.options payload.val
        rw [mine, ← aimed]
        exact (congrArg Prod.snd (arrival'.trans (congrFun (congrFun W.held _) _))).trans theirs
    have leaves' : serviced x1 n = some payload.val := by rw [left, after]
    -- The packet in service has the write, and it keeps its bit.
    have stored1 : packets shown payload.val = some { e with
        resident := { e.resident with transmitters := e.resident.transmitters + 1 }
        descriptor := write a.key.time_ns e.descriptor } := by
      rw [W.table, table]
      change Option.map _ (if payload.val = payload.val then _ else _) = _
      rw [ite_eq_left rfl, Option.map_some, ite_eq_left leaves']
    have entry1 : (hostStorage fix.sent).table shown payload.val =
        some { resident e with packet := write a.key.time_ns (resident e).packet } := by
      change (packets shown payload.val).map resident = _
      rw [stored1, Option.map_some]
      exact congrArg some (congrArg₂ (fun bit packet => (⟨bit, e.sourceTime, packet⟩ : Model.Resident))
        (writes.bit _ _) (writes.plain _ _ false).symm)
    have leftover : ∀ q ∈ R.queue.eraseIdx i, (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q := by
      intro q inside
      refine elsewhere fun is => ?_
      obtain rfl := Option.some.inj (leaves'.symm.trans is)
      obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp atR
      rw [← List.Nodup.erase_getElem unique i fits, eq] at inside
      exact ((List.Nodup.mem_erase_iff unique).mp inside).1 rfl
    -- The run fixes the bit that the packet keeps until it completes.
    have bitS : ((hostStorage fix.sent).table shown payload.val).any Resident.marked =
        bits.contains payload.val := by
      rw [show ((hostStorage fix.sent).table shown payload.val).any Resident.marked =
        ((hostStorage fix.sent).table x payload.val).any Resident.marked by rw [entry1, entry]; rfl]
      have old' : bits = R.queue.filter fun i => ((hostStorage fix.sent).table x i).any Resident.marked := by
        simp only [bits, decode, busyR, Option.toList_none, List.filter_nil, List.append_nil]
      rw [old', Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      exact ⟨fun bit => ⟨List.mem_of_getElem? atR, bit⟩, And.right⟩
    have markS : (reads (H := Kept) SPRAY net fits payloads).mark shown payload.val = bits.contains payload.val := by
      rw [← bitS]
      change (packets shown payload.val).any _ = ((packets shown payload.val).map resident).any _
      cases packets shown payload.val <;> rfl
    have sentS : fix.sent .host n.state_slot.val payload.val = bits.contains payload.val := by
      rw [← markS]
      exact sends { v.done departure with marked := v.marked }.event (by rw [grown]; simp) rfl
        owner.symm (.inl waitsHere)
    have marked' : ∀ row ∈ servicePair v departure arrival nxt, fix.marks row.event = row.marked := by
      have keys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧
          before.nextOriginSeq id ≤ e.key.origin_seq.val := by
        have cursor : seq0.val = before.nextOriginSeq id := start.trans (congrFun sync.cursor id)
        intro e' mem'
        rw [grown, empty] at mem'
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at mem'
        rcases mem' with rfl | rfl
        · exact ⟨owner.symm, cursor.ge⟩
        · refine ⟨owner.symm, ?_⟩
          change _ ≤ nxt.val
          have later : nxt.val = seq0.val + 1 := (ServiceProof.sent_result sent).2.2.1
          omega
      intro row inside
      have at'' := told keys row.event (by
        rw [grown]; exact List.mem_append_right _ (List.mem_map.mpr ⟨row, inside, rfl⟩))
      refine at''.trans ?_
      simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> exact markS
    have leaves : Leaves (k := mid.kind) image (writing write (portOf HPCC fix other)) a seq0 p R.queue bits i v
        departure arrival nxt none :=
      { parent := rfl, hop := rfl, at' := atR
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, waitI, rfl, by
          change pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link _ = _
          exact (forwarded rfl rfl).trans (by rw [opened, ← onNet]; exact path)⟩
        marked := Bool.or_false _
        gain := fun marked fresh => False.elim (fresh (List.contains_iff_mem.mp marked))
        order := fun m atHost _ => by
          rw [project, silent] at uncut
          exact uncut.service (by rw [atHost]; exact fromHost)
        copies := fun b inside => by
          obtain ⟨row, mem, rfl⟩ := List.mem_map.mp inside
          have here : project fix.marks row.event ∈ children.val.map (project fix.marks) :=
            List.mem_map_of_mem (by rw [grown]; exact List.mem_append_right _ (List.mem_map_of_mem mem))
          rw [project, marked' row mem] at here
          have pair : row.wire.payload = payload.val ∧ row.wire.kind ≠ .retransmissionTimeout := by
            simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl <;> exact ⟨rfl, by nofun⟩
          exact (uncut.sent _ here pair.1 pair.2).1
        sent := ⟨_, _, _, .nil _ _, wireless ▸ sent⟩, routed := routed, handed := hands' }
    refine finish (seq := seq0) (rows := servicePair v departure arrival nxt)
      (r := (serveFrame image mid p
        { started p ((writing write (portOf HPCC fix other)).start .host p.rest p.waiting i a) i seq0.val with
          serving := (writing write (portOf HPCC fix other)).sends .host p.waiting[i]?.toList a } R.queue bits i v
        departure arrival nxt).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, ⟨localMarks, valid⟩, rfl, ?_⟩
      start ?_ ?_ ?_ ?_ marked' ?_ ?_
    · rw [show (writing write (portOf HPCC fix other)).pick mid.kind p.rest a R.queue p.waiting = some i by
        change picked R.rest (Row.seen x R) = some i
        exact pick]
      exact ⟨v, departure, arrival, nxt, leaves,
        fun _ mem => (nomatch (show _ ∈ (none : Option Recorded) from mem)), rfl, rfl⟩
    · rw [grown, empty]; rfl
    · rw [after]
      have old' : bits = R.queue.filter fun i => ((hostStorage fix.sent).table x i).any Resident.marked := by
        simp only [bits, decode, busyR, Option.toList_none, List.filter_nil, List.append_nil]
      have marksN : ((R.queue.eraseIdx i).filter
          fun i => ((hostStorage fix.sent).table shown i).any Resident.marked) ++
            [payload.val].filter (fun _ => fix.sent .host n.state_slot.val payload.val) = remark bits payload.val := by
        rw [List.filter_congr fun q inside => by rw [leftover q inside], sentS, old', ← remarked atR unique,
          List.filter_append]
        congr 1
        rw [← old', ← bitS, entry1]
        simp only [List.filter_cons, List.filter_nil, entry]
        rfl
      have servingN : [payload.val].map ((hostStorage fix.sent).table shown).serving =
          (writing write (portOf HPCC fix other)).sends .host p.waiting[i]?.toList a := by
        rw [waitI]
        simp only [List.map_cons, List.map_nil, serving, entry1]
        rfl
      have waitingN : ((R.queue.eraseIdx i).map fun i => ((hostStorage fix.sent).table shown i).map Resident.seen) =
          p.waiting.eraseIdx i := by
        rw [List.map_congr_left fun q inside => by rw [leftover q inside], ← List.eraseIdx_map]; rfl
      have restN : (writing write (portOf HPCC fix other)).start .host p.rest p.waiting i a =
          spend R.rest (some (resident e).seen) := by
        change spend R.rest p.waiting[i]?.join = _
        rw [waitI, Option.join_some]
      have keptMarks : atService bits v.payload.val v.marked = bits := atService_old _ _
      simp only [decode, Option.toList_some, marksN, servingN, waitingN, count, serveFrame, keptMarks]
      have both : started p ((writing write (portOf HPCC fix other)).start .host p.rest p.waiting i a) i seq0.val =
          started p (spend R.rest (some (resident e).seen)) i seq0.val := by rw [restN]
      exact congrArg (fun q => (⟨{ q with serving := (writing write (portOf HPCC fix other)).sends .host p.waiting[i]?.toList a },
        R.queue.eraseIdx i, [payload.val], remark bits payload.val⟩ : RoleState (family (Role Kept)) .host)) both.symm
    · rw [after]; exact count
    · intro _ v' _ _ _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        simp only [serveFrame, Option.toList_none, List.nil_append, servicePair, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at same'
        rcases same' with eq | eq
        · cases congrArg DaysExecutor.Event.kind eq
        · exact ⟨UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.payload eq),
            UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.target eq)⟩
      rw [eq.1, eq.2]
      exact forwards
    · intro m declared p
      rw [W.held]
      refine (records m p).imp_right ?_
      rintro ⟨rfl, ours | ⟨n', declared', aim, there⟩⟩
      · exact .inl ⟨sole owned declared mem ours, .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩
      · obtain rfl := sole owned declared (wired.nodes n' (onNet ▸ declared')) there
        exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .inl rfl, rfl,
          (congrArg UScalar.val aim).symm⟩
    · intro c inside _
      have eq : c.payload = payload.val := by
        have inside : c ∈ (servicePair v departure arrival nxt).map Recorded.wire := inside
        simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl <;> rfl
      have shows := content_waits real (k := .host) (R := R) (List.mem_of_getElem? oldRow) (List.mem_of_getElem? atR) stored
      rw [eq]
      unfold SwitchArm.content at shows ⊢
      rw [stored1]
      rw [stored] at shows
      revert shows
      cases terminal : e.resident.terminal <;> simp [terminal]

/-- A run without a header write. -/
theorem ready_plain {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} (routes : Routes d .HostTxReady (step HPCC SPRAY)) :
    ReadyRoutes d (step HPCC SPRAY) fun _ d => d := by
  intro x n a old y out _ _ ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  exact ⟨blank, _, empty, ran, fun _ store => ⟨⟨_, _, rfl⟩, store, by funext q; simp, rfl, .inl rfl⟩⟩

end DispatchProof.HostArm
