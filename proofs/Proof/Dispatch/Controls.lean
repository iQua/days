import Proof.Dispatch.AnswerFits
import Proof.Dispatch.HostAlarm
import Proof.Dispatch.StageLanding

/-! # A control packet at a host

A pause frame and a credit return end at the host, change the link control of the host, and may let its card send again. So
the host asks its card, and sends itself a token if the card would take a packet. `controlReplies` is this step. `Controls`
says what one kind of packet does to the link control. `control_arrival` proves that the shipped engine takes the step, for
each kind whose handler does what `LinkMoved` says. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-! ## The step -/

/-- **What one kind of control packet does to the link control of its host.** The arguments are the packet, its event, the
    egress link of the host, the link control before and after, and whether the host asks its card. -/
abbrev Controls := image.PacketDescriptor → Raw → event.LinkId → image.HostPfcState → image.HostPfcState → Bool → Prop

/-- **What a control packet does to its host.** No packet joins the queue. `token` is the packet that the host's next token
    names, if the host gets one. -/
def controlReplies (sent : Sent) (controls : Controls) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet link link' asks after, ∃ token : Option event.PayloadId, Brings sent a packet ∧ input.privateState.rest.state.pfc = some link ∧
      controls packet a input.privateState.rest.state.egress_link link link' asks ∧
      after = { input.privateState.rest with state := { input.privateState.rest.state with pfc := some link' } } ∧
      token.map (·.val) = (if asks then tokenAt input after else none) ∧
      plan = { rest := after, wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := token.toList.map fun p => ⟨a.target, .TxReady, p, a.key.time_ns⟩ } ∧
      timer = none

theorem ids_once {a b : Option event.PayloadId} (same' : a.map UScalar.val = b.map UScalar.val) : a = b := by
  cases a <;> cases b <;> simp_all [UScalar.eq_equiv]

/-- **The state and the event fix the step**, if they fix what the packet does to the link control. -/
theorem controlReplies_once {sent : Sent} {controls : Controls}
    (unique : ∀ {packet a egress link one two b b'}, controls packet a egress link one b → controls packet a egress link two b' →
      one = two ∧ b = b') :
    ∀ {k input a plan plan' timer timer'}, controlReplies sent controls k input a plan timer →
      controlReplies sent controls k input a plan' timer' → plan = plan' ∧ timer = timer' := by
  intro k input a plan plan' timer timer' one two
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, link, link1, asks, after, token, came, port, step, rfl, named, rfl, rfl⟩ := one
  obtain ⟨p', link', link1', asks', after', token', came', port', step', rfl, named', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := Option.some.inj (port.symm.trans port')
  obtain ⟨rfl, rfl⟩ := unique step step'
  obtain rfl := ids_once (named.trans named'.symm)
  exact ⟨rfl, rfl⟩

/-! ## The shipped handlers -/

/-- What the shipped handler of one kind did: the packet ended, the link control changed, and the host asked its card if
    `asks`. `z` is the run before the question. -/
structure LinkMoved (controls : Controls) (x y z : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (s : image.HostState) (link link' : image.HostPfcState) (asks : Bool) (blank out : Children) : Prop where
  port : s.pfc = some link
  step : controls packet a s.egress_link link link' asks
  frame : Framed x z (UScalar.cast .Usize node.state_slot) s { s with pfc := some link' }
  store : StoreProof.StoreInv StoreProof.payloadOf z.packets
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets z)
  /-- Each packet that is left keeps its saved length. -/
  lengths : ∀ p, packets z p ≠ none → saved z.packets p = saved x.packets p
  asked : if asks then scalar.host.TransitionState.ask_card z node a blank = ok (.Ok (), y, out) else y = z ∧ out = blank

/-- What a kind of control packet leaves alone: the senders that wait at the card, and the records of the packets on their
    way. It reads none of these records. -/
structure Controls.Fair (controls : Controls) : Prop where
  keeps : ∀ {packet a egress link link' asks}, controls packet a egress link link' asks →
    waitingOf (some link') = waitingOf (some link) ∧ (∀ n, turnsOf n (some link') = turnsOf n (some link)) ∧
      recordsOf (some link') = recordsOf (some link)
  bare : ∀ {packet a egress link link' asks}, controls packet a egress link link' asks →
    ∃ m m', unrecorded (some link) = some m ∧ unrecorded (some link') = some m' ∧ controls packet a egress m m' asks
  plain : ∀ {packet a egress link link' asks}, controls packet a egress link link' asks → kindOf packet.kind ≠ .feedback
  /-- It is no header of a cut packet. -/
  whole : ∀ {packet a egress link link' asks}, controls packet a egress link link' asks → kindOf packet.kind ≠ .roceTrimmed

/-- The host after the question. -/
def askedAt (s : image.HostState) (link : image.HostPfcState) (token : Option event.PayloadId) (cursor : U64) : image.HostState :=
  { s with pfc := some link, tx_ready_pending := s.tx_ready_pending || token.isSome, next_origin_seq := cursor }

/-- **The question to the card, or none.** `token` names the packet of `tokenOf`. -/
theorem LinkMoved.answers {controls : Controls} {x y z : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {s : image.HostState} {link link' : image.HostPfcState} {asks : Bool} {blank out : Children}
    (C : LinkMoved controls x y z node a packet s link link' asks blank out) (fair : controls.Fair) (whole : x.local_node = none)
    (still : Still x.image x) (owner : node.id = a.target) :
    ∃ token last, y.packets = z.packets ∧
      token.map (·.val) = (if asks then tokenOf (s.in_service.map (·.val)) s.tx_ready_pending x.image { s with pfc := some link' }
        (seenOf z s.queue.contents) (s.queue.contents.map (·.val)) else none) ∧
      Framed x y (UScalar.cast .Usize node.state_slot) s (askedAt s link' token last) ∧
      scalar.pfc.egress.Suffix.emit (.Wake token) a s.next_origin_seq blank = ok (.Ok (), last, out) := by
  have asked := C.asked
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have host := C.frame.read
  rw [slotted] at host
  cases asks with
  | false =>
    obtain ⟨rfl, rfl⟩ := asked
    exact ⟨none, s.next_origin_seq, rfl, rfl, by simpa [askedAt] using C.frame, rfl⟩
  | true =>
    simp only [ite_true] at asked ⊢
    have now : (states z.hosts)[node.state_slot.val]? = some { s with pfc := some link' } := by
      rw [C.frame.states, slotted, List.getElem?_set_self (List.getElem?_eq_some_iff.mp host).1]
    obtain ⟨waiting, turns, _⟩ := fair.keeps C.step
    obtain ⟨old, round⟩ := still.attended.at' (slot := node.state_slot.val) (l := s.generators.val)
      (by rw [senders, List.getElem?_map, host]; rfl) (by rw [others, List.getElem?_mapIdx, host]; rfl)
    obtain ⟨t, last, token, stored, told, F, send⟩ := ask_at (x := z) (C.frame.whole.trans whole) C.store owner (fun t here => by
      obtain rfl := Option.some.inj (now.symm.trans here)
      rw [C.frame.net]
      refine ⟨?_, (turns _).trans (C.port ▸ round)⟩
      change Attended _ _ (waitingOf (some link'))
      rw [waiting, ← C.port]; exact old) asked
    have at' := F.read
    rw [slotted] at at'
    obtain rfl := Option.some.inj (now.symm.trans at')
    rw [C.frame.net] at told
    exact ⟨token, last, stored, told, C.frame.trans F, send⟩

/-! ## The case of the arm -/

/-- **A control packet at a host** is the step `controlReplies`, in every run. `does` is what the shipped handler of the kind
    did, and `replies` the step of the whole arm. -/
theorem control_arrival {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {controls : Controls}
    {case : Rust → RustTime.image.NodeDescriptor → Raw → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, controlReplies fix.content controls .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (tokens : Tokens image net) (fair : controls.Fair)
    (does : ∀ {x y : Rust} {n : RustTime.image.NodeDescriptor} {a : Raw} {old out : Children} {before},
      Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before →
      descriptor n ∈ image.nodes → handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind) →
      case x n a → n.id = a.target → d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, out) →
      ∃ blank e z s link link' asks, blank.val = [] ∧ packets x a.payload.val = some e ∧
        LinkMoved controls x y z n a e.descriptor s link link' asks blank out)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival case := by
  intro x shown before n h a old children slot this is sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  obtain ⟨blank, e, z, s, link, link', asks, empty, stored, C⟩ := does sync mem role is own ran
  have still := run.still there
  have still' : Still x.image x := by rw [still.image]; exact still
  obtain ⟨token, last, stays, told, F, send⟩ := C.answers fair real.whole still' own
  obtain ⟨waiting, turns, records⟩ := fair.keeps C.step
  obtain ⟨bare, bare', port, port', step⟩ := fair.bare C.step
  have slotted : (UScalar.cast .Usize n.state_slot).val = n.state_slot.val := by simp
  have host := F.read
  have hosts' := F.states
  rw [slotted] at host hosts'
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  let ops : List scalar.ChildEmission := token.toList.map fun p => ⟨a.target, .TxReady, p, a.key.time_ns⟩
  obtain ⟨count, batch⟩ := token_sent send
  have wires : (token.toList.map fun id => Host.wake { a with payload := id } s.next_origin_seq).map Recorded.wire =
      emits a s.next_origin_seq.val ops := by
    simp only [ops]; cases token <;> rfl
  have held' : packets shown = packets z := by simp only [packets, stays]
  have records' : recordsOf (askedAt s link' token last).pfc = recordsOf s.pfc := by rw [C.port]; exact records
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := n.state_slot.val) (s := s) (s' := askedAt s link' token last) rfl records' fun _ => rfl
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored (fair.whole C.step))
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; exact fair.plain C.step
  refine answering (SPRAY := SPRAY) (mark := none) (reply := none) (echoes := false) (later := [])
    (ops := ops) (rows := token.toList.map fun id => Host.wake { a with payload := id } s.next_origin_seq) (req := none) (timer := none)
    owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran
    (s := s) (s' := askedAt s link' token last) ⟨host, hosts', F.indices, ⟨F.switches, F.bytes, F.orders⟩, F.whole.trans real.whole,
      F.net, F.segments, F.calm.flag, by rw [stays]; exact C.store,
      ⟨packets z, C.ends, by simp, held'⟩, (fun p there => by rw [stays]; exact C.lengths p (by rw [← held']; exact there)), rfl,
      (KeepsPaths.of F.net F.choices).weaken fun _ => False.elim, Nat.le_refl _, rfl, rfl, by
        simp only [askedAt, ops, List.length_map]; exact count⟩ empty batch wires ?_
    (Reception.renewed (.same rfl rfl rfl (card := ⟨by rw [C.port]; exact waiting, fun n => by rw [C.port]; exact turns n⟩)))
    trivial (by rw [F.timers]; simp)
    (fun silent _ => data_effect other silent) (by simp) (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host host hosts' F.switches (fun _ _ => by rw [records']) fun _ _ => rfl)) ?_
    (ends := none) (logged := ⟨e, stored, .silent F.silent⟩) (now := fun o mem is => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; rfl) (names := fun o mem _ => by
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      rw [Option.mem_toList.mp inside] at told
      cases asks with
      | false => cases told
      | true =>
        refine (tokenOf_from told.symm).imp id ?_
        rintro ⟨g, sender, t, timer, same⟩ data
        have typed := tokens.here still (List.mem_of_getElem? host) sender ((timer_fixed g).trans timer)
        have same : t.val = p.val := same
        rw [same] at typed
        exact absurd (typed.symm.trans data) (by decide)) (trimmed := untrimmed stored (fair.whole C.step) (by simp)) (silent := by simp)
  · intro row inside
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨rfl, rfl, .inl rfl⟩
  · -- The token of the card, from what waits in the queue of the model.
    let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
    have waits := waits_seen mem kindN sync host live.1 call C.ends
    have seen : seenOf z s.queue.contents = input.privateState.waiting := by
      change _ = (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen
      rw [seenOf, List.map_map]
      refine List.map_congr_left fun o waiting => ?_
      exact (seesIn_table sentBits z o.val).trans ((waits o waiting).trans (seesIn_table sentBits x o.val).symm)
    have state : erase (askedAt s link' token last) = { erase s with pfc := some bare' } := by
      simp only [erase, askedAt, port']
    refine includes ⟨e.descriptor, bare, bare', asks, _, token, (brought run there live.1 call stored).1, ?_, step, rfl, ?_, ?_, rfl⟩
    · change unrecorded s.pfc = _; rw [C.port]; exact port
    · rw [told, seen]
      cases asks with
      | false => rfl
      | true =>
        simp only [ite_true]
        rw [tokenAt, ← tokenOf_erase]
        change tokenOf _ _ _ _ _ _ = tokenOf ((s.in_service.map (·.val)).toList.head?) _ _ _ _ _
        rw [Option.head?_toList]
        have : erase { s with pfc := some link' } = { erase s with pfc := some bare' } := by simp only [erase, port']
        rw [this]; rfl
    · dsimp only
      rw [rest, state]
      rfl

end DispatchProof.HostArm
