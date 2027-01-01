import Proof.Dispatch.HostArm
import Proof.Dispatch.FrameSupport
import Proof.Dispatch.Injection
import Proof.Dispatch.Settles
import Proof.Dispatch.TcpTimeoutArm

/-! # The arm of a host whose card takes a sender

The sender builds its packet and the host sends it at once, in one call (`departs`). `sender_handles` shows that this call is
one step of `Builds`, with the drafts `senderDrafts`. In a run with Swift the dispatcher also writes the time into the
packet. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof Sizes

variable {sentBits : SentBits} {write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor}
  {image : SimulationImage (family (Role Kept))}

/-- The write goes to the new packet, because this packet is in service. -/
theorem Launch.written {x y z : Rust} {place : Nat} {R N : Row Kept} {D : Draft Kept} {seq now : U64}
    (L : Launch sentBits x y place R N D seq now) (writes : HeaderWrites write) (W : Written write y z (some D.packet.id.val) now) :
    Launch sentBits x z place R N { D with packet := write now D.packet } seq now := by
  have id : (write now D.packet).id = D.packet.id := (writes.alike _ _).id
  have enter : ∃ e, packets z D.packet.id.val = some e ∧ e.descriptor = write now D.packet ∧ e.sourceTime = some now.val ∧
      e.resident.terminal = false ∧ e.resident.transmitters = 1 := by
    obtain ⟨e, stored, eq, time, alive, one⟩ := L.enter
    refine ⟨{ e with descriptor := write now e.descriptor }, ?_, by rw [eq], time, alive, one⟩
    rw [W.table]; simp [stored]
  have kept : ∀ p, p ≠ D.packet.id.val → packets z p = packets x p := fun p other =>
    (W.elsewhere (fun is => other (Option.some.inj is).symm)).trans (L.kept p other)
  have store := W.store
  have lengths' := W.lengths
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
  exact { old := L.old, own := L.own, switches := L.switches, free := L.free, same := by rw [L.same]; simp [id]
          start := L.start, whole := L.whole, single := L.single, store := store, net := L.net, absent := by simp only [id]; exact L.absent
          intact := by rw [(writes.alike _ _).kind]; exact L.intact, lengths := lengths'.trans L.lengths
          enter := by simp only [id]; exact enter, plain := (writes.bit _ _).trans L.plain
          kept := by simp only [id]; exact kept }

/-- The record of a packet that the run knows. -/
theorem Listed.record {identity : Nat → Option SwitchArm.Facts} (listed : Listed image identity) {d : RustTime.image.PacketDescriptor}
    (known : identity d.id.val = some (factsOf d)) : Trace.descriptor kindOf d = recordOf image d.id.val d.ecn_marked := by
  simp only [recordOf, listed.packet known, Trace.descriptor, PacketIdentity.toDescriptor, factsOf]

/-- The token of a sender that waits at the card. -/
theorem token_fixed {g : RustTime.image.FlowGeneratorState} {token : event.PayloadId} (waits : scalar.card.waits g = ok true)
    (owned : scalar.card.token g = ok (some token)) : tokenIn (fixedOf g) = some token := by
  unfold scalar.card.token at owned
  unfold scalar.card.waits at waits
  cases kind : g.kind <;> simp only [kind] at owned waits <;>
    first
    | (cases same waits; done)
    | (obtain rfl := Option.some.inj (same owned)
       simp only [tokenIn, fixedOf, kind])

/-- **The arm `host_tx_ready` when the card takes a sender.** -/
theorem sender_handles {HPCC SPRAY PORTS : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {fits : SwitchArm.Facts → Prop} {body : Body (family (Role Kept))}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (writes : HeaderWrites write) (ordinary : HPCC = true → Routing.adaptive net = false)
    (routes : ReadyRoutes d (step HPCC SPRAY PORTS) write)
    (wired : Wired image net (pathsOf fix.chosen) course (Identified net fits fix.identity))
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (tokens : Tokens image net) (lone : OneSender net) (sprayer : Sprayer SPRAY net)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (filled : ∀ {x s}, reached x s → Filled fix.sent image x)
    {scope : MachineState (family (Role Kept)) → Prop}
    (supports : ∀ {s}, scope s → Supported image net fix.marks d.cut s)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxReady body reached)
    (into : ∀ {n a mark s seq rows req r}, TakesSender n a s →
      Builds image (senderDrafts write (pathsOf fix.chosen)) .HostTxReady n a mark s seq rows req r → body .HostTxReady n a mark s seq rows req r)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)) :
    HandlesFrom buf image body fix.marks .HostTxReady scope (fun x n _ => SenderNext fix.sent x n) := by
  intro x shown before n h a old children slot prior this sender sync wf live mem owner role call read ran
  subst this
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
  have released := fun {req r} => run.released (r := r) (req := req) here' call'
  have told := run.marked here' call'
  have sends := run.sent here' call'
  have made' := run.made here' call'
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here' call'
  have drew := run.drew here' call'
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have point := run.cuts here' call'
  have rowAt : ∀ m ∈ image.nodes, ∀ r, ((hostStorage fix.sent).rows x m.kind)[m.stateSlot]? = some r →
      before.localState m = decode (R := Role Kept) ((hostStorage fix.sent).table x) r :=
    fun m mem r at3 => SwitchArm.input (sync.arena m mem) at3
  have still : Still net x := run.still trace
  have onNet : x.image = net := still.image
  have eqN : descriptor n = ⟨a.target.val, .host, n.state_slot.val⟩ := by
    rw [← own]; simp only [descriptor, isHost]; rfl
  generalize descriptor n = m at *
  subst eqN
  let mid : NodeDescriptor := ⟨a.target.val, .host, n.state_slot.val⟩
  have single : ∀ R, (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue.Nodup := by
    intro R at3
    have := sound.copies _ mem
    rw [rowAt mid mem R at3] at this
    exact (List.nodup_append.mp this).1
  obtain ⟨R1, at1, p, picks⟩ := sender
  obtain ⟨s, oldRow, free, ⟨_, _, _, _, _, T, _⟩ | ⟨place, class', card', x0, x2, between, outbound, taken, port, waits, kept0, F, frame, serve⟩⟩ :=
    took real.whole isHost real.single (by rw [onNet]; exact ordinary) real.store (fun _ link here port => still.orderly here link port) single
      (fun {_ _ _ _ _ _ _} at3 asks => by
        obtain rfl := Option.some.inj (at1.symm.trans at3)
        rw [picks] at asks; cases asks) arm
  · obtain rfl := Option.some.inj (at1.symm.trans oldRow)
    exfalso
    cases T with
    | idle _ pick => rw [picks] at pick; cases pick
    | serve pick => simp [picked, picks] at pick
  have input : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table x) _ :=
    rowAt mid mem _ oldRow
  have count : x.image.nodes.val.length = image.nodes.length := by rw [onNet, nodes]
  have low : a.target.val < x.image.nodes.val.length := by rw [count]; exact small _ mem
  have above : ∀ p, p % image.nodes.length = a.target.val → s.next_payload_seq.val ≤ p / image.nodes.length →
      ¬Below image (counters payloads) before p := by
    intro p home least below
    have := below mid mem home.symm
    rw [input] at this
    exact Nat.not_lt.mpr least this
  have hostAt : (states x.hosts)[n.state_slot.val]? = some s := by simpa using F.read
  have support : ∀ {g : RustTime.image.FlowGeneratorState}, s.generators.val[place.val]? = some g →
      ∀ h, g.kind = .Falcon h → FrameSupport image x.image before n.state_slot.val a fix.marks s place g := by
    intro g sits
    rw [onNet]
    exact supports prior mem kindA live (by rw [input]; rfl) sits
      (from_image still (List.mem_of_getElem? hostAt) (List.mem_of_getElem? sits))
  have phase : a.key.phase.val = 2 :=
    (sound.phases _ live.1).trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  obtain ⟨N, link, g, count', token, o, port', target, via, timers, front, due, dest, next', last, D⟩ :=
    departs real (by rw [onNet]; exact ordinary) own (by simpa [row, Row.busy] using free) (onNet ▸ still) F kept0 taken port waits frame serve
      (single _ oldRow) low (fun p home least inside => by
        rw [count] at home least
        have unused := (issued.fresh (above p home least)).1 mid mem
        rw [input] at unused
        exact unused (List.mem_append_left _ inside)) phase (fun P waits h kind => by
          rw [own] at P
          exact (support P.sender h kind).prepare P waits)
  let R : Row Kept := row fix.sent (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  -- The packet in service gets the write, and it is the new one.
  have busy : serviced x1 n = some o.packet.id.val := by
    refine (serviced_row (sentBits := fix.sent) (R := N) ?_).trans ?_
    · have := D.launch.own
      change hosts fix.sent x1 = (hosts fix.sent x).set _ _ at this
      rw [this, List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldRow).1]
    · rw [D.launch.same]; rfl
  have W := wrote (D.launch.whole.trans real.whole) D.launch.store
  rw [busy] at W
  have L : Launch fix.sent x shown n.state_slot.val R N (o.draft write R.rest a place link token port' target) s.next_origin_seq
      a.key.time_ns := D.launch.written writes W
  have alike : Alike (write a.key.time_ns o.packet) o.packet := writes.alike _ _
  have idW : (write a.key.time_ns o.packet).id = o.packet.id := alike.id
  have netW : shown.image = x1.image := by obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; rfl
  have sprayW : shown.spray = x1.spray := by obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; rfl
  have timersW : shown.superseded_timers = x1.superseded_timers := by obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; rfl
  have calmW : Calm x1 shown := by obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; exact ⟨rfl, rfl, rfl⟩
  have calm : Calm x shown := ⟨calmW.1.trans D.calm.1, calmW.2.trans D.calm.2, calmW.3.trans D.calm.3⟩
  have number : o.packet.id.val = idOf x.image.nodes.val.length a.target.val s.next_payload_seq.val := by
    rw [made D.sending.names, nodes_total D.sending.counted]; rfl
  have counted : o.packet.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val = o.packet.id.val / image.nodes.length := by
    rw [← count, number, idOf_mod low, idOf_div low]; exact ⟨rfl, rfl⟩
  have fresh : ¬Below image (counters payloads) before o.packet.id.val := above _ counted.1 (Nat.le_of_eq counted.2)
  -- What the run knows of the packet.
  have at' : s.generators.val[place.val]? = some g := D.sending.sender
  have busyG : ¬Idle g := by unfold Idle; rw [(waits_free D.waits).1]; nofun
  have fit : fits (factsOf (write a.key.time_ns o.packet)) := by
    rw [alike.facts]
    exact sized _ (Edges.fits_data still (OneSender.single lone) (l := s.generators.val)
      (by unfold senders; rw [List.getElem?_map, hostAt]; rfl) at' busyG D.shipped.flow D.shipped.made)
  obtain ⟨e, stored, eqE, _⟩ := L.enter
  replace stored : packets shown o.packet.id.val = some e := by rw [← idW]; exact stored
  replace eqE : e.descriptor = write a.key.time_ns o.packet := eqE
  have ident : (reads (H := Kept) SPRAY net fits payloads).identity shown o.packet.id.val =
      some (factsOf (write a.key.time_ns o.packet)) := by
    rw [← eqE]
    exact identity_whole stored (by rw [eqE]; exact L.intact)
  have known : fix.identity o.packet.id.val = some (factsOf (write a.key.time_ns o.packet)) := made' _ _ ident fresh fit
  have knownW : fix.identity (write a.key.time_ns o.packet).id.val = some (factsOf (write a.key.time_ns o.packet)) := by
    rw [idW]; exact known
  -- A host does not cut, and the packet is new, so it leaves whole.
  have upstream : BeforeCut image (project fix.marks a) (children.val.map (project fix.marks)) o.packet.id.val := by
    refine point.before _ (.inr fresh) (fun ⟨_, was, _⟩ => ?_) fun ⟨_, now, cut⟩ => ?_
    · rw [← idW] at was; exact absurd was (by rw [show packets x (write a.key.time_ns o.packet).id.val = none from L.absent]; simp)
    · obtain rfl := Option.some.inj (stored.symm.trans now)
      rw [eqE] at cut; exact L.intact cut
  have uncutNew : image.headerAt a.target.val o.packet.id.val = false := upstream.host (n := mid) point.map ids mem rfl
  have identified : Identified net fits fix.identity (write a.key.time_ns o.packet).id.val := ⟨_, knownW, .inr fit⟩
  -- Its path.
  have steers := sprayer.steers still
  have drawn : DrawnAll SPRAY x shown [o.packet] := by
    refine steers.injected (D.draws.after netW sprayW) (fun d inside => ?_) (by simp)
    obtain rfl := List.mem_singleton.mp inside
    exact run.unnoted trace _ (.inl fresh)
  have choice : decodes SPRAY shown (write a.key.time_ns o.packet) = ok via := by
    rw [← D.choice]
    unfold decodes
    split
    · rw [alike.path]; unfold scalar.TransitionState.spray_decoded_path; rw [netW, sprayW]
    · rfl
  have chosen : (reads (H := Kept) SPRAY net fits payloads).chosen shown o.packet.id.val = some via := by
    change chosenPath SPRAY shown _ = _
    unfold chosenPath
    rw [stored, Option.bind_some, eqE, choice]
    simp only [Result.match.ok]
    cases which : via with
    | some path => rfl
    | none =>
      have off : (SPRAY && sprays shown.image (write a.key.time_ns o.packet)) = false := by
        by_contra on'
        have on' : (SPRAY && sprays x.image o.packet) = true := by
          rw [Bool.not_eq_false] at on'
          rw [← on', show sprays shown.image (write a.key.time_ns o.packet) = sprays x.image o.packet by
            unfold sprays; rw [alike.choice, alike.flow, L.net]]
        obtain ⟨path, has⟩ := (drawn.path _ (List.mem_singleton_self _)).data D.shipped.made.kind on'
        have : decodes SPRAY shown o.packet = decodes SPRAY shown (write a.key.time_ns o.packet) := by
          unfold decodes; rw [alike.path]
        rw [this, choice, which] at has
        simp at has
      simp [off]
  have adds : PreservesPaths x shown := drawn.preserves L.store fun p inside => by
    obtain rfl : p = o.packet.id.val := by simpa using inside
    exact .inl (by rw [← idW]; exact L.absent)
  have segments : Segments net shown.tcp_sent_segments := calm.2 ▸ still.sent
  have apart : ∀ i g', s.generators.val[i]? = some g' → i ≠ place.val → g'.flow ≠ g.flow := fun i g' there other flow =>
    other (OneSender.still lone still hostAt hostAt there at' flow).2
  have renewed : Renewed R.rest (R.rest.sends a.key.time_ns place o port') :=
    D.sending.renewed D.waits D.shipped.kept apart D.shipped.next' _
  have grows : R.rest.payloads ≤ (R.rest.sends a.key.time_ns place o port').payloads := by
    change s.next_payload_seq.val ≤ o.next.val
    have := D.shipped.next'
    change o.next.val = s.next_payload_seq.val + 1 at this
    omega
  have stillY : Still net shown := still.set (bits := fix.sent) L.net adds.toAddsPaths L.old L.own (by rw [L.same]; exact renewed)
    (by rw [L.same]; exact grows) calm.1 calm.3 (switches_kept (bits := fix.sent) (hosts := hosts fix.sent) (.inl L.switches)) segments
  have fixed : pathVia x.image (pathsOf fix.chosen o.packet.id) s.egress_link o.packet = some (link, target) := by
    obtain ⟨v, value, agrees⟩ := drew stillY _ _ _ ident fresh fit chosen
    rw [onNet]
    apply Trip.launched (m := mid) (u := via) rfl (wired.table.symm ▸ mem) (by rw [D.source, own])
    · simp only [pathsOf, value, Option.join_some]; exact agrees
    · rw [← onNet]; exact D.path
  -- The way of the packet.
  have pathW : pathVia net (pathsOf fix.chosen (write a.key.time_ns o.packet).id) s.egress_link (write a.key.time_ns o.packet) =
      some (link, target) := by
    rw [idW, ← fixed]
    simp only [pathVia, pathOf, onward, alike.flow, alike.forward, onNet]
  have data : kindOf (write a.key.time_ns o.packet).kind = .data := alike.kind.trans D.shipped.made.kind
  have plain : kindOf (write a.key.time_ns o.packet).kind ≠ .roceTrimmed := by rw [data]; decide
  have agrees := listed.agrees knownW plain
  have lane : (image.packetIdentity (write a.key.time_ns o.packet).id.val).kind.deliveryLane = some .service := by
    rw [listed.packet knownW]
    change (kindOf (write a.key.time_ns o.packet).kind).deliveryLane = _
    rw [data]; rfl
  obtain ⟨peer, onward, channel⟩ := wired.onward agrees pathW identified lane
    ⟨fun marked => absurd marked plain, fun _ => by rw [idW, D.source, own]; exact uncutNew⟩
  have source : link.source = a.target := D.source.trans own
  have bytes : ∀ a' next, image.wireBytes (((o.draft write R.rest a place link token port' target).service a front).arrival a' next).wire =
      ((o.draft write R.rest a place link token port' target).service a front).bytes.val := fun a' next => by
    refine Eq.trans ?_ (agrees.size plain)
    unfold SimulationImage.wireBytes
    refine ite_eq_right (show ¬image.headerAt a.target.val (write a.key.time_ns o.packet).id.val = true from ?_)
    rw [idW, uncutNew]; decide
  have routed : Routed image ((o.draft write R.rest a place link token port' target).service a front) :=
    { source := source, declared := wired.link _ _ (via_link pathW), peer := peer, bytes := bytes, lane := lane, path := channel }
  have record : Trace.descriptor kindOf (write a.key.time_ns o.packet) =
      recordOf image (write a.key.time_ns o.packet).id.val false := by
    rw [listed.record knownW, show (write a.key.time_ns o.packet).ecn_marked = false from L.plain]
  have record0 : Trace.descriptor kindOf (write a.key.time_ns o.packet) = Trace.descriptor kindOf o.packet := by
    simp only [Trace.descriptor, alike.id, alike.flow, alike.size, alike.kind, writes.bit]
  have sent : ServiceProof.Sent ((o.draft write R.rest a place link token port' target).service a front) between due dest next' last
      children := by
    have := D.sent
    rw [← idW, ← alike.size] at this
    exact this
  have travels : (factsOf (write a.key.time_ns o.packet)).travels := by
    unfold SwitchArm.Facts.travels
    rw [show (factsOf (write a.key.time_ns o.packet)).kind = .data from data]; rfl
  have takes' : TakesSender mid a (before.localState mid) := ⟨place.val, by rw [input]; exact taken⟩
  have pushed : shown.superseded_timers.val = x.superseded_timers.val ++ (o.request a.target token).toList := by
    rw [timersW]; exact D.superseded
  have timing :
      let st := before.localState mid
      let draft := o.draft write R.rest a place link token port' target
      TimerUpdateValid image mid (project fix.marks a) st
        (built image (n := mid) a s.next_origin_seq.val st.privateState R.queue st.marked draft
          (servicePair (draft.service a front) due dest next')) before.pending := by
    intro st draft
    refine released (req := o.request a.target token) ?_ (o.matches fix.marks a token) ?_
    · change shown.superseded_timers.val = _
      rw [pushed, show x.superseded_timers.val = [] from sync.valid.1, List.nil_append]
    by_cases other : ∀ h, g.kind ≠ .Falcon h
    · have kept := (D.sending.quiet other).1
      exact (no_timer _ _ _ (by change kind a.kind ≠ _; rw [kindA]; decide)
        (by simp [built, draft, Shipment.draft, kept]) before.pending).1
    obtain ⟨h, is⟩ := Classical.not_forall.mp other
    have kind' : (image.packetIdentity o.packet.id.val).kind = .data := by rw [listed.packet known]; exact data
    have flow' : (image.packetIdentity o.packet.id.val).flow = g.flow.val := by
      rw [listed.packet known]; exact congrArg UScalar.val (alike.flow.trans D.shipped.flow)
    have ok := (support at' h (Classical.not_not.mp is)).timer (seq := s.next_origin_seq) (target := target)
      (front := front) (due := due) (dest := dest) (next := next') (write := write) D.sending
      (sent_later phase D.batch D.wires)
      idW kind' flow'
      ((issued.fresh fresh).1 mid mem)
    dsimp only [draft, st]
    rw [input] at ok ⊢
    exact ok
  suffices S : ∃ seq rows req r, Shown buf image (Builds image (senderDrafts write (pathsOf fix.chosen))) fix.marks before x shown
      mid .HostTxReady a children seq rows req r by
    obtain ⟨seq, rows, req, r, S⟩ := S
    exact ⟨seq, rows, req, r, { S with op := into takes' S.op }⟩
  refine L.shown (marks := fix.marks) (course := course) (drafts := senderDrafts write (pathsOf fix.chosen)) (blank := blank)
    (timers := timers) (front := front) (fits := fits) (filled trace) owned ids distinct point run.quiet told sends buf held rest'
    sync wf live mem rfl kindA empty D.batch D.wires sent (fun t inside => ?_)
    ⟨place, _, link, g, count', token, o, port', target, by rw [input]; exact taken, by rw [input]; exact D.sending,
      by rw [input]; exact fixed, by rw [input]; rfl⟩
    ?counts grows routed ?way pushed (o.matches fix.marks a token) timing still adds
    ?noted renewed calm.1 calm.3 calm.2 segments fit ⟨travels, ?freshChosen⟩
    (fun m p => by rw [W.held, D.records]) (fun op => next (into takes' op)) run.mode ?drives ?hosted ?samePacket record ?reports
  · obtain ⟨aim, plain, which, own'⟩ := D.rings t inside
    refine ⟨aim, plain, which.imp_left fun k => ⟨k, ?_⟩⟩
    rw [own']
    exact tokens.here still (List.mem_of_getElem? hostAt) (List.mem_of_getElem? at') (token_fixed D.waits D.sending.owned)
  case counts =>
    change (write a.key.time_ns o.packet).id.val % _ = _ ∧ s.next_payload_seq.val ≤ (write a.key.time_ns o.packet).id.val / _ ∧
      (write a.key.time_ns o.packet).id.val / _ < o.next.val
    have := D.shipped.next'
    change o.next.val = s.next_payload_seq.val + 1 at this
    rw [idW]
    exact ⟨counted.1, Nat.le_of_eq counted.2, by rw [← counted.2]; omega⟩
  case way =>
    have := onward.after (distinct _)
    rwa [source] at this
  case noted =>
    intro p now
    refine (drawn.noted p now).imp_right fun inside => ?_
    change p = (write a.key.time_ns o.packet).id.val
    rw [idW]; simpa using inside
  case freshChosen =>
    change chosenPath SPRAY shown (write a.key.time_ns o.packet).id.val ≠ none
    rw [idW]
    rw [show chosenPath SPRAY shown o.packet.id.val = some via from chosen]; nofun
  case hosted =>
    intro m declared eq
    have inside := wired.nodes m declared
    have same : descriptor m = mid := List.inj_on_of_nodup_map ids inside mem eq
    have := congrArg NodeDescriptor.kind same
    cases k : m.kind with
    | Host => rfl
    | Switch => simp only [descriptor, k] at this; cases this
  case samePacket => exact listed.packet knownW
  case drives =>
    -- The draw reads the id and the flow, which the write keeps.
    have draws : DrawsAll x shown (drawing SPRAY [write a.key.time_ns o.packet]) := by
      have old : DrawsAll x shown (drawing SPRAY [o.packet]) := D.draws.after netW sprayW
      cases SPRAY with
      | false => exact old
      | true =>
        obtain ⟨z, one, rest⟩ := old
        exact ⟨z, by unfold Draws at one ⊢; rw [idW, alike.flow]; exact one, rest⟩
    refine .all draws (fun q inside => ?_) (fun q inside => ?_) (by simp)
    · rw [List.mem_singleton.mp inside]; exact data
    · rw [List.mem_singleton.mp inside]
      change drawnFor x (write a.key.time_ns o.packet).id = none
      rw [idW]
      exact unnoted (run.unnoted trace _ (.inl fresh))
  case reports =>
    intro t notes alone starts unused sees
    have notes0 : t.notes = Ledger.notes kindOf [.sourced o.packet] := by
      have one := notes_sourced (classify := kindOf) [write a.key.time_ns o.packet]
      have two := notes_sourced (classify := kindOf) [o.packet]
      simp only [List.map_cons, List.map_nil, record0] at one two
      exact notes.trans (one.trans two.symm)
    have first : Reports x1 (materializeScalarResult image mid (project fix.marks a) t before) :=
      D.launch.reports sees wf (.of notes0.symm) D.wrote (fun b inside done => (unused b inside done).trans_eq (congrArg UScalar.val idW))
        (fun q inside => (alone q inside).trans (congrArg UScalar.val idW))
        fun c inside is => ⟨(starts c inside is).1.trans (congrArg UScalar.val idW), (starts c inside is).2⟩
    refine W.reports writes (fun {q e1} sent now => ?_) first
    obtain rfl : o.packet.id.val = q := Option.some.inj sent
    obtain ⟨e', now', eq, _⟩ := D.launch.enter
    obtain rfl := Option.some.inj (now.symm.trans now')
    have packets' : t.observedPackets = [Trace.descriptor kindOf (write a.key.time_ns o.packet)] :=
      congrArg Ledger.Notes.packets (notes.trans (notes_sourced (classify := kindOf) [write a.key.time_ns o.packet]))
    have old := (point.state.retained _ point.pending _ upstream.original upstream.earlier).install (ds := t.observedPackets) fun d inside id => by
      rw [packets', record] at inside
      obtain rfl := List.mem_singleton.mp inside
      rw [idW]
      exact recordOf_identity oracle _ _
    intro d inside id
    rw [old d inside id, listed.packet known, copyOf, alike.facts, show e1.descriptor = o.packet from eq]

/-! ## Both cases -/

/-- **The step of a host at a wake of its transmitter**: the card may take a sender, which builds its packet. Otherwise a
    packet leaves the queue, or none does. -/
abbrev Wakes (image : SimulationImage (family (Role Kept))) (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor)
    (via : Paths) (port : Port (Role Kept)) : Body (family (Role Kept)) :=
  Split TakesSender (Builds image (senderDrafts write via)) (Serves image port)

/-- Only a host has a card. -/
theorem TakesSender.host {n : NodeDescriptor} {a : Raw} {s : RoleState (family (Role Kept)) n.kind}
    (role : handler .SwitchTxReady = (n.kind, kind a.kind)) : ¬TakesSender n a s := by
  obtain ⟨_, k, _⟩ := n
  obtain rfl : NodeKind.switch = k := (Prod.mk.inj role).1
  exact fun no => no

/-- A run without Swift writes nothing into a header. -/
theorem unwritten : HeaderWrites fun _ d => d := ⟨fun _ _ => .refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The id of the next packet that the host builds. -/
def nextPacket : Choice (family (Role Kept)) := fun n a s =>
  match n.kind, s with
  | .host, s => some (idOf s.privateState.rest.net.nodes.val.length a.target.val s.privateState.rest.payloads)
  | .switch, _ => none

/-- **The packet that goes into service at a wake.** -/
noncomputable def wakeChoice (port : Port (Role Kept)) : Choice (family (Role Kept)) := Split.choice TakesSender nextPacket port.choice

theorem Wakes.protocol {via : Paths} {port : Port (Role Kept)} (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Wakes image write via port) :=
  (Builds.protocol ids oracle).split (Serves.protocol ids oracle)

theorem Wakes.lawful {via : Paths} {port : Port (Role Kept)} (writes : HeaderWrites write) (machine : MachineState (family (Role Kept))) :
    Lawful image (wakeChoice port) (Wakes image write via port) := by
  refine Lawful.choose (Builds.lawful senderDrafts.once (fun {n input a d} does => ?_) machine) (Serves.lawful machine)
  obtain ⟨id, k, slot⟩ := n
  cases k with
  | switch => exact does.elim
  | host => exact congrArg some (senderDrafts.names writes does).symm

/-- **The arm `host_tx_ready`** of every host, with and without PFC, credits, HPCC and spraying. `write` is what the
    dispatcher writes into the header of the packet that leaves. -/
theorem wake_handles {HPCC SPRAY PORTS : Bool} {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (writes : HeaderWrites write) (ordinary : HPCC = true → Routing.adaptive net = false)
    (first : Lone image course fix.sent reached)
    (routes : ReadyRoutes d (step HPCC SPRAY PORTS) write)
    (wired : Wired image net (pathsOf fix.chosen) course (Identified net fits fix.identity))
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (tokens : Tokens image net) (lone : OneSender net) (sprayer : Sprayer SPRAY net)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (filled : ∀ {x s}, reached x s → Filled fix.sent image x)
    {scope : MachineState (family (Role Kept)) → Prop}
    (supports : ∀ {s}, scope s → Supported image net fix.marks d.cut s)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxReady
      (Wakes image write (pathsOf fix.chosen) (writing write (portOf net HPCC PORTS fix other))) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)) :
    HandlesFrom buf image (Wakes image write (pathsOf fix.chosen) (writing write (portOf net HPCC PORTS fix other))) fix.marks .HostTxReady scope := by
  have known : ∀ p, Known reached p → Identified net fits fix.identity p := by
    rintro p ⟨x, s, there, held⟩
    obtain ⟨e, is⟩ := Option.ne_none_iff_exists'.mp held
    have now := identity_of (SPRAY := SPRAY) (net := net) (fits := fits) (payloads := payloads) is
    exact ⟨_, run.known there _ _ now, run.fits there _ _ now⟩
  intro x shown before n h a old children slot prior this _ sync wf live mem owner role call read ran
  by_cases sender : SenderNext fix.sent x n
  · exact sender_handles owned ids oracle distinct writes ordinary routes wired listed nodes small tokens lone sprayer sized filled supports run
      (fun on op => .inl ⟨on, op⟩) buf held rest' prior this sender sync wf live mem owner role call read ran
  · exact ready_writes owned ids distinct writes ordinary first routes (wired.mono known) listed run (fun off op => .inr ⟨off, op⟩)
      buf held rest' this sender sync wf live mem owner role call read ran

end DispatchProof.HostArm
