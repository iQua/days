import Proof.Dispatch.HostReady
import Proof.Dispatch.Telemetry

/-! # The arm `host_tx_ready` at D1g's interface

`ready_handles` covers every host port: with and without PFC, credits and
HPCC. Per-packet spraying may be on or off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

/-! ## Facts of the run and of the image -/

variable {image : SimulationImage (family (Role Kept))}

/-- The image's packet table describes this packet. -/
structure Agrees (image : SimulationImage (family (Role Kept))) (d : RustTime.image.PacketDescriptor) :
    Prop where
  size : image.payloadBytes d.id.val = d.size_bytes.val
  flow : (image.packetIdentity d.id.val).flow = d.flow.val
  data : (image.packetIdentity d.id.val).kind = .data ↔ forward d.kind = true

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

/-- The image's tables describe a stored packet. -/
theorem Listed.agrees {identity : Nat → Option Facts} (listed : Listed image identity)
    {d : RustTime.image.PacketDescriptor} (known : identity d.id.val = some (factsOf d)) : Agrees image d :=
  ⟨listed.bytes known, by rw [listed.packet known]; rfl, by rw [listed.packet known, forward_kind]; simp [factsOf]⟩

/-- Two LPs of the image do not share a place in the state tables. -/
theorem sole {m n : NodeDescriptor} (owned : ExactStateOwnership image) (left : m ∈ image.nodes)
    (right : n ∈ image.nodes) (same : At m n.kind n.stateSlot) : m = n := by
  obtain ⟨_, _, _, _, one⟩ := (owned.2 _ _).mp (owned.1 n right)
  exact (one m left same.1 same.2).trans (one n right rfl rfl).symm

/-- **The run has stored the packet `p`**, in a state that it reaches. The premise on
    channels is only about these packets: what the maker of a packet owes for it
    (`Reads.fits`) is known once the packet is stored, and not before. -/
def Known {H : Type} (reached : Reached H) (p : Nat) : Prop := ∃ x s, reached x s ∧ packets x p ≠ none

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
    (∃ peer ∈ image.nodes, t.val = peer.id) ∧ Next course d.id.val l.source.val t.val ∧
      Declares image l t.val d.size_bytes.val

/-- **A host port**: `serves` picks the packet, and a credited port pays for it.
    With HPCC, feedback takes its record to the next LP. `other` is the
    switch's part. -/
def hostPort (HPCC : Bool) (carried : Carried) (via : Paths) (other : Port (Role Kept)) : Port (Role Kept) where
  pick k := match k with
    | .host => fun kept _ _ seen => serves HPCC kept.net kept.state.pfc seen
    | .switch => other.pick .switch
  path k := match k with
    | .host => fun kept packet => pathVia kept.net (via packet.id) kept.state.egress_link packet
    | .switch => other.path .switch
  start k := match k with
    | .host => fun kept seen i _ => spend HPCC kept seen[i]?.join
    | .switch => other.start .switch
  hands k := match k with
    | .host => fun kept seen i v => HPCC = true → ∀ p, seen[i]?.join = some p → reply p.2.kind = true →
        carried v.payload.val v.target.val = kept.records v.payload.val
    | .switch => other.hands .switch
  ahead k := match k with
    | .host => fun _ _ _ _ _ => none
    | .switch => other.ahead .switch

/-! ## `Real` after the call -/

variable {sentBits : SentBits} {HPCC SPRAY : Bool} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {parent : event.Event}
  {before out : alloc.vec.Vec event.Event} {seq : U64} {R N : Row Kept}

/-- The table that every LP decodes does not change. -/
theorem Took.table (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) (p : Nat) :
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p := by
  cases T with
  | idle _ _ _ same => change (packets y p).map _ = _; simp only [packets, same]; rfl
  | serve _ _ _ _ stored _ _ table => exact table_kept stored table p

theorem Took.content (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) :
    SwitchArm.content y = SwitchArm.content x := by
  cases T with
  | idle _ _ _ same => unfold SwitchArm.content; simp only [packets, same]
  | serve _ _ _ _ stored _ _ table => exact content_kept stored table

/-- The call changes no descriptor and stores no new packet. -/
theorem Took.same (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) (p : Nat)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  cases T with
  | idle _ _ _ same => exact ⟨e', by simpa only [packets, same] using now, .refl _⟩
  | serve _ _ _ _ stored _ _ table =>
    rw [table] at now
    beta_reduce at now
    split at now
    · rename_i here; subst here
      obtain rfl := Option.some.inj now
      exact ⟨_, stored, .refl _⟩
    · exact ⟨e', now, .refl _⟩

theorem Took.free (T : Took sentBits HPCC SPRAY x y node parent before out seq R N) : R.busy = none := by
  cases T with
  | idle free => exact free
  | serve free => exact free

/-- **`Real` survives the call.** -/
theorem Took.real (T : Took sentBits HPCC SPRAY x y node parent before out seq R N)
    (F : Shifted sentBits x y node.state_slot.val N) (old : (hosts sentBits x)[node.state_slot.val]? = some R)
    (real : Real (hostStorage sentBits) x) : Real (hostStorage sentBits) y := by
  have rows : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set node.state_slot.val N :=
    F.own
  have old : ((hostStorage sentBits).rows x .host)[node.state_slot.val]? = some R := old
  have entry : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧
      e'.resident.terminal = e.resident.terminal ∧
      e.resident.transmitters + (if N.busy = some p then 1 else 0) ≤ e'.resident.transmitters := by
    intro p e' stored'
    cases T with
    | idle free _ after same =>
      refine ⟨e', by simpa only [packets, same] using stored', rfl, ?_⟩
      have : N.busy = none := by rw [after]; exact free
      simp [this]
    | @serve _ payload e _ _ _ _ _ _ _ _ _ after stored _ _ table =>
      have busy : N.busy = some payload.val := by rw [after]
      rw [table] at stored'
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
    | serve _ _ _ after => rw [after]; exact fun _ mem => List.mem_of_mem_eraseIdx mem
  refine ⟨F.whole.trans real.whole, F.single, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ store => exact store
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

/-- The host port with the paths and the records that the run fixed. -/
abbrev portOf (HPCC : Bool) (fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)) (other : Port (Role Kept)) :
    Port (Role Kept) := hostPort HPCC fix.carried (pathsOf fix.chosen) other

/-- **The arm `host_tx_ready`** at every host port, with and without PFC,
    credits and HPCC. Per-packet spraying may be on or off. -/
theorem ready_handles {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostTxReady (step HPCC SPRAY))
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxReady
      (Serves image (portOf HPCC fix other)) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (hosts fix.sent) good course payloads reached)) :
    HandlesAt buf image (Serves image (portOf HPCC fix other)) fix.marks .HostTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  let via := pathsOf fix.chosen
  have call' : Call d image fix.marks (hostStorage fix.sent).timers x shown before n .HostTxReady a old
      children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have here' := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨blank, empty, arm⟩ := routes ran
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, trace⟩ := sync.valid
  have shape : handler .HostTxReady = (.host, .txReady) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxReady := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here' call'
  have told := run.marked here' call'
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
  have known : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e},
      (hosts fix.sent x)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v → v = via e.descriptor.id := by
    intro R i payload e at3 waits stored named
    have here : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [rowAt mid mem R at3]; exact List.mem_of_getElem? waits
    have identity : fix.identity payload.val = some (factsOf e.descriptor) :=
      run.known trace _ _ (by
        change (packets x payload.val).map _ = _
        rw [stored]; rfl)
    obtain ⟨⟨t, is, travels⟩, path⟩ := run.waits trace mid mem _ here
    obtain rfl := Option.some.inj (identity.symm.trans is)
    obtain ⟨w, now, fixed⟩ := path (by
      change (packets x payload.val).map _ ≠ none
      rw [stored]; simp)
    refine ⟨listed.agrees (by rw [named]; exact identity), by rw [listed.packet identity]; exact travels, fun decoded => ?_⟩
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
    obtain ⟨agrees, lane, path'⟩ := known at3 waits stored named
    obtain rfl := path' decoded
    have onward := wired.onward agrees (onNet ▸ path) (by rw [named]; exact recorded stored)
      (by rw [named]; exact lane)
    refine ⟨rfl, ?_⟩
    have next := onward.2.1
    rw [named, source, show n.id.val = id from owner'.trans owner.symm] at next
    exact next
  obtain ⟨seq0, R, N, oldRow, first, F, T⟩ := took real.whole real.single real.store single (by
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
    exact Nat.lt_asymm back.2.2 onward.2.2) arm
  have input : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage fix.sent).table x) R :=
    rowAt mid mem R oldRow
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
  have rows' : (hostStorage fix.sent).rows shown .host =
      ((hostStorage fix.sent).rows x .host).set n.state_slot.val N := F.own
  have stateN : Wrote (hostStorage fix.sent) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact F.switches
      others := fun k i r at' other => .of fun i' mem => T.table i' }
  have tables : (hostStorage fix.sent).table shown = (hostStorage fix.sent).table x := funext T.table
  have real' := T.real F oldRow real
  have issuedN : N.rest.payloads = R.rest.payloads := by
    cases T with
    | idle _ _ after => rw [after]
    | serve _ _ _ after => rw [after]; rfl
  have quiet : Quiet x shown := senders_kept oldRow F.own (by
    cases T with
    | idle _ _ after => rw [after]; exact ⟨rfl, rfl⟩
    | serve _ _ _ after => rw [after]; exact ⟨rfl, rfl⟩) (switches_kept (.inl F.switches)) F.calm
  have waits : p.waiting = Row.seen x R := rfl
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role Kept)) mid.kind},
      Serves image (portOf HPCC fix other) .HostTxReady mid a (fix.marks a) (before.localState mid)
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
      ∃ seq rows req r, Shown buf image (Serves image (portOf HPCC fix other)) fix.marks before x shown
        mid .HostTxReady a children seq rows req r := by
    intro seq rows r body started batch written advanced forwards marked records alive
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked, ?_, ?_, ?_, ?_, nofun⟩⟩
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
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued', lining.step trivial,
        next body (started.trans (congrFun sync.cursor id)) batch marked
          ((congrArg (fun t => t.val) F.timers).trans sync.valid.1)
          (stores (run.still trace) F.net quiet (.of F.net F.choices) real'.store T.same grows
            (fun p waits => body.old p (.inl (List.mem_append_left _ waits))) records
            (fun p => .inl (congrFun T.content p)) alive (fun c inside timer => body.untimed c inside timer.1)
            fun c inside kind => body.old _ (.inr ⟨c, inside, .inl kind, rfl⟩)) moves⟩
      · intro r inside; exact fine r (F.switches ▸ inside)
      · exact sound.step wf.1 ids mem live.1 owner wire.wire keeps
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
  cases T with
  | idle _ pick after same none' records =>
    refine finish (seq := seq0) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_ (by simp) (fun _ _ _ => .inl (by rw [records]))
      fun c inside => absurd inside List.not_mem_nil
    · rw [show (portOf HPCC fix other).pick mid.kind p.rest a R.queue p.waiting = none by
        change serves HPCC R.rest.net R.rest.state.pfc _ = none
        rw [opened, ← onNet]; exact pick]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · rw [tables, after]
      simp only [decode, idleFrame, spent, p, bits, busyR, Option.toList_none]
    · rw [after, first]; rfl
    · intro i v _ _ _ _ none''
      simp [idleFrame, servicePair] at none''
  | @serve i payload e link target arrival departure last via' _ pick at'' after stored named store table
      source choice path arrives departs send handed records =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, seq0, 0, bits.contains payload.val⟩
    have atR : R.queue[i]? = some payload.val := at''
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    obtain ⟨_, _, _, count, grown⟩ := sent_result sent
    have waitsHere : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [input]; exact List.mem_of_getElem? atR
    have entry : (hostStorage fix.sent).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨agrees, lane, _⟩ := known oldRow atR stored named
    have wireless : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
    obtain ⟨rfl, forwards⟩ := ahead oldRow atR stored named choice path source
    have forwarded : ∀ {d : RustTime.image.PacketDescriptor}, d.flow = e.descriptor.flow →
        d.kind = e.descriptor.kind → pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link d =
          pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link e.descriptor := by
      intro d flow kind'; simp only [pathVia, pathOf, onward, flow, kind']
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain ⟨peer, _, channel⟩ := wired.onward agrees (onNet ▸ path) (by rw [here]; exact recorded stored)
      (by rw [here]; exact lane)
    have ours : link.source = a.target := by rw [source]; exact UScalar.eq_of_val_eq owner'
    have linked : linkOf net R.rest.state.egress_link = some link := by
      rw [← onNet]; exact via_link path
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := by have := agrees.size; rw [here] at this; exact this
        lane := lane, path := channel }
    have waitI : p.waiting[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((hostStorage fix.sent).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, atR]; simp [entry]
    -- The record that feedback hands to the next LP is the run's.
    have hands' : (portOf HPCC fix other).hands .host p.rest p.waiting i v := by
      intro on q is feedback
      rw [waitI, Option.join_some] at is
      obtain rfl := Option.some.inj is
      obtain ⟨n', declared, aim, hops, mine, theirs⟩ := handed on feedback
      have arrival' := given (v.arrival arrival nxt).event (by rw [grown]; simp)
        (.inl rfl) (.inl ⟨waitsHere, forwards⟩) _ (wired.nodes n' (onNet ▸ declared)) (congrArg UScalar.val aim)
      have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
      change fix.carried payload.val target.val = R.rest.records payload.val
      rw [mine, ← aimed]
      exact arrival'.trans theirs
    -- The run fixes the bit that the packet keeps until it completes.
    have bitS : ((hostStorage fix.sent).table shown payload.val).any Resident.marked =
        bits.contains payload.val := by
      rw [tables]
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
        owner.symm waitsHere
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
    have leaves : Leaves (k := mid.kind) image (portOf HPCC fix other) a seq0 p R.queue bits i v
        departure arrival nxt none :=
      { parent := rfl, hop := rfl, at' := atR
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, waitI, rfl, by
          change pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link _ = _
          exact (forwarded rfl rfl).trans (by rw [opened, ← onNet]; exact path)⟩
        marked := rfl, sent := ⟨_, _, _, .nil _ _, wireless ▸ sent⟩, routed := routed, handed := hands' }
    refine finish (seq := seq0) (rows := servicePair v departure arrival nxt)
      (r := (serveFrame image mid p
        (started p ((portOf HPCC fix other).start .host p.rest p.waiting i a) i seq0.val) R.queue bits i v
        departure arrival nxt).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_ marked' ?_ ?_
    · rw [show (portOf HPCC fix other).pick mid.kind p.rest a R.queue p.waiting = some i by
        change serves HPCC R.rest.net R.rest.state.pfc _ = some i
        rw [opened, ← onNet]; exact pick]
      exact ⟨v, departure, arrival, nxt, leaves,
        fun _ mem => (nomatch (show _ ∈ (none : Option Recorded) from mem)), rfl, rfl⟩
    · rw [grown, empty]; rfl
    · rw [tables, after]
      have old' : bits = R.queue.filter fun i => ((hostStorage fix.sent).table x i).any Resident.marked := by
        simp only [bits, decode, busyR, Option.toList_none, List.filter_nil, List.append_nil]
      have marksN : ((R.queue.eraseIdx i).filter
          fun i => ((hostStorage fix.sent).table x i).any Resident.marked) ++
            [payload.val].filter (fun _ => fix.sent .host n.state_slot.val payload.val) = remark bits payload.val := by
        rw [sentS, old', ← remarked atR unique, List.filter_append]
        congr 1
        rw [← old', ← bitS, tables]
        rfl
      have servingN : ([payload.val].map fun i => ((hostStorage fix.sent).table x i).map Resident.seen) =
          p.waiting[i]?.toList := by rw [waitI]; simp [entry]
      have waitingN : ((R.queue.eraseIdx i).map fun i => ((hostStorage fix.sent).table x i).map Resident.seen) =
          p.waiting.eraseIdx i := by rw [← List.eraseIdx_map]; rfl
      have restN : (portOf HPCC fix other).start .host p.rest p.waiting i a =
          spend HPCC R.rest (some (resident e).seen) := by
        change spend HPCC R.rest p.waiting[i]?.join = _
        rw [waitI, Option.join_some]
      simp only [decode, Option.toList_some, marksN, servingN, waitingN, count]
      have both : started p ((portOf HPCC fix other).start .host p.rest p.waiting i a) i seq0.val =
          started p (spend HPCC R.rest (some (resident e).seen)) i seq0.val := by rw [restN]
      exact congrArg (fun q => (⟨q, R.queue.eraseIdx i, [payload.val], remark bits payload.val⟩ :
        RoleState (family (Role Kept)) .host)) both.symm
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
      rw [eq, content_kept stored table]
      exact content_waits real (k := .host) (R := R) (List.mem_of_getElem? oldRow) (List.mem_of_getElem? atR) stored

end DispatchProof.HostArm
