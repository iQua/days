import Proof.Dispatch.HostReady
import Proof.Dispatch.Telemetry

/-! # The arm `host_tx_ready` at D1g's interface

`ready_handles` covers every host port: with and without PFC, credits and
HPCC. Per-packet spraying may be on or off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

/-! ## Facts of the run and of the image -/

/-- **The marks of the events that a call sends are the run's.** A state alone
    does not determine the CE bit of an event that is still to come, so `marks`
    is fixed for the whole run. Every event key occurs once in a run. -/
def Marked {A Y : Type} (d : Driver A Rust Y) (image : SimulationImage (family (Role Kept)))
    (marks : Mark) (arm : model.TransitionHandler) (body : Body (family (Role Kept)))
    (reached : Reached Kept) : Prop :=
  ∀ {x y : Rust} {s : MachineState (family (Role Kept))} {n a old out seq rows req r}, reached x s →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending →
    d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    body arm (descriptor n) a (marks a) (s.localState (descriptor n)) seq rows req r →
    out.val = rows.map Recorded.event → ∀ row ∈ rows, marks row.event = row.marked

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

/-- **What `reached` says about a Rust state**: the run keeps its image, and the
    stored packets and the packets that wait at hosts are the image's. -/
structure Described (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (SPRAY : Bool) (via : Paths) (x : Rust) : Prop where
  net : x.image = net
  agrees : ∀ p e, packets x p = some e → Agrees image e.descriptor
  lane : ∀ r ∈ hosts x, ∀ p ∈ r.queue,
    (image.packetIdentity p).kind.deliveryLane = some .service
  sprayed : ∀ r ∈ hosts x, ∀ p ∈ r.queue, ∀ e, packets x p = some e →
    decodes SPRAY x e.descriptor = ok (via e.descriptor.id)

/-- **What the validator checks of the routes.** A packet that leaves a node
    over a link of its route, or of the path `via` that it was sprayed on, reaches
    the next LP of its course, and a declared channel covers its size. -/
structure Wired (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (via : Paths) (course : Course) : Prop where
  nodes : ∀ n ∈ net.nodes.val, descriptor n ∈ image.nodes
  link : ∀ id l, linkOf net id = some l → TimeProof.link l ∈ image.links
  onward : ∀ {d : RustTime.image.PacketDescriptor} {egress : event.LinkId} {l : RustTime.image.LinkDescriptor}
    {t : U64}, Agrees image d → pathVia net (via d.id) egress d = some (l, t) →
    (image.packetIdentity d.id.val).kind.deliveryLane = some .service →
    (∃ peer ∈ image.nodes, t.val = peer.id) ∧ Next course d.id.val l.source.val t.val ∧
      ∃ minimum channel,
        RustTime.image.RemoteChannel.for_packet_link_to l t minimum = ok (.Ok channel) ∧
        TimeProof.serviceChannel channel ∈ image.channels ∧ minimum.val ≤ d.size_bytes.val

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

/-! ## `Real` after the call -/

variable {HPCC SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
  {before out : alloc.vec.Vec event.Event} {seq : U64} {R N : Row Kept}

/-- The table that every LP decodes does not change. -/
theorem Took.table (T : Took HPCC SPRAY x y node parent before out seq R N) (p : Nat) :
    (storage hosts).table y p = (storage hosts).table x p := by
  cases T with
  | idle _ _ _ same => change (packets y p).map _ = _; simp only [packets, same]; rfl
  | serve _ _ _ _ stored _ _ table => exact table_kept stored table p

theorem Took.free (T : Took HPCC SPRAY x y node parent before out seq R N) : R.busy = none := by
  cases T with
  | idle free => exact free
  | serve free => exact free

/-- **`Real` survives the call.** -/
theorem Took.real (T : Took HPCC SPRAY x y node parent before out seq R N)
    (F : Shifted x y node.state_slot.val N) (old : (hosts x)[node.state_slot.val]? = some R)
    (real : Real (storage hosts) x) : Real (storage hosts) y := by
  have rows : (storage hosts).rows y .host = ((storage hosts).rows x .host).set node.state_slot.val N := F.own
  have old : ((storage hosts).rows x .host)[node.state_slot.val]? = some R := old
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
private theorem emitted_one {parent : event.Event} {op : scalar.ChildEmission} {node : event.NodeId}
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

/-- **The arm `host_tx_ready`** at every host port, with and without PFC,
    credits and HPCC. Per-packet spraying may be on or off. -/
theorem ready_handles {HPCC SPRAY : Bool} {carried : Carried} {via : Paths} {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course}
    {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostTxReady (step HPCC SPRAY))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (wired : Wired image net via course)
    (continues : Continues d image marks .HostTxReady (Serves image (hostPort HPCC carried via other)) reached)
    (honest : Marked d image marks .HostTxReady (Serves image (hostPort HPCC carried via other)) reached)
    (hands : Hands d image marks .HostTxReady carried reached)
    (described : ∀ {x s}, reached x s → Described image net SPRAY via x)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts good course payloads reached)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts good course payloads reached)) :
    HandlesAt buf image (Serves image (hostPort HPCC carried via other)) marks .HostTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, trace⟩ := sync.valid
  have known := described trace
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
  have next := @continues x shown before n a old children
  have marked := @honest x shown before n a old children
  have given := @hands x shown before n a old children trace live ran
  have rowAt : ∀ m ∈ image.nodes, ∀ r, ((storage hosts).rows x m.kind)[m.stateSlot]? = some r →
      before.localState m = decode (R := Role Kept) ((storage hosts).table x) r :=
    fun m mem r at3 => SwitchArm.input (sync.arena m mem) at3
  have onNet : x.image = net := known.net
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  have single : ∀ R, (hosts x)[n.state_slot.val]? = some R → R.queue.Nodup := by
    intro R at3
    have := sound.copies _ mem
    rw [rowAt mid mem R at3] at this
    exact (List.nodup_append.mp this).1
  -- The packet that leaves reaches the next LP of its course.
  have ahead : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e link via'} {t : U64},
      (hosts x)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok via' →
      pathVia x.image via' R.rest.state.egress_link e.descriptor = some (link, t) → link.source = n.id →
      via' = via e.descriptor.id ∧ Next course payload.val id t.val := by
    intro R i payload e link via' t at3 waits stored named decoded path source
    have inside := List.mem_of_getElem? at3
    have queued := List.mem_of_getElem? waits
    obtain rfl := same (decoded.symm.trans (known.sprayed R inside _ queued e stored))
    have onward := wired.onward (known.agrees _ e stored) (onNet ▸ path)
      (by rw [named]; exact known.lane R inside _ queued)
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
  have input : before.localState mid = decode (R := Role Kept) (k := .host) ((storage hosts).table x) R :=
    rowAt mid mem R oldRow
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : marks a = false := quiet a kindA
  have busyR : R.busy = none := T.free
  let p := (decode (R := Role Kept) (k := .host) ((storage hosts).table x) R).privateState
  let bits := (decode (R := Role Kept) (k := .host) ((storage hosts).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    rw [input]; simp only [decode, busyR, p, bits, Option.toList_none]
  have unique : R.queue.Nodup := single R oldRow
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := storage hosts) ids range mem
  have opened : R.rest.net = net := by
    have := List.mem_of_getElem? oldRow
    obtain ⟨i, inside, eq⟩ := List.getElem_of_mem this
    simp only [hosts, List.getElem_mapIdx] at eq
    rw [← eq]; exact known.net
  have start : seq0.val = cursorAt (storage hosts) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 : ((storage hosts).rows x .host)[n.state_slot.val]? = some R := oldRow
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]; exact first
  have rows' : (storage hosts).rows shown .host =
      ((storage hosts).rows x .host).set n.state_slot.val N := F.own
  have stateN : Wrote (storage hosts) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact F.switches
      others := fun k i r at' other i' mem => T.table i' }
  have tables : (storage hosts).table shown = (storage hosts).table x := funext T.table
  have real' := T.real F oldRow real
  have issuedN : N.rest.payloads = R.rest.payloads := by
    cases T with
    | idle _ _ after => rw [after]
    | serve _ _ _ after => rw [after]; rfl
  have waits : p.waiting = Row.seen x R := rfl
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role Kept)) mid.kind},
      Serves image (hostPort HPCC carried via other) .HostTxReady mid a (marks a) (before.localState mid) seq rows
        none r → seq.val = cursorAt (storage hosts) image x id →
      children.val = rows.map Recorded.event →
      decode (R := Role Kept) (k := .host) ((storage hosts).table shown) N = r.nextState →
      N.cursor = seq.val + rows.length →
      (∀ {i : Nat} {v : Service} {d' arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        r.children = (servicePair v d' arr nxt).map Recorded.wire →
        Next course v.payload.val mid.id v.target.val) →
      ∃ seq rows req r, Shown buf image (Serves image (hostPort HPCC carried via other)) marks before x shown mid
        .HostTxReady a children seq rows req r := by
    intro seq rows r body started batch written advanced forwards
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked trace live ran body batch, ?_, ?_, ?_, ?_⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [F.timers, List.append_nil]
    · change Model.arena (storage hosts) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem advanced
    · have travels := body.travels course forwards
      have wire := body.effects before
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, ?_, ?_, ?_, lining.step trivial, next trace live ran body batch⟩
      · intro r inside; exact fine r (F.switches ▸ inside)
      · exact sound.step wf.1 ids mem live.1 owner wire.wire
          (body.keeps on distinct mem owner travels)
      · exact on.step distinct wf.1 ids mem live.1 owner travels
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
      · refine issued.step wf.1 ids mem (body.issues issued mem ?_)
        change payloads (before.localState mid) ≤ payloads r.nextState
        rw [← written, input]
        exact Nat.le_of_eq issuedN.symm
  cases T with
  | idle _ pick after same none' =>
    refine finish (seq := seq0) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_
    · rw [show (hostPort HPCC carried via other).pick mid.kind p.rest a R.queue p.waiting = none by
        change serves HPCC R.rest.net R.rest.state.pfc _ = none
        rw [opened, ← onNet]; exact pick]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · rw [tables, after]
      simp only [decode, Row.wire, idleFrame, spent, p, bits, busyR, Option.toList_none]
    · rw [after, first]; rfl
    · intro i v _ _ _ _ _ none''
      simp [idleFrame, servicePair] at none''
  | @serve i payload e link target arrival departure last via' _ pick at'' after stored named store table
      source choice path arrives departs send handed =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, seq0, 0, bits.contains payload.val⟩
    have atR : R.queue[i]? = some payload.val := at''
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    obtain ⟨_, _, _, count, grown⟩ := sent_result sent
    have entry : (storage hosts).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    have agrees := known.agrees _ e stored
    have wireless : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
    obtain ⟨rfl, forwards⟩ := ahead oldRow atR stored named choice path source
    have forwarded : ∀ {d : RustTime.image.PacketDescriptor}, d.flow = e.descriptor.flow →
        d.kind = e.descriptor.kind → pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link d =
          pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link e.descriptor := by
      intro d flow kind'; simp only [pathVia, pathOf, onward, flow, kind']
    have lane := known.lane R (List.mem_of_getElem? oldRow) payload.val (List.mem_of_getElem? atR)
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain ⟨peer, _, channel⟩ := wired.onward agrees (onNet ▸ path) (by rw [here]; exact lane)
    have ours : link.source = a.target := by rw [source]; exact UScalar.eq_of_val_eq owner'
    have linked : linkOf net R.rest.state.egress_link = some link := by
      rw [← onNet]; exact via_link path
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := by have := agrees.size; rw [here] at this; exact this
        lane := lane, path := channel }
    have waitI : p.waiting[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((storage hosts).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, atR]; simp [entry]
    -- The record that feedback hands to the next LP is the run's.
    have hands' : (hostPort HPCC carried via other).hands .host p.rest p.waiting i v := by
      intro on q is feedback
      rw [waitI, Option.join_some] at is
      obtain rfl := Option.some.inj is
      obtain ⟨n', declared, aim, hops, mine, theirs⟩ := handed on feedback
      have arrival' := given (v.arrival arrival nxt).event (by rw [grown]; simp [servicePair])
        (.inl rfl) _ (wired.nodes n' (onNet ▸ declared)) (congrArg UScalar.val aim)
      have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
      change carried payload.val target.val = R.rest.records payload.val
      rw [mine, ← aimed]
      exact arrival'.symm.trans theirs
    have leaves : Leaves (k := mid.kind) image (hostPort HPCC carried via other) a seq0 p R.queue bits i v
        departure arrival nxt :=
      { parent := rfl, first := rfl, hop := rfl, at' := atR
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, waitI, rfl, by
          change pathVia R.rest.net (via e.descriptor.id) R.rest.state.egress_link _ = _
          exact (forwarded rfl rfl).trans (by rw [opened, ← onNet]; exact path)⟩
        marked := rfl, sent := ⟨_, _, wireless ▸ sent⟩, routed := routed, handed := hands' }
    refine finish (seq := seq0) (rows := servicePair v departure arrival nxt)
      (r := (serveFrame image mid p (started p ((hostPort HPCC carried via other).start .host p.rest p.waiting i a) i
        seq0.val) R.queue bits i v
        departure arrival nxt).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_
    · rw [show (hostPort HPCC carried via other).pick mid.kind p.rest a R.queue p.waiting = some i by
        change serves HPCC R.rest.net R.rest.state.pfc _ = some i
        rw [opened, ← onNet]; exact pick]
      exact ⟨v, departure, arrival, nxt, leaves, rfl, rfl⟩
    · rw [grown, empty]; rfl
    · rw [tables, after]
      have old' : bits = R.queue.filter fun i => ((storage hosts).table x i).any Resident.marked := by
        simp only [bits, decode, Row.wire, busyR, Option.toList_none, List.append_nil]
      have marksN : ((R.queue.eraseIdx i ++ [payload.val]).filter
          fun i => ((storage hosts).table x i).any Resident.marked) = remark bits payload.val := by
        rw [old']; exact remarked atR unique _
      have servingN : ([payload.val].map fun i => ((storage hosts).table x i).map Resident.seen) =
          p.waiting[i]?.toList := by rw [waitI]; simp [entry]
      have waitingN : ((R.queue.eraseIdx i).map fun i => ((storage hosts).table x i).map Resident.seen) =
          p.waiting.eraseIdx i := by rw [← List.eraseIdx_map]; rfl
      have restN : (hostPort HPCC carried via other).start .host p.rest p.waiting i a =
          spend HPCC R.rest (some (resident e).seen) := by
        change spend HPCC R.rest p.waiting[i]?.join = _
        rw [waitI, Option.join_some]
      simp only [decode, Row.wire, Option.toList_some, marksN, servingN, waitingN, count]
      have both : started p ((hostPort HPCC carried via other).start .host p.rest p.waiting i a) i seq0.val =
          started p (spend HPCC R.rest (some (resident e).seen)) i seq0.val := by rw [restN]
      exact congrArg (fun q => (⟨q, R.queue.eraseIdx i, [payload.val], remark bits payload.val⟩ :
        RoleState (family (Role Kept)) .host)) both.symm
    · rw [after]; exact count
    · intro _ v' _ _ _ _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        have := congrArg (fun l => (l[1]?).map fun c => (c.payload, c.target)) same'
        simp only [serveFrame, servicePair, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at this
        obtain ⟨one, two⟩ := Prod.mk.inj this
        exact ⟨(UScalar.eq_of_val_eq one).symm, (UScalar.eq_of_val_eq two).symm⟩
      rw [eq.1, eq.2]
      exact forwards

end DispatchProof.HostArm
