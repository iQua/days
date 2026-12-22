import Proof.Dispatch.HostReady

/-! # The arm `host_tx_ready` at D1g's interface

`uncontrolled_ready` covers host ports without PFC or credit, in runs without
HPCC and per-packet spraying. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

/-! ## Facts of the run and of the image -/

/-- **What the run supplies.** `marks` and the image's packet table are fixed
    for the whole run, but a state alone does not determine the CE bit of an
    event that is still to come. `traced` holds of the states of one run, and
    each successful call stays in it. Every event key occurs once in a run, so
    these facts are consistent there. Over all states they would not be. -/
structure Traced {A Y : Type} {S : StateFamily} (d : Driver A Rust Y) (image : SimulationImage S)
    (marks : Mark) (arm : model.TransitionHandler) (body : Body S) (described : Rust → Prop)
    (traced : Rust → MachineState S → Prop) : Prop where
  next : ∀ {x y : Rust} {s : MachineState S} {n a old out seq rows req r}, traced x s →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending →
    d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    body arm (descriptor n) a (marks a) (s.localState (descriptor n)) seq rows req r →
    out.val = rows.map Recorded.event →
    traced y (materializeScalarResult image (descriptor n) (project marks a) r s)
  marked : ∀ {x y : Rust} {s : MachineState S} {n a old out seq rows req r}, traced x s →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending →
    d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    body arm (descriptor n) a (marks a) (s.localState (descriptor n)) seq rows req r →
    out.val = rows.map Recorded.event → ∀ row ∈ rows, marks row.event = row.marked
  stored : ∀ {x : Rust} {s : MachineState S}, traced x s → described x

variable {image : SimulationImage (family (Role Kept))}

/-- The image's packet table describes this packet. -/
structure Agrees (image : SimulationImage (family (Role Kept))) (d : RustTime.image.PacketDescriptor) :
    Prop where
  size : image.payloadBytes d.id.val = d.size_bytes.val
  flow : (image.packetIdentity d.id.val).flow = d.flow.val
  data : (image.packetIdentity d.id.val).kind = .data ↔ forward d.kind = true

/-- The stored packets and the packets that wait at hosts are the image's. -/
structure Described (image : SimulationImage (family (Role Kept))) (x : Rust) : Prop where
  agrees : ∀ p e, packets x p = some e → Agrees image e.descriptor
  lane : ∀ r ∈ hosts x, ∀ p ∈ r.queue,
    (image.packetIdentity p).kind.deliveryLane = some .service

/-- **What the validator checks of the routes.** A packet that leaves a node
    over a link of its route reaches the next LP of its course, and a declared
    channel covers its size. -/
structure Wired (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (course : Course) : Prop where
  link : ∀ id l, linkOf net id = some l → TimeProof.link l ∈ image.links
  onward : ∀ {d : RustTime.image.PacketDescriptor} {egress : event.LinkId} {l : RustTime.image.LinkDescriptor}
    {t : U64}, Agrees image d → pathOf net egress d = some (l, t) →
    (image.packetIdentity d.id.val).kind.deliveryLane = some .service →
    (∃ peer ∈ image.nodes, t.val = peer.id) ∧ Next course d.id.val l.source.val t.val ∧
      ∃ minimum channel,
        RustTime.image.RemoteChannel.for_packet_link_to l t minimum = ok (.Ok channel) ∧
        TimeProof.serviceChannel channel ∈ image.channels ∧ minimum.val ≤ d.size_bytes.val

/-- A host without PFC or credit, on the run's image. -/
def Open (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  kept.state.pfc = none ∧ kept.net = net

/-- A host port without control serves its head. `other` is the switch's part. -/
def uncontrolled (other : Port (Role Kept)) : Port (Role Kept) where
  pick k := match k with
    | .host => fun _ _ queue _ => if queue = [] then none else some 0
    | .switch => other.pick .switch
  path k := match k with
    | .host => fun kept packet => pathOf kept.net kept.state.egress_link packet
    | .switch => other.path .switch
  start k := match k with
    | .host => fun kept _ _ _ => kept
    | .switch => other.start .switch

/-! ## `Real` after the call -/

variable {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
  {before out : alloc.vec.Vec event.Event} {slot : Usize} {s s' : RustTime.image.HostState}

theorem Framed.rows (F : Framed x y slot s s') : hosts y = (hosts x).set slot.val
    (row (HostArm.indices x.hosts) x.tcp_sent_segments x.image slot.val s') :=
  hosts_set F.states F.indices F.segments F.net

theorem Framed.old (F : Framed x y slot s s') :
    (hosts x)[slot.val]? = some (row (HostArm.indices x.hosts) x.tcp_sent_segments x.image slot.val s) :=
  row_at F.read

theorem Framed.switchRows (F : Framed x y slot s s') :
    (storage hosts).rows y .switch = (storage hosts).rows x .switch := by
  change y.switch_states.val.mapIdx (SwitchArm.row y.switch_queue_bytes y.switch_pfc_orders y.image) = _
  rw [F.switches, F.bytes, F.orders, F.net]; rfl

/-- The part of the row that no field names does not change. -/
theorem erased_same {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {busy : Option event.PayloadId} {wake : Bool} {cursor : U64} :
    erase { s with queue := q, in_service := busy, tx_ready_pending := wake, next_origin_seq := cursor } =
      erase s := rfl

/-- The table that every LP decodes does not change. -/
theorem Took.table (T : Took x y node parent before out slot s s') (p : Nat) :
    (storage hosts).table y p = (storage hosts).table x p := by
  cases T with
  | idle _ _ _ _ _ same => change (packets y p).map _ = _; simp only [packets, same]; rfl
  | serve _ _ _ _ _ stored _ _ table => exact table_kept stored table p

theorem Took.frame (T : Took x y node parent before out slot s s') : Framed x y slot s s' := by
  cases T with
  | idle F => exact F
  | serve F => exact F

/-- The queue loses at most its head. -/
theorem Took.shorter (T : Took x y node parent before out slot s s') :
    ∀ p ∈ s'.queue.contents, p ∈ s.queue.contents := by
  cases T with
  | idle _ _ _ left => rw [left]; simp
  | serve _ _ head left => rw [left, head]; exact fun p mem => List.mem_cons_of_mem _ mem

/-- **`Real` survives the call.** -/
theorem Took.real (T : Took x y node parent before out slot s s') (real : Real (storage hosts) x) :
    Real (storage hosts) y := by
  have F := T.frame
  have rows : (storage hosts).rows y .host = ((storage hosts).rows x .host).set slot.val
      (row (indices x.hosts) x.tcp_sent_segments x.image slot.val s') := F.rows
  have old : ((storage hosts).rows x .host)[slot.val]? = some _ := F.old
  have entry : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧
      e'.resident.terminal = e.resident.terminal ∧
      e.resident.transmitters + (if s'.in_service.map (·.val) = some p then 1 else 0) ≤
        e'.resident.transmitters := by
    intro p e' stored'
    cases T with
    | idle _ _ _ _ after same =>
      refine ⟨e', by simpa only [packets, same] using stored', rfl, ?_⟩
      have : s'.in_service = none := by rw [after]
      simp [this]
    | @serve payload _ e _ _ _ _ _ _ _ _ after stored _ _ table =>
      have busy : s'.in_service = some payload := by rw [after]
      rw [table] at stored'
      by_cases h : p = payload.val
      · subst h
        simp only [if_true, Option.some.injEq] at stored'
        subst stored'
        exact ⟨e, stored, rfl, by simp [busy]⟩
      · simp only [h, if_false] at stored'
        exact ⟨e', stored', rfl, by simp [busy, Ne.symm h]⟩
  refine ⟨F.whole.trans real.whole, ?_, ?_, ?_, ?_⟩
  · rw [F.switches]; exact real.single
  · cases T with
    | idle _ _ _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ _ store => exact store
  · intro p e' stored'
    obtain ⟨e, stored, _, more⟩ := entry p e' stored'
    have counted := real.counted p e stored
    have free : s.in_service = none := by
      cases T with
      | idle _ free => exact free
      | serve _ free => exact free
    have count := countP_replaced (P := fun r : Row (Role Kept .host) => decide (r.busy = some p))
      (b := row (indices x.hosts) x.tcp_sent_segments x.image slot.val s') old
    have before' : decide ((row (indices x.hosts) x.tcp_sent_segments x.image slot.val s).busy =
        some p) = false := by simp [row, free]
    have after' : decide ((row (indices x.hosts) x.tcp_sent_segments x.image slot.val s').busy =
        some p) = decide (s'.in_service.map (·.val) = some p) := rfl
    simp only [before', after', Bool.false_eq_true, if_false, Nat.add_zero, decide_eq_true_eq] at count
    simp only [serving, F.switchRows, rows] at counted ⊢
    omega
  · intro p e' stored' gone k r mem
    obtain ⟨e, stored, same, _⟩ := entry p e' stored'
    rw [same] at gone
    cases k with
    | switch => exact real.idle p e stored gone .switch r (F.switchRows ▸ mem)
    | host =>
      rw [rows] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact real.idle p e stored gone .host r old'
      · intro waits
        refine real.idle p e stored gone .host _ (List.mem_of_getElem? old) ?_
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp waits
        exact List.mem_map.mpr ⟨q, T.shorter q inside, rfl⟩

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

/-- The invariant of a host arm: the shared one, the host configuration and
    the run. -/
def HostInv (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (good : SwitchArm.Kept → Prop) (course : Course)
    (traced : Rust → MachineState (family (Role Kept)) → Prop) (x : Rust)
    (s : MachineState (family (Role Kept))) : Prop :=
  Inv image hosts good course payloads x s ∧ (∀ r ∈ hosts x, Open net r.rest) ∧ traced x s

/-- **The arm `host_tx_ready`** at a host port without PFC or credit, in runs
    without HPCC and per-packet spraying. -/
theorem ready_handles {A Y : Type} {d : Driver A Rust Y} {other : Port (Role Kept)}
    {net : RustTime.image.SimulationImage} {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course}
    {traced : Rust → MachineState (family (Role Kept)) → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostTxReady (step false false))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (wired : Wired image net course)
    (facts : Traced d image marks .HostTxReady (Serves image (uncontrolled other)) (Described image)
      traced)
    (buf : TimerBuffer d (view (storage hosts) image (HostInv image net good course traced)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (HostInv image net good course traced)) :
    HandlesAt buf image (Serves image (uncontrolled other)) marks .HostTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  obtain ⟨_, range, ⟨real, fine, sound, on, ticking, issued, lining⟩, opens, trace⟩ := sync.valid
  have known : Described image x := facts.stored trace
  have free : ∀ s ∈ states x.hosts, s.pfc = none := by
    intro s inside
    obtain ⟨i, bound', rfl⟩ := List.mem_iff_getElem.mp inside
    have := opens _ (List.mem_iff_getElem.mpr ⟨i, by simpa [hosts] using bound', rfl⟩)
    simpa [Open, hosts, row, erase] using this.1
  obtain ⟨place, s, s', placed, T⟩ := took real.whole real.store free arm
  have F := T.frame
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
  have next := @facts.next x shown before n a old children
  have marked := @facts.marked x shown before n a old children
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let R : Row Kept := row (indices x.hosts) x.tcp_sent_segments x.image place.val s
  let N : Row Kept := row (indices x.hosts) x.tcp_sent_segments x.image place.val s'
  have oldRow : (hosts x)[n.state_slot.val]? = some R := placed ▸ F.old
  have input : before.localState mid =
      decode (R := Role Kept) (k := .host) ((storage hosts).table x) R := by
    have at3 : (((storage hosts).rows x .host).map
        (decode (R := Role Kept) (k := .host) ((storage hosts).table x)))[slot.val]? =
        some (before.localState mid) := read
    have here : ((storage hosts).rows x .host)[slot.val]? = some R := by rw [slotted]; exact oldRow
    rw [List.getElem?_map, here] at at3
    exact (Option.some.inj at3).symm
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : marks a = false := quiet a kindA
  have idle : s.in_service = none := by
    cases T with
    | idle _ free => exact free
    | serve _ free => exact free
  have busyR : R.busy = none := by simp [R, row, idle]
  let p := (decode (R := Role Kept) (k := .host) ((storage hosts).table x) R).privateState
  let bits := (decode (R := Role Kept) (k := .host) ((storage hosts).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    rw [input]; simp only [decode, busyR, p, bits, Option.toList_none]
  have unique : R.queue.Nodup := by
    have := sound.copies _ mem
    rw [inputEq] at this
    simpa [RoleState.wireCopies] using this
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := storage hosts) ids range mem
  have opened : Open net R.rest := opens _ (List.mem_of_getElem? oldRow)
  have start : s.next_origin_seq.val = cursorAt (storage hosts) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 : ((storage hosts).rows x .host)[n.state_slot.val]? = some R := oldRow
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]; rfl
  have rows' : (storage hosts).rows shown .host =
      ((storage hosts).rows x .host).set n.state_slot.val N := placed ▸ F.rows
  have stateN : Wrote (storage hosts) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact F.switchRows
      others := fun k i r at' other i' mem => T.table i' }
  have tables : (storage hosts).table shown = (storage hosts).table x := funext T.table
  have real' := T.real real
  have restN : N.rest = R.rest := by
    cases T with
    | idle _ _ _ _ after => simp only [N, R, row]; rw [after]; rfl
    | serve _ _ _ _ after => simp only [N, R, row]; rw [after]; rfl
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role Kept)) mid.kind},
      Serves image (uncontrolled other) .HostTxReady mid a (marks a) (before.localState mid) seq rows
        none r → seq.val = cursorAt (storage hosts) image x id →
      children.val = rows.map Recorded.event →
      decode (R := Role Kept) (k := .host) ((storage hosts).table shown) N = r.nextState →
      N.cursor = seq.val + rows.length →
      (∀ {i : Nat} {v : Service} {d' arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        r.children = (servicePair v d' arr nxt).map Recorded.wire →
        Next course v.payload.val mid.id v.target.val) →
      ∃ seq rows req r, Shown buf image (Serves image (uncontrolled other)) marks before x shown mid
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
      refine ⟨stateN.range range, ⟨real', ?_, ?_, ?_, ?_, ?_, lining.step trivial⟩, ?_, next trace live ran body batch⟩
      · intro r inside; exact fine r (F.switchRows ▸ inside)
      · exact sound.step wf.1 ids mem live.1 owner wire.wire
          (body.keeps on distinct mem owner travels)
      · exact on.step distinct wf.1 ids mem live.1 owner travels
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
      · refine issued.step wf.1 ids mem (body.issues issued mem ?_)
        change payloads (before.localState mid) ≤ payloads r.nextState
        rw [← written, input]
        exact Nat.le_of_eq (congrArg Kept.payloads restN.symm)
      · intro r inside
        have inside : r ∈ ((storage hosts).rows x .host).set n.state_slot.val N := rows' ▸ inside
        rcases List.mem_or_eq_of_mem_set inside with old' | rfl
        · exact opens r old'
        · rw [restN]; exact opened
  cases T with
  | idle _ _ nothing left after same none' =>
    have queueR : R.queue = [] := by simp [R, row, nothing]
    refine finish (seq := s.next_origin_seq) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_
    · rw [show (uncontrolled other).pick mid.kind p.rest a R.queue p.waiting = none by
        simp [uncontrolled, mid, queueR]]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · rw [tables]
      have queueN : N.queue = R.queue := by simp [N, R, row, left, nothing]
      have busyN : N.busy = R.busy := by rw [busyR]; simp only [N, row]; rw [after]; rfl
      have wakeN : N.wake = false := by simp only [N, row]; rw [after]
      have departedN : N.departed = R.departed := by simp only [N, R, row]; rw [after]
      have cursorN : N.cursor = R.cursor := by simp only [N, R, row]; rw [after]
      simp only [decode, Row.wire, queueN, busyN, wakeN, departedN, cursorN, restN, idleFrame, spent, p,
        bits, busyR, Option.toList_none]
    · simp only [N, row, List.length_nil, Nat.add_zero]; rw [after]
    · intro i v _ _ _ _ found
      rw [inputEq] at found; simp [queueR] at found
  | @serve payload rest e link target arrival departure _ _ head left after stored named store table
      source path arrives departs send =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, s.next_origin_seq, 0,
      bits.contains payload.val⟩
    have queueR : R.queue = payload.val :: rest.map (·.val) := by simp [R, row, head]
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    obtain ⟨_, _, _, count, grown⟩ := sent_result sent
    have entry : (storage hosts).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    have agrees := known.agrees _ e stored
    have wireless : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
    have forwarded : ∀ {d : RustTime.image.PacketDescriptor}, d.flow = e.descriptor.flow →
        d.kind = e.descriptor.kind → pathOf x.image s.egress_link d =
          pathOf x.image s.egress_link e.descriptor := by
      intro d flow kind'; simp only [pathOf, onward, flow, kind']
    have onNet : x.image = net := opened.2
    have lane := known.lane R (List.mem_of_getElem? oldRow) payload.val (by simp [queueR])
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain ⟨peer, forwards, channel⟩ :=
      wired.onward agrees (onNet ▸ path) (by rw [here]; exact lane)
    have ours : link.source = a.target := by rw [source]; exact UScalar.eq_of_val_eq owner'
    have linked : linkOf net s.egress_link = some link := by
      rw [← onNet]
      simp only [pathOf] at path
      split at path
      · cases path
      · rename_i l found
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp path
        rw [found, (Prod.mk.inj eq).1]
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := by have := agrees.size; rw [here] at this; exact this
        lane := lane, path := channel }
    have leaves : Leaves (k := mid.kind) image (uncontrolled other) a s.next_origin_seq p R.queue bits 0 v
        departure arrival nxt :=
      { parent := rfl, first := rfl, hop := rfl, at' := by simp [queueR, v]
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, by
          change (R.queue.map fun i => ((storage hosts).table x i).map Resident.seen)[0]? = _
          rw [queueR]; simp [entry, resident, Resident.seen], rfl, by
          change pathOf x.image s.egress_link _ = _
          exact (forwarded rfl rfl).trans path⟩
        marked := rfl, sent := ⟨_, _, wireless ▸ sent⟩, routed := routed }
    refine finish (seq := s.next_origin_seq) (rows := servicePair v departure arrival nxt)
      (r := (serveFrame image mid p (started p p.rest 0 s.next_origin_seq.val) R.queue bits 0 v
        departure arrival nxt).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      start ?_ ?_ ?_ ?_
    · rw [show (uncontrolled other).pick mid.kind p.rest a R.queue p.waiting = some 0 by
        simp [uncontrolled, mid, queueR]]
      exact ⟨v, departure, arrival, nxt, leaves, rfl, rfl⟩
    · rw [grown, empty]; rfl
    · rw [tables]
      have queueN : N.queue = rest.map (·.val) := by simp [N, row, left]
      have busyN : N.busy = some payload.val := by simp only [N, row]; rw [after]; rfl
      have wakeN : N.wake = false := by simp only [N, row]; rw [after]
      have departedN : N.departed = R.departed := by simp only [N, R, row]; rw [after]
      have cursorN : N.cursor = s.next_origin_seq.val + 2 := count
      have absent : payload.val ∉ rest.map (·.val) := by
        rw [queueR] at unique; exact (List.nodup_cons.mp unique).1
      have marksN : (N.wire.filter fun i => ((storage hosts).table x i).any Resident.marked) =
          remark bits payload.val := by
        have old' : bits = (payload.val :: rest.map (·.val)).filter
            fun i => ((storage hosts).table x i).any Resident.marked := by
          simp only [bits, decode, Row.wire, busyR, queueR, Option.toList_none, List.append_nil]
        have others : (rest.map (·.val)).filter (fun i => i != payload.val &&
            ((storage hosts).table x i).any Resident.marked) =
            (rest.map (·.val)).filter fun i => ((storage hosts).table x i).any Resident.marked :=
          List.filter_congr fun i inside => by
            have : (i != payload.val) = true := bne_iff_ne.mpr fun eq => absent (eq ▸ inside)
            rw [this, Bool.true_and]
        have gone : payload.val ∉ (rest.map (·.val)).filter
            fun i => ((storage hosts).table x i).any Resident.marked :=
          fun inside => absent (List.mem_filter.mp inside).1
        rw [old', remark]
        simp only [Row.wire, queueN, busyN, Option.toList_some, List.filter_append]
        cases bit : ((storage hosts).table x payload.val).any Resident.marked <;>
          simp [List.filter_cons, bit, List.filter_filter, others, gone]
      have privateN : (decode (R := Role Kept) (k := .host) ((storage hosts).table x) N).privateState =
          started p p.rest 0 s.next_origin_seq.val := by
        simp only [decode, queueN, busyN, wakeN, departedN, cursorN, restN, started, p, queueR,
          List.map_cons, List.eraseIdx_zero, List.tail_cons, Option.toList_some, List.map_nil,
          List.getElem?_cons_zero]
      refine RoleState.mk.injEq .. |>.mpr ⟨privateN, ?_, ?_, marksN⟩
      · change N.queue = R.queue.eraseIdx 0
        rw [queueN, queueR]; rfl
      · change N.busy.toList = _
        rw [busyN]; rfl
    · exact count
    · intro i v' _ _ _ _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        have := congrArg (fun l => (l[1]?).map fun c => (c.payload, c.target)) same'
        simp only [serveFrame, servicePair, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at this
        obtain ⟨one, two⟩ := Prod.mk.inj this
        exact ⟨(UScalar.eq_of_val_eq one).symm, (UScalar.eq_of_val_eq two).symm⟩
      rw [eq.1, eq.2]
      rw [here, ours] at forwards
      exact (show mid.id = a.target.val from owner) ▸ forwards

end DispatchProof.HostArm
