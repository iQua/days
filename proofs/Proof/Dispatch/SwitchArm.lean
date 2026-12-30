import Proof.Dispatch.CompletionArm
import Proof.Dispatch.CreditChoice

/-! # The arm `switch_tx_complete` at D1g's interface -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}

/-- What the queue rows owe this arm, on the LPs that satisfy `good`: the
    port's control names its token, and the discipline's step is `finish`. -/
structure Supplied (sentBits : SentBits) (hosts : Rust → List (Row H)) (disc : Discipline (Role H))
    (good : Kept → Prop) : Prop where
  chooses : ∀ {x : Rust} {node} {parent : event.Event} {c s q},
    Answer x node q c → s.queues.val = [q] → c.queue_slot.val = 0 →
    StoreProof.StoreInv StoreProof.payloadOf x.packets →
    let r := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image c.state_slot.val s
    let seen := seenOf x (waitingPackets q)
    good r.rest → seen.map (fun x => x.map fun y => y.2.id.val) = r.queue.map some →
    Lines r.rest r.cursor seen → c.next.map (·.val) = disc.token .switch r.rest parent r.queue seen ∧
      ∀ token, c.next = some token → token.val ∈ r.queue
  advances : ∀ {q q' : image.SwitchQueueState} {e : StoreSpec.Entry image.PacketDescriptor}
    {parent : event.Event} {rate : U64} {node : event.NodeId} {kept : Kept},
    kept.queues = [erase q] → good kept → node = parent.target →
    (∀ wfq, q.scheduler = .WeightedFairQueue wfq → rate = rateOf kept.net q.egress_link) →
    Advanced q e.descriptor parent.key.time_ns rate node q' →
    { kept with queues := [erase q'] } =
      disc.finish .switch kept [some (resident e).seen] parent
  remains : ∀ {kept : Kept} {seen : List Seen} {parent : event.Event},
    good kept → good (disc.finish .switch kept seen parent)
  lines : ∀ {kept : Kept} {cursor : Nat} {later : U64} {ids : List Nat} {payload : Nat}
    {waiting : List Seen} {last : Seen} {parent : event.Event}, Lines kept cursor waiting →
    cursor ≤ later.val → Clock kept (ids ++ [payload]) (waiting ++ [last]) → payload ∉ ids →
    (∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) →
    Lines (disc.finish .switch kept [last] parent) later.val waiting
  ticks : ∀ {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen} {last : Seen}
    {parent : event.Event}, Clock kept (ids ++ [payload]) (waiting ++ [last]) → payload ∉ ids →
    (∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) →
    Clock (disc.finish .switch kept [last] parent) ids waiting ∧
      ∀ wfq, wfqOf (disc.finish .switch kept [last] parent) = some wfq →
        wfq.last_updated_ns.val ≤ parent.key.time_ns.val

variable {image : SimulationImage (family (Role H))}

theorem handles {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    {disc : Discipline (Role H)} {good : Kept → Prop}
    {course : Course} {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      x.image = y.image → hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (_packet : ∀ {p t}, fix.identity p = some t → image.packetIdentity p = ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxComplete (Completes image disc) reached)
    (supplied : Supplied sentBits hosts disc good)
    (buf : TimerBuffer d (view (storage sentBits hosts) image (Inv sentBits image hosts good course payloads reached)))
    (held : buf.held = (storage sentBits hosts).timers)
    (rest' : buf.rest = Rest (storage sentBits hosts) image (Inv sentBits image hosts good course payloads reached)) :
    HandlesAt buf image (Completes image disc) fix.marks .SwitchTxComplete := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (storage sentBits hosts).timers x shown before n .SwitchTxComplete a old
      children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have cut := run.cuts here call'
  have told := run.marked here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, ⟨lining, _⟩, _⟩ := sync.valid
  obtain ⟨c, x', decide, ⟨choices, rfl⟩, s, s', q, q', e, E⟩ := effect (hosts := hosts) real ran
  have shape : handler .SwitchTxComplete = (.switch, .txComplete) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxComplete := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  generalize descriptor n = m at *
  obtain ⟨id, k, place⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  obtain ⟨at'', s0, q0, sHere, qHere, rated, answer⟩ :=
    decided (x := { x with packets := shown.packets, spray := choices }) real.whole decide
  obtain rfl : s = s0 := Option.some.inj (E.read.symm.trans sHere)
  obtain ⟨slot0, rfl⟩ : c.queue_slot.val = 0 ∧ q = q0 := by
    rw [E.lone] at qHere; cases h : c.queue_slot.val <;> simp [h] at qHere; exact ⟨rfl, qHere⟩
  replace E : Effect x shown n a blank children n.state_slot.val s s' q q' c.next e c.rate_bps :=
    at'' ▸ E
  have suits : good (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s).rest :=
    fine _ (List.mem_of_getElem? (E.old (hosts := hosts)))
  let R : Row Kept := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s
  let N : Row Kept := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s'
  let p := (decode (R := Role H) (k := .switch) ((storage sentBits hosts).table x) R).privateState
  rw [slotted] at read
  have input : before.localState ⟨id, .switch, n.state_slot.val⟩ =
      decode (R := Role H) (k := .switch) ((storage sentBits hosts).table x) R := input read (E.old (hosts := hosts))
  obtain ⟨room, advanced, sent⟩ := emitted E.send
  have stored : R.wake = q'.tx_ready_pending := by
    rw [(advanced_keeps E.step).2.1]; simp [R, row, E.lone]
  have wakes : (if q'.tx_ready_pending then none else c.next).isSome = reserved R c.next := by
    simp only [reserved, stored]; cases q'.tx_ready_pending <;> simp
  have clock : Clock p.rest (R.queue ++ R.busy.toList) (p.waiting ++ p.serving) := by
    have := ticking.clocks _ mem
    rwa [input] at this
  have lined : Lines p.rest R.cursor p.waiting := by
    have := lining _ mem
    rwa [input] at this
  have absent : a.payload.val ∉ R.queue := by
    have apart := sound.copies _ mem
    rw [input] at apart
    exact fun waits => List.disjoint_of_nodup_append apart waits (by simp [decode, R, E.busy'])
  have tableAt : ∀ i ∈ R.queue, (storage sentBits hosts).table shown i = (storage sentBits hosts).table x i := by
    intro i mem
    change (packets shown i).map resident = (packets x i).map resident
    rw [E.table]; simp [show i ≠ a.payload.val from fun eq => absent (eq ▸ mem)]
  have same' : (R.queue.map fun i => ((storage sentBits hosts).table shown i).map Resident.seen) = p.waiting :=
    List.map_congr_left fun i mem => by rw [tableAt i mem]
  have seen : seenOf { x with packets := shown.packets, spray := choices } (waitingPackets q) =
      p.waiting := by
    have queueR : R.queue = (waitingPackets q).map (·.val) := by simp [R, row, E.lone]
    rw [← same', queueR, List.map_map]; rfl
  have names : p.waiting.map (fun x => x.map fun y => y.2.id.val) = R.queue.map some := by
    have both := clock.named
    rw [List.map_append, List.map_append] at both
    exact (List.append_inj both (by simp [p, decode])).1
  have chosen := supplied.chooses (x := { x with packets := shown.packets, spray := choices })
    (s := s) (parent := a) answer E.lone slot0 E.store
  simp only [at'', seen] at chosen
  obtain ⟨chosen, queued⟩ := chosen suits names lined
  have home : n.id = a.target := UScalar.eq_of_val_eq owner'
  have sending : p.serving = [some (active x a.payload.val e)] := by
    change R.busy.toList.map (fun i => (packets x i).map (active x i)) = _
    rw [E.busy']; simp [E.stored]
  have restN : N.rest = disc.finish .switch R.rest [some (active x a.payload.val e)] a := by
    have queues : R.rest.queues = [erase q] := by simp [R, row, E.lone]
    obtain ⟨queue, _, _, control⟩ := advanced_keeps E.step
    have records : N.rest.records = R.rest.records ∧ N.rest.options = R.rest.options := by
      simp only [N, R, row, E.queues, E.lone, List.head?_cons, Option.map_some, Option.bind_some,
        freed, waitingPackets, queue, control, and_self]
    refine Eq.trans (b := { N.rest with records := R.rest.records, options := R.rest.options })
      (by rw [← records.1, ← records.2]) ?_
    refine Eq.trans ?_ (supplied.advances (e := { e with descriptor := transmitted x a.payload.val e.descriptor })
      queues suits home rated E.step)
    simp only [N, R, row, E.physical, E.arrived, E.dropped, E.queues, List.map_cons, List.map_nil]
    rfl
  have after : N.cursor = s.next_origin_seq.val + if reserved R c.next then 1 else 0 := by
    change s'.next_origin_seq.val = _
    rw [advanced, wakes]
  have rows' := E.rows (sentBits := sentBits) (hosts := hosts)
  have freeN : (decode (R := Role H) (k := .switch) ((storage sentBits hosts).table shown) N).wireCopies =
      R.queue ++ [] := by simp only [RoleState.wireCopies, decode, N, E.queue, E.free]; rfl
  have privateN : (decode (R := Role H) (k := .switch) ((storage sentBits hosts).table shown) N).privateState.waiting =
      p.waiting := by
    refine Eq.trans ?_ same'
    simp only [decode, N, E.queue]; rfl
  have servingN : (decode (R := Role H) (k := .switch) ((storage sentBits hosts).table shown) N).privateState.serving =
      [] := by simp only [decode, N, E.free]; rfl
  have control := advanced_control E.step
  have released : Released (k := .switch) (storage sentBits hosts) x shown n.state_slot.val a R N c.next e
      s.next_origin_seq
      children :=
    { old := E.old, own := rows', busy := E.busy', free := E.free, queue := E.queue
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ E.hosts E.segments E.net
        | switch => exact absurd rfl ne
      wake := by rw [stored]; simp [N, row, E.queues, freed]
      departed := E.departed, before := rfl, after := after
      room := fun on => room (wakes.trans on)
      sent := by
        rw [sent, empty, wakes]
        simp only [List.nil_append, reserved, stored]
        cases q'.tx_ready_pending <;> cases c.next <;> simp
      raw := E.raw, stored := E.stored, table := E.table, store := E.store, whole := E.whole, net := E.net
      quiet := .of_hosts E.hosts (by
        rw [HostArm.wires, E.states]
        refine HostArm.set_view E.read _ ?_
        rw [E.queues, E.lone]
        simp only [HostArm.wiresOf, List.map_cons, List.map_nil]
        rw [show tuningOf (freed q' c.next) = tuningOf q from (show tuningOf (freed q' c.next) = tuningOf q' from rfl).trans (advanced_tuning E.step)]
        simp only [freed, advanced_link E.step, (advanced_keeps E.step).2.2.2]) ⟨E.flag, E.segments, congrArg _ E.hosts⟩
      paths := E.paths
      records := funext fun m => funext fun p => HostArm.held_switch E.read E.states E.hosts
        (fun _ _ => by rw [E.queues, E.lone]; exact congrArg (fun c => recordIn (recordsOf c) p) control)
        (fun _ _ => by rw [E.queues, E.lone]; exact congrArg (fun c => replyIn (optionsOf c) p) control)
      single := by
        intro t mem
        rw [E.states] at mem
        rcases List.mem_or_eq_of_mem_set mem with old | rfl
        · exact real.single t old
        · simp [E.queues]
      timers := congrArg (·.val) E.timers, wrote := E.wrote }
  have behind := ticking.past _ mem _ live.1
  rw [input] at behind
  rw [E.busy', sending] at clock
  have ticks := supplied.ticks clock absent behind
  rw [show disc.finish .switch p.rest _ a = N.rest from restN.symm] at ticks
  refine released.shown (disc := disc) owned ids oracle distinct buf held rest' sync wf live mem owner rfl
    kindA input chosen restN ?_ ?_ ?_ ticks.2 ?_ (run.still here) told
    cut ?_ stays
  · intro r inside
    rw [rows'] at inside
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact fine r old
    · change good N.rest
      rw [restN]; exact supplied.remains suits
  · change s.next_origin_seq.val ≤ N.cursor
    rw [after]; exact Nat.le_add_right _ _
  · change Clock N.rest _ _
    rw [freeN, privateN, servingN, List.append_nil, List.append_nil]
    exact ticks.1
  · change Lines N.rest N.cursor _
    rw [privateN, restN]
    exact supplied.lines lined (later := s'.next_origin_seq)
      (by change _ ≤ N.cursor; rw [after]; exact Nat.le_add_right _ _) clock absent behind
  · intro reserve
    cases is : c.next with
    | none => simp [reserved, is] at reserve
    | some v => exact .inl (queued v is)

/-! ## Every switch queue -/

/-- **The packet a switch port wakes for**, for every discipline and control.
    Under PFC it is the first packet whose class is not paused. With credits it
    is the discipline's winner, if the credits pay for it. Otherwise it is the
    head. HPCC's telemetry may stand beside any control and changes nothing. -/
def wakes (kept : Kept) (queue : List Nat) (seen : List Seen) : Option Nat :=
  match kept.queues with
  | [q] =>
    match pfcOf q.pfc, creditOf q.pfc with
    | some control, _ => firstOpen kept.net control.paused_by_controller seen
    | none, some control => afforded control q.scheduler seen
    | none, none => queue.head?
  | _ => queue.head?

/-- The switch part of the discipline. `host` is the host's part. -/
def ports (host : Discipline (Role H)) : Discipline (Role H) where
  token k := match k with
    | .host => host.token .host
    | .switch => fun kept _ queue seen => wakes kept queue seen
  finish k := match k with
    | .host => host.finish .host
    | .switch => stepped

/-- A completion changes no control, class order or image. -/
theorem stepped_keeps (kept : Kept) (seen : List Seen) (parent : event.Event) :
    (∀ q', (stepped kept seen parent).queues = [q'] → ∃ q, kept.queues = [q] ∧ q'.pfc = q.pfc) ∧
      (stepped kept seen parent).net = kept.net ∧ (stepped kept seen parent).order = kept.order := by
  unfold stepped
  split
  · rename_i q _ packet queues
    split
    · split
      · exact ⟨fun q' one => ⟨q, queues, by obtain rfl := List.singleton_inj.mp one; rfl⟩, rfl, rfl⟩
      · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩
    · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩
  · exact ⟨fun q' one => ⟨q', one, rfl⟩, rfl, rfl⟩

theorem stepped_headers (kept : Kept) (seen : List Seen) (parent : event.Event) :
    headers (stepped kept seen parent) = headers kept := by
  unfold stepped
  split
  · rename_i q _ packet queues
    split
    · split
      · simp only [headers, queues]
      · rfl
    · rfl
  · rfl

theorem ports_supplied (hosts : Rust → List (Row H)) (host : Discipline (Role H)) {good : Kept → Prop}
    (remains : ∀ {kept seen parent}, good kept → good (stepped kept seen parent)) :
    Supplied sentBits hosts (ports host) good where
  chooses := by
    intro x node parent c s q answer lone zero inv r seen _ named lines
    have queues : r.rest.queues = [erase q] := by simp [r, row, lone]
    have queueR : r.queue = (waitingPackets q).map (·.val) := by simp [r, row, lone]
    rw [queueR] at named
    change _ = wakes r.rest r.queue seen ∧ _
    simp only [wakes, queues, erase, pfcOf_unrecorded, creditOf_unrecorded]
    change _ = (match pfcOf q.pfc, creditOf q.pfc with
      | some control, _ => firstOpen r.rest.net control.paused_by_controller seen
      | none, some control => afforded control q.scheduler seen
      | none, none => r.queue.head?) ∧ _
    have queued : ∀ id ∈ waitingPackets q, id.val ∈ r.queue :=
      fun id waits => by rw [queueR]; exact List.mem_map.mpr ⟨id, waits, rfl⟩
    cases which : pfcOf q.pfc with
    | some control =>
      have mix : Compatible q.pfc := (compatible_unrecorded _).mp (lines.controls (erase q) queues)
      have plain := no_high_pause (q := q) mix which
      have lined := lines.classes (erase q) control queues ((pfcOf_unrecorded _).trans which)
      dsimp only [seen] at lined named ⊢
      rw [plain] at lined named queued ⊢
      obtain ⟨first, reads, run, next⟩ := answer.pfc control which
      obtain ⟨chosen, at'⟩ := first_open run zero inv named lined
      rw [next, Option.map_map]
      refine ⟨chosen, fun id is => ?_⟩
      obtain ⟨hit, first, rfl⟩ := Option.map_eq_some_iff.mp is
      exact queued hit.2 (List.mem_of_getElem? (at' hit first))
    | none =>
      cases credit : creditOf q.pfc with
      | none =>
        rw [answer.open_ which credit, queueR, List.head?_map]
        exact ⟨rfl, fun id hit => List.mem_map.mpr ⟨id, List.mem_of_mem_head? hit, rfl⟩⟩
      | some control =>
        have plain := no_high_credit (q := q) credit
        dsimp only [seen] at named ⊢
        rw [plain] at named queued ⊢
        obtain ⟨chosen, inside⟩ := paid_queued (answer.credit control credit) inv named
        exact ⟨chosen, fun id is => queued id (inside id is)⟩
  lines := by
    intro kept cursor later ids payload waiting last parent lines le clock absent behind
    obtain ⟨queues, net, order⟩ := stepped_keeps kept [last] parent
    have headed : headers (stepped kept [last] parent) = headers kept := stepped_headers kept [last] parent
    refine ⟨lines.classes.later le queues net order, by
      change InOrder (stepped kept [last] parent) (SwitchArm.behind (stepped kept [last] parent) waiting)
      rw [behind_same headed]
      exact lines.order.completed (List.drop_sublist _ _) clock absent behind, ?_⟩
    intro q' one'
    obtain ⟨q, one, same⟩ := queues q' one'
    rw [same]; exact lines.controls q one
  advances := by
    intro q q' e parent rate node kept queues good home rated step
    subst home
    change _ = stepped kept [some (resident e).seen] parent
    unfold Advanced at step
    split at step
    · rename_i wfq kind
      obtain ⟨after, run, rfl⟩ := step
      rw [rated wfq kind] at run
      have run' : scalar.wfq.complete Rational.arithmetic Library.tagOps wfq (resident e).packet
          parent.key.time_ns (rateOf kept.net (erase q).egress_link) parent.target =
          ok (.Ok (), after) := run
      have kind' : (erase q).scheduler = .WeightedFairQueue wfq := kind
      simp only [stepped, queues, Resident.seen, kind', run', Result.match.ok]
      rfl
    · have step : q' = q := step
      rw [step]
      have same' : (erase q).scheduler = q.scheduler := rfl
      simp only [stepped, queues, Resident.seen, same']
      rw [← queues]
  remains := remains
  ticks := stepped_clock

/-- **The arm `switch_tx_complete`**, for every switch queue: all disciplines,
    with PFC, credits or neither, with and without HPCC's telemetry. `good` is what
    the other arms assume of a switch queue. This arm only keeps it. -/
theorem ports_arm {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    (host : Discipline (Role H)) {good : Kept → Prop} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      x.image = y.image → hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (remains : ∀ {kept seen parent}, good kept → good (stepped kept seen parent))
    (packet : ∀ {p t}, fix.identity p = some t → image.packetIdentity p = ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxComplete
      (Completes image (ports host)) reached)
    (buf : TimerBuffer d (view (storage sentBits hosts) image
      (Inv sentBits image hosts good course payloads reached)))
    (held : buf.held = (storage sentBits hosts).timers)
    (rest' : buf.rest = Rest (storage sentBits hosts) image
      (Inv sentBits image hosts good course payloads reached)) :
    Arm buf image (Completes image (ports host)) fix.marks .SwitchTxComplete :=
  ⟨Completes.protocol ids oracle,
    handles agree owned ids oracle distinct packet routes run (ports_supplied hosts host remains) buf held rest'⟩

end DispatchProof.SwitchArm
