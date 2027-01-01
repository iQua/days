import Proof.Dispatch.SwitchDiscipline
import Proof.Dispatch.PortInvariant

/-! # The arm `switch_tx_complete` at D1g's interface -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {H : Type} {sentBits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}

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
  obtain rfl : q = q0 := Option.some.inj (E.found.symm.trans qHere)
  replace E : Effect x shown n a blank children n.state_slot.val c.queue_slot.val s s' q q' c.next e c.rate_bps :=
    at'' ▸ E
  let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s
  let N := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s'
  let p := portRow sentBits n.state_slot.val q
  let k := atPort R c.queue_slot.val
  let t := (storage sentBits hosts).table x
  let v := (storage sentBits hosts).table shown
  have found : R.ports[c.queue_slot.val]? = some p := E.portAt
  have busy : p.busy = some a.payload.val := by simp [p, portRow, E.busy]
  have ports : N.ports = R.ports.set c.queue_slot.val (p.finish c.next.isSome) := E.ports
  have length : R.rest.queues.length = R.ports.length := by simp [R, row]
  have written : N.rest = { R.rest with queues := R.rest.queues.set c.queue_slot.val (erase q') } :=
    E.kept
  rw [slotted] at read
  have input : before.localState ⟨id, .switch, n.state_slot.val⟩ =
      decode (R := Role H) (k := .switch) t R := input read (E.old (hosts := hosts))
  have apart := sound.copies _ mem
  have clocks := ticking.clocks _ mem
  have behind := ticking.past _ mem _ live.1
  have lines := lining _ mem
  rw [input] at apart clocks behind lines
  change (R.queue ++ R.committed).Nodup at apart
  have once := List.Nodup.of_append_right apart
  have absent : a.payload.val ∉ R.queue :=
    fun waits => List.disjoint_of_nodup_append apart waits E.busy'
  have away : a.payload.val ∉ p.queue := fun waits => absent (port_mem found waits)
  have all : PerPort good a.key.time_ns.val t R :=
    (perPort_iff (H := H)).mpr ⟨fine _ (List.mem_of_getElem? (E.old (hosts := hosts))), clocks, behind, lines⟩
  obtain ⟨suits, clock, past, lined⟩ := all _ p found
  rw [busy, Option.toList_some, List.map_singleton] at clock
  have tableAt : ∀ i ∈ R.queue, v i = t i := by
    intro i wait
    change (packets shown i).map resident = (packets x i).map resident
    rw [E.table]; simp [show i ≠ a.payload.val from fun eq => absent (eq ▸ wait)]
  have seen : seenOf { x with packets := shown.packets, spray := choices } (waitingPackets q) =
      waitingView t p := by
    rw [← waitingView_eq found tableAt]
    simp only [waitingView, p, portRow, List.map_map]
    rfl
  have names : (waitingView t p).map (fun x => x.map fun y => y.2.id.val) = p.queue.map some := by
    have both := clock.named
    rw [List.map_append, List.map_append] at both
    exact (List.append_inj both (by simp [waitingView])).1
  obtain ⟨queues, net, order, _⟩ := atPort_read (bits := sentBits) (bytes := x.switch_queue_bytes)
    (orders := x.switch_pfc_orders) (net := x.image) (slot := n.state_slot.val) E.found
  have chosen := supplied.chooses (x := { x with packets := shown.packets, spray := choices })
    (parent := a) (cursor := R.cursor) answer queues net (by rw [at'']; exact order) E.store
  simp only [seen] at chosen
  obtain ⟨chosen, queued⟩ := chosen suits names lined
  have token : c.next.map (·.val) =
      disc.tokenAt .switch (decode (R := Role H) (k := .switch) t R).privateState a R.queue := by
    rw [token_at supplied.focus found busy once]
    exact chosen
  have home : n.id = a.target := UScalar.eq_of_val_eq owner'
  have serving : t.serving a.payload.val = some (active x a.payload.val e) := by
    change (packets x a.payload.val).map _ = _
    rw [E.stored]; rfl
  have stepped : disc.finish .switch k [t.serving a.payload.val] a = { k with queues := [erase q'] } := by
    rw [serving]
    exact (supplied.advances (e := { e with descriptor := transmitted x a.payload.val e.descriptor })
      queues suits home (by intro wfq is; rw [net]; exact rated wfq is) E.step).symm
  have finished := finish_at supplied.focus supplied.install found busy once (t := t) stepped written length
  obtain ⟨room, advanced, sent⟩ := emitted E.send
  have stored : R.pending a.payload.val = q'.tx_ready_pending := by
    rw [Row.pending_at found busy once, (advanced_keeps E.step).2.1]; rfl
  have wakes : (if q'.tx_ready_pending then none else c.next).isSome = reserved R c.next a.payload.val := by
    simp only [reserved, stored]; cases q'.tx_ready_pending <;> simp
  have after : N.cursor = s.next_origin_seq.val + if reserved R c.next a.payload.val then 1 else 0 := by
    change s'.next_origin_seq.val = _
    rw [advanced, wakes]
  have le : R.cursor ≤ s'.next_origin_seq.val := by
    change s.next_origin_seq.val ≤ N.cursor
    rw [after]; exact Nat.le_add_right _ _
  have rows' := E.rows (sentBits := sentBits) (hosts := hosts)
  have released : Released (k := .switch) (storage sentBits hosts) x shown n.state_slot.val a R N c.next e
      s.next_origin_seq children :=
    { old := E.old, own := rows', host := nofun, release := ⟨_, _, found, busy, ports⟩
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ E.hosts E.segments E.net
        | switch => exact absurd rfl ne
      departed := E.departed, before := rfl, after := after
      room := fun on => room (wakes.trans on)
      sent := by
        rw [sent, empty, wakes]
        have pending : @Row.pending (Role H .switch) R a.payload.val = q'.tx_ready_pending := stored
        simp only [List.nil_append, reserved, stored, pending]
        cases q'.tx_ready_pending <;> cases c.next <;> simp
      raw := E.raw, stored := E.stored, table := E.table, store := E.store, whole := E.whole, net := E.net
      quiet := .of_hosts E.hosts E.wires ⟨E.flag, E.segments, congrArg _ E.hosts⟩
      paths := E.paths
      records := funext fun m => funext fun p => HostArm.held_switch E.read E.states E.hosts
        (fun _ _ => by rw [E.controls]) (fun _ _ => by rw [E.controls])
      single := E.assigned real.single
      timers := congrArg (·.val) E.timers, wrote := E.wrote }
  have next : PerPort good a.key.time_ns.val v N := by
    refine all.release found busy once ports written tableAt (fun j ne => active_same (E.raw.other j ne))
      (later := s'.next_origin_seq) le rfl ?_
    rw [atPort_write found busy ports length written, ← stepped]
    have ticks := supplied.ticks (parent := a) clock away past
    exact ⟨supplied.remains suits, by rw [List.append_nil]; exact ticks.1, ticks.2,
      supplied.lines lined le clock away past⟩
  obtain ⟨configured, ticks, prior, inLine⟩ := (perPort_iff (H := H)).mp next
  refine released.shown (disc := disc) owned ids oracle distinct buf held rest' sync wf live mem owner rfl
    kindA input token finished ?_ le ticks prior inLine (run.still here) told cut ?_ stays
  · intro r inside
    rw [rows'] at inside
    rcases List.mem_or_eq_of_mem_set inside with old | rfl
    · exact fine r old
    · exact configured
  · intro reserve
    cases is : c.next with
    | none => simp [reserved, is] at reserve
    | some v => exact .inl (port_mem found (queued v is))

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
