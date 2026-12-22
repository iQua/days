import Proof.Dispatch.ArmSpec
import Proof.Dispatch.Fresh
import Proof.Dispatch.PfcChoice

/-! # The arm `switch_tx_complete` at D1g's interface -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

variable {H : Type} {hosts : Rust → List (Row H)} {x y : Rust}

/-- `dispatch_into` clears its buffer and calls the arm. `dispatch_selected`
    extracts only when all nine arms do, so until then this is a premise,
    the same for each arm. -/
def Routes {A Y : Type} (d : Driver A Rust Y) (arm : model.TransitionHandler)
    (step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)) : Prop :=
  ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧ step x n a blank = ok (.Ok (), y, out)

/-- What the queue rows owe this arm, on the LPs that satisfy `good`: the
    port's control names its token, and the discipline's step is `finish`. -/
structure Supplied (hosts : Rust → List (Row H)) (disc : Discipline (Role H))
    (good : Kept → Prop) : Prop where
  chooses : ∀ {x : Rust} {node} {parent : event.Event} {c s q},
    Answer x node q c → s.queues.val = [q] → c.queue_slot.val = 0 →
    StoreProof.StoreInv StoreProof.payloadOf x.packets →
    let r := row x.switch_queue_bytes x.switch_pfc_orders x.image c.state_slot.val s
    let seen := seenOf x q.queue.contents
    good r.rest → seen.map (fun x => x.map fun y => y.2.id.val) = r.queue.map some →
    Lines r.rest r.cursor seen → c.next.map (·.val) = disc.token .switch r.rest parent r.queue seen
  advances : ∀ {q q' : image.SwitchQueueState} {e : StoreSpec.Entry image.PacketDescriptor}
    {parent : event.Event} {rate : U64} {node : event.NodeId} {kept : Kept},
    kept.queues = [erase q] → good kept → node = parent.target →
    (∀ wfq, q.scheduler = .WeightedFairQueue wfq → rate = rateOf kept.net q.egress_link) →
    Advanced q e.descriptor parent.key.time_ns rate node q' →
    { kept with queues := [erase q'] } =
      disc.finish .switch kept [some (resident e).seen] parent
  remains : ∀ {kept : Kept} {seen : List Seen} {parent : event.Event},
    good kept → good (disc.finish .switch kept seen parent)
  lines : ∀ {kept : Kept} {cursor : Nat} {later : U64} {waiting seen : List Seen}
    {parent : event.Event}, Lines kept cursor waiting → cursor ≤ later.val →
    Lines (disc.finish .switch kept seen parent) later.val waiting
  ticks : ∀ {kept : Kept} {ids : List Nat} {payload : Nat} {waiting : List Seen} {last : Seen}
    {parent : event.Event}, Clock kept (ids ++ [payload]) (waiting ++ [last]) → payload ∉ ids →
    (∀ wfq, wfqOf kept = some wfq → wfq.last_updated_ns.val ≤ parent.key.time_ns.val) →
    Clock (disc.finish .switch kept [last] parent) ids waiting ∧
      ∀ wfq, wfqOf (disc.finish .switch kept [last] parent) = some wfq →
        wfq.last_updated_ns.val ≤ parent.key.time_ns.val

variable {image : SimulationImage (family (Role H))}

section Completion

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {disc : Model.Discipline R}
  {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {s : MachineState (family R)}
  {r : TransitionResult (family R) n.kind}

/-- A completion keeps the queue, frees the wire of its own packet, and emits
    at most one wake. -/
theorem _root_.DispatchProof.Model.Completes.shape
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    a.kind = .TxComplete ∧ r.nextState.serviceQueue = (s.localState n).serviceQueue ∧
      (s.localState n).serviceQueue.Nodup ∧ r.nextState.committedService = [] ∧
      (s.localState n).committedService = [a.payload.val] ∧
      ∀ c ∈ r.children, c.kind = .txReady ∧ c.key.phase = 2 ∧ c.key.timeNs = a.key.time_ns.val := by
  obtain ⟨p, q, marks, next, reserve, _, _, done, _, _, _, shape, _, holds, _, _, _, _, rfl⟩ := call
  refine ⟨done, by rw [shape]; rfl, holds.unique, rfl, by rw [shape], ?_⟩
  intro c mem
  simp only [Egress.finishFrame] at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- **A completion keeps `Sound`.** It sends nothing, starts no service and
    releases only its own packet. -/
theorem _root_.DispatchProof.Model.Completes.keeps
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  obtain ⟨done, queue, unique, free, held, child⟩ := call.shape
  have copies : r.nextState.wireCopies = (s.localState n).serviceQueue := by
    rw [RoleState.wireCopies, queue, free, List.append_nil]
  refine ⟨copies ▸ unique, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i mem other
    rw [held, List.mem_singleton] at mem
    exact absurd ⟨congrArg kind done, mem.symm⟩ other
  · intro i mem
    rw [copies] at mem
    exact .inl (List.mem_append_left _ mem)
  · intro c mem; rw [(child c mem).1, (child c mem).2.1]; rfl
  · intro c mem kind; rw [(child c mem).1] at kind; cases kind
  · intro c mem came
    rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind
  · rintro c mem _ _ (⟨kind, _⟩ | ⟨kind | kind, _⟩) <;> rw [(child c mem).1] at kind <;> cases kind

/-- **A completion keeps `OnCourse`.** -/
theorem _root_.DispatchProof.Model.Completes.travels (course : Course)
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨_, queue, _, free, _, child⟩ := call.shape
  refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_, fun c mem came => ?_, fun c mem _ _ came => ?_⟩
  · rw [free] at mem; cases mem
  all_goals rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind

end Completion

/-- The counters of packet ids: `next_origin_seq` at a switch. `payloads` reads
    a host's `next_payload_seq`. -/
def counters (payloads : RoleState (family (Role H)) .host → Nat) : Counter (family (Role H))
  | .host, st => payloads st
  | .switch, st => st.privateState.cursor

/-- The switch LPs satisfy the configuration premise of the queue rows. -/
def Good (hosts : Rust → List (Row H)) (good : Kept → Prop) (x : Rust) : Prop :=
  ∀ r ∈ (storage hosts).rows x .switch, good r.rest

/-- **The one invariant of all nine arms**: the Rust state, its configuration
    and the machine. -/
def Inv (image : SimulationImage (family (Role H))) (hosts : Rust → List (Row H))
    (good : Kept → Prop) (course : Course) (payloads : RoleState (family (Role H)) .host → Nat)
    (x : Rust) (s : MachineState (family (Role H))) : Prop :=
  Real (storage hosts) x ∧ Good hosts good x ∧ Sound image s ∧ OnCourse image course s ∧
    Ticking image s ∧ Issued image (counters payloads) s ∧ Lining image s

theorem handles {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    {disc : Discipline (Role H)} {good : Kept → Prop} {marks : Mark}
    {course : Course} {payloads : RoleState (family (Role H)) .host → Nat}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (supplied : Supplied hosts disc good)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts good course payloads)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts good course payloads)) :
    HandlesAt buf image (Completes image disc) marks .SwitchTxComplete := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining⟩ := sync.valid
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
  obtain ⟨at'', s0, q0, sHere, qHere, rated, answer⟩ := decided (x := { x with packets := shown.packets, spray := choices }) real.whole decide
  obtain rfl : s = s0 := Option.some.inj (E.read.symm.trans sHere)
  obtain ⟨slot0, rfl⟩ : c.queue_slot.val = 0 ∧ q = q0 := by
    rw [E.lone] at qHere; cases h : c.queue_slot.val <;> simp [h] at qHere; exact ⟨rfl, qHere⟩
  replace E : Effect x shown n a blank children n.state_slot.val s s' q q' c.next e c.rate_bps :=
    at'' ▸ E
  have suits : good (row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s).rest :=
    fine _ (List.mem_of_getElem? (E.old (hosts := hosts)))
  have done : (project marks a).kind = .txComplete := congrArg kind kindA
  have phase : a.key.phase.val = 1 := by
    have := sound.phases _ live.1; rw [done] at this; exact this
  obtain ⟨inService, bit⟩ := sound.serving _ live.1 done _ mem owner
  have snapshot : (before.localState ⟨id, .switch, n.state_slot.val⟩).marked.contains a.payload.val =
      marks a := bit.symm
  have holds : Holds image (before.localState ⟨id, .switch, n.state_slot.val⟩) a.payload.val :=
    { unique := (List.nodup_append.mp (sound.copies _ mem)).1
      absent := fun waits => List.disjoint_of_nodup_append (sound.copies _ mem) waits inService
      marks := sound.marks _ mem }
  let R : Row Kept := row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s
  have input : before.localState ⟨id, .switch, n.state_slot.val⟩ =
      decode (R := Role H) (k := .switch) ((storage hosts).table x) R := by
    have at3 : (((storage hosts).rows x .switch).map
        (decode (R := Role H) (k := .switch) ((storage hosts).table x)))[slot.val]? =
        some (before.localState ⟨id, .switch, n.state_slot.val⟩) := read
    rw [slotted, List.getElem?_map, E.old (hosts := hosts)] at at3
    exact (Option.some.inj at3).symm
  obtain ⟨room, advanced, sent⟩ := emitted E.send
  have stored : R.wake = q'.tx_ready_pending := by
    rw [(advanced_keeps E.step).2.1]; simp [R, row, E.lone]
  have wakes : (if q'.tx_ready_pending then none else c.next).isSome =
      (!R.wake && c.next.isSome) := by
    rw [stored]; cases q'.tx_ready_pending <;> simp
  let N : Row Kept := row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s'
  let p := (decode (R := Role H) (k := .switch) ((storage hosts).table x) R).privateState
  let marked := (decode (R := Role H) (k := .switch) ((storage hosts).table x) R).marked
  let seq := s.next_origin_seq
  let reserve := !R.wake && c.next.isSome
  let mid : NodeDescriptor := ⟨id, .switch, n.state_slot.val⟩
  let final : Private (Role H .switch) :=
    { completed p (disc.finish .switch p.rest p.serving a) reserve with
      cursor := seq.val + (if reserve then 1 else 0) }
  let result := (Egress.finishFrame image mid p final R.queue marked a seq reserve (marks a)
    (c.next.getD a.payload)).result
  rw [input] at snapshot holds
  have busyR : R.busy = some a.payload.val := E.busy'
  have absent : a.payload.val ∉ R.queue := holds.absent
  have tableAt : ∀ i ∈ R.queue, (storage hosts).table shown i = (storage hosts).table x i := by
    intro i mem
    change (packets shown i).map resident = (packets x i).map resident
    rw [E.table]; simp [show i ≠ a.payload.val from fun eq => absent (eq ▸ mem)]
  have clock : Clock p.rest (R.queue ++ R.busy.toList) (p.waiting ++ p.serving) := by
    have := ticking.clocks _ mem
    rwa [input] at this
  have lined : Lines p.rest R.cursor p.waiting := by
    have := lining _ mem
    rwa [input] at this
  have seen : seenOf { x with packets := shown.packets, spray := choices } q.queue.contents =
      p.waiting := by
    have queueR : R.queue = q.queue.contents.map (·.val) := by simp [R, row, E.lone]
    have : p.waiting = R.queue.map fun i => ((storage hosts).table shown i).map Resident.seen :=
      List.map_congr_left fun i mem => by rw [tableAt i mem]
    rw [this, queueR, List.map_map]; rfl
  have names : p.waiting.map (fun x => x.map fun y => y.2.id.val) = R.queue.map some := by
    have both := clock.named
    rw [List.map_append, List.map_append] at both
    exact (List.append_inj both (by simp [p, decode])).1
  have chosen := supplied.chooses (x := { x with packets := shown.packets, spray := choices })
    (s := s) (parent := a) answer E.lone slot0 E.store
  simp only [at'', seen] at chosen
  replace chosen := chosen suits names lined
  have home : n.id = a.target := UScalar.eq_of_val_eq owner'
  have sending : p.serving = [some (resident e).seen] := by
    have entry : (storage hosts).table x a.payload.val = some (resident e) :=
      congrArg (Option.map resident) E.stored
    change (R.busy.toList.map fun i => ((storage hosts).table x i).map Resident.seen) = _
    rw [busyR]; simp [entry]
  have restN : N.rest = disc.finish .switch p.rest p.serving a := by
    have queues : R.rest.queues = [erase q] := by simp [R, row, E.lone]
    have step := supplied.advances queues suits home rated E.step
    rw [sending]
    refine Eq.trans ?_ step
    simp only [N, R, row, E.physical, E.arrived, E.dropped, E.queues, List.map_cons, List.map_nil]
    rfl
  have written : decode (R := Role H) (k := .switch) ((storage hosts).table shown) N =
      result.nextState := by
    have queueN : N.queue = R.queue := E.queue
    have busyN : N.busy = none := E.free
    have waitingN : (R.queue.map fun i => ((storage hosts).table shown i).map Resident.seen) =
        R.queue.map fun i => ((storage hosts).table x i).map Resident.seen :=
      List.map_congr_left fun i mem => by rw [tableAt i mem]
    have marksN : (N.wire.filter fun i => ((storage hosts).table shown i).any Resident.marked) =
        marked.filter (· != a.payload.val) := by
      have old : marked = (R.queue ++ [a.payload.val]).filter
          fun i => ((storage hosts).table x i).any Resident.marked := by
        simp only [marked, decode, Row.wire, busyR, Option.toList_some]
      rw [old, List.filter_filter, List.filter_append]
      have tail : ([a.payload.val].filter fun i => (i != a.payload.val) &&
          ((storage hosts).table x i).any Resident.marked) = [] := by simp
      rw [tail, List.append_nil]
      simp only [Row.wire, busyN, queueN, Option.toList_none, List.append_nil]
      refine List.filter_congr fun i mem => ?_
      have ne : (i != a.payload.val) = true := bne_iff_ne.mpr fun eq => absent (eq ▸ mem)
      rw [tableAt i mem, ne, Bool.true_and]
    have wakeN : N.wake = (R.wake || reserve) := by
      have new : N.wake = (q'.tx_ready_pending || c.next.isSome) := by simp [N, row, E.queues, freed]
      rw [new, ← stored]; simp only [reserve]; cases R.wake <;> simp
    have departedN : N.departed = R.departed + 1 := E.departed
    have cursorN : N.cursor = seq.val + (if reserve then 1 else 0) := by
      change s'.next_origin_seq.val = _
      rw [advanced, wakes]
    have privateN : (decode (R := Role H) (k := .switch) ((storage hosts).table shown) N).privateState =
        final := by
      simp only [decode, queueN, waitingN, busyN, restN, wakeN, departedN, cursorN,
        Option.toList_none, List.map_nil]
      rfl
    refine Eq.trans (b := ⟨final, R.queue, [], marked.filter (· != a.payload.val)⟩) ?_ rfl
    rw [← privateN, ← marksN]
    simp only [decode, queueN, busyN, Option.toList_none]
    rfl
  have body : Completes image disc .SwitchTxComplete mid a (marks a) (before.localState mid) seq
      (if reserve then [Host.wake { a with payload := c.next.getD a.payload } seq] else []) none
      result := by
    refine ⟨p, R.queue, marked, c.next, reserve, mem, owner, kindA, rfl, phase, ?_, ?_, snapshot, ?_,
      chosen, rfl, rfl, rfl, rfl⟩
    · intro on; exact room (by rw [wakes]; exact on)
    · rw [input]; simp only [decode, busyR, p, marked, Option.toList_some]
    · rw [input]; exact holds
  have rows' := E.rows (hosts := hosts)
  have stateN : Wrote (storage hosts) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ E.hosts E.segments
        | switch => exact absurd rfl ne
      others := fun k i r at' other i' mem => E.others real k i r at' other i' mem }
  have next : N.cursor = seq.val + (if reserve then 1 else 0) := by
    change s'.next_origin_seq.val = _
    rw [advanced, wakes]
  have real' := E.real real (agree _ _ E.hosts E.segments)
  have declared := cursorAt_declared (S := storage hosts) ids range mem
  have size : (if reserve then [Host.wake { a with payload := c.next.getD a.payload } seq]
      else []).length = if reserve then 1 else 0 := by cases reserve <;> rfl
  refine ⟨seq, _, none, result, ⟨body, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change s.next_origin_seq.val = cursorAt (storage hosts) image x id
    refine Eq.trans ?_ declared.symm
    have at3 := E.old (hosts := hosts)
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
    rfl
  · rw [sent, empty, wakes]
    simp only [List.nil_append, reserve, seq, stored]
    cases q'.tx_ready_pending <;> cases c.next <;> simp
  · intro row' inside
    cases on : reserve <;> simp only [on, ite_true, Bool.false_eq_true, ite_false, List.mem_singleton,
      List.not_mem_nil] at inside
    subst inside; exact quiet _ rfl
  · rw [held]
    change shown.superseded_timers.val = x.superseded_timers.val ++ []
    rw [E.timers, List.append_nil]
  · change Model.arena (storage hosts) shown = _
    rw [stateN.arena, written]; rfl
  · rw [size]
    exact stateN.cursor owned ids range mem next
  · rw [rest']
    refine ⟨stateN.range range, real', ?_, ?_, ?_, ?_, ?_, lining.step ?_⟩
    · intro r inside
      rw [rows'] at inside
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact fine r old
      · change good N.rest
        rw [restN]; exact supplied.remains suits
    · exact sound.step wf.1 ids mem live.1 owner
        (Completes.effects oracle body before).wire body.keeps
    · exact on.step distinct wf.1 ids mem live.1 owner (body.travels course)
    · refine ticking.step wf.1 mem live.1 (least_first live) ?_
      have behind := ticking.past _ mem _ live.1
      rw [input] at behind
      rw [busyR, sending] at clock
      obtain ⟨clock', behind'⟩ := supplied.ticks clock absent behind
      refine ⟨?_, ?_, fun c inside => (body.shape.2.2.2.2.2 c inside).2.2.ge⟩
      · change Clock (disc.finish .switch p.rest p.serving a) (R.queue ++ []) (p.waiting ++ [])
        rw [sending, List.append_nil, List.append_nil]; exact clock'
      · change ∀ wfq, wfqOf (disc.finish .switch p.rest p.serving a) = some wfq → _
        rw [sending]; exact behind'
    · refine issued.step wf.1 ids mem ⟨?_, ?_⟩
      · rw [input]
        change s.next_origin_seq.val ≤ seq.val + (if reserve then 1 else 0)
        exact Nat.le_add_right _ _
      · rintro i (kept | ⟨c, inside, came, _⟩)
        · refine .inl (issued.held _ mem i ?_)
          have kept : i ∈ R.queue ++ [] := kept
          rw [List.append_nil] at kept
          rw [input]; exact List.mem_append_left _ kept
        · have idle := (body.shape.2.2.2.2.2 c inside).1
          rcases came with came | came <;> rw [idle] at came <;> cases came
    · change Lines (disc.finish .switch p.rest p.serving a)
        (seq.val + (if reserve then 1 else 0)) p.waiting
      rw [← next]
      exact supplied.lines lined (by change _ ≤ N.cursor; rw [next]; exact Nat.le_add_right _ _)

/-! ## Queues without credits -/

/-- No queue needs credits. Any discipline may serve it, PFC may pause its
    classes, and HPCC's telemetry may be present: it does not change which
    packet is next. -/
def Creditless (kept : Kept) : Prop := ∀ q ∈ kept.queues, creditOf q.pfc = none

/-- A switch port wakes for its head. Under PFC it wakes for the first packet
    whose class is not paused. `host` is the host's part. -/
def creditless (host : Discipline (Role H)) : Discipline (Role H) where
  token k := match k with
    | .host => host.token .host
    | .switch => fun kept _ queue seen =>
      match kept.queues.head?.bind fun q => pfcOf q.pfc with
      | some control => firstOpen kept.net control.paused_by_controller seen
      | none => queue.head?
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

theorem creditless_supplied (hosts : Rust → List (Row H)) (host : Discipline (Role H)) :
    Supplied hosts (creditless host) Creditless where
  chooses := by
    intro x node parent c s q answer lone zero inv r seen good named lines
    have queues : r.rest.queues = [erase q] := by simp [r, row, lone]
    have uncredited : creditOf q.pfc = none := good (erase q) (by simp [queues])
    change _ = match r.rest.queues.head?.bind fun q => pfcOf q.pfc with
      | some control => firstOpen r.rest.net control.paused_by_controller seen
      | none => r.queue.head?
    rw [queues]
    change _ = match pfcOf q.pfc with
      | some control => firstOpen r.rest.net control.paused_by_controller seen
      | none => r.queue.head?
    have queueR : r.queue = q.queue.contents.map (·.val) := by simp [r, row, lone]
    cases which : pfcOf q.pfc with
    | none =>
      rw [answer.open_ which uncredited, queueR, List.head?_map]
    | some control =>
      obtain ⟨first, reads, run, next⟩ := answer.pfc control which
      rw [next, Option.map_map]
      rw [queueR] at named
      exact chosen run zero inv named (lines (erase q) control queues which)
  lines := by
    intro kept cursor later waiting seen parent lines le
    obtain ⟨queues, net, order⟩ := stepped_keeps kept seen parent
    exact lines.later le queues net order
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
  remains := by
    intro kept seen parent good
    change Creditless (stepped kept seen parent)
    unfold stepped
    split
    · rename_i q _ packet queues
      split
      · split
        · intro q' mem
          obtain rfl := List.mem_singleton.mp mem
          exact good q (by simp [queues])
        · exact good
      · exact good
    · exact good
  ticks := stepped_clock

/-- **The arm `switch_tx_complete`** on queues of every discipline, with and
    without PFC, that need no credits. -/
theorem creditless_arm {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    (host : Discipline (Role H)) {marks : Mark} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts Creditless course payloads)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts Creditless course payloads)) :
    Arm buf image (Completes image (creditless host)) marks .SwitchTxComplete :=
  ⟨Completes.protocol ids oracle,
    handles agree owned ids oracle distinct routes quiet (creditless_supplied hosts host) buf held rest'⟩

end DispatchProof.SwitchArm
