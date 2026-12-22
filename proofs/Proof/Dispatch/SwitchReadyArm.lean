import Proof.Dispatch.SwitchReady
import Proof.Dispatch.HostArm
import Proof.Dispatch.CreditChoice

/-! # The arm `switch_tx_ready` at D1g's interface

`ready_handles` holds for any discipline and any queue position. A row
supplies the effect of the call (`Took`) and `Starts`. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf pathVia via_link decodes Paths Known Wired Listed pathsOf table_kept service_sent remarked)

/-- The host rows of the arms: `HostArm.lean`'s. -/
abbrev H := HostArm.Kept

/-! ## Lists -/

theorem moved_perm {α : Type} {l : List α} {i : Nat} {a : α} (at' : l[i]? = some a) :
    (l.eraseIdx i ++ [a]).Perm l := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact List.perm_append_comm.trans (List.getElem_cons_eraseIdx_perm fits)

/-- A start moves a packet from the queue to the wire. The WFQ clock stays. -/
theorem clock_served {kept kept' : Kept} {ids : List Nat}
    {seen : List Seen} {i a : Nat} {x : Seen} (clock : Clock kept ids seen)
    (same' : wfqOf kept' = wfqOf kept) (at' : ids[i]? = some a) (here : seen[i]? = some x) :
    Clock kept' (ids.eraseIdx i ++ [a]) (seen.eraseIdx i ++ [x]) := by
  have perm : (descriptors (seen.eraseIdx i ++ [x])).Perm (descriptors seen) :=
    (moved_perm here).filterMap _
  constructor
  · have last := congrArg (·[i]?) clock.named
    simp only [List.getElem?_map, at', here, Option.map_some, Option.some.injEq] at last
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton, last,
      ← List.eraseIdx_map, ← List.eraseIdx_map, clock.named]
  · intro wfq which; exact clock.valid wfq (same' ▸ which)
  · intro wfq which d mem; exact clock.tagged wfq (same' ▸ which) d (perm.mem_iff.mp mem)
  · intro wfq which c fits
    rw [clock.counted wfq (same' ▸ which) c fits, perm.countP_eq]

/-! ## `Real` after the call -/

variable {sentBits : SentBits} {SPRAY : Bool} {hosts : Rust → List (Row H)} {policy : Policy} {x y : Rust}
  {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
  {slot : Nat} {R N : Row Kept}

theorem Took.moved (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) :
    Moved sentBits hosts x y slot R N := by
  cases T with
  | idle moved => exact moved
  | serve moved => exact moved

theorem Took.free (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) : R.busy = none := by
  cases T with
  | idle _ free => exact free
  | serve _ free => exact free

/-- A switch row is decoded from the state of its slot. -/
theorem row_of (at' : ((storage sentBits hosts).rows x .switch)[slot]? = some R) :
    ∃ s, R = row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s := by
  have at' : (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image) :
    List (Row Kept))[slot]? = some R := at'
  rw [List.getElem?_mapIdx] at at'
  obtain ⟨s, _, eq⟩ := Option.map_eq_some_iff.mp at'
  exact ⟨s, eq.symm⟩

/-- The table that every LP decodes does not change. -/
theorem Took.table (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) (p : Nat) :
    (storage sentBits hosts).table y p = (storage sentBits hosts).table x p := by
  cases T with
  | idle _ _ _ _ same => change (packets y p).map _ = _; simp only [packets, same]; rfl
  | serve _ _ _ _ _ stored _ _ table => exact table_kept stored table p

theorem Took.content (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) :
    SwitchArm.content y = SwitchArm.content x := by
  cases T with
  | idle _ _ _ _ same => unfold SwitchArm.content; simp only [packets, same]
  | serve _ _ _ _ _ stored _ _ table => exact SwitchArm.content_kept stored table

/-- The call changes no descriptor and stores no new packet. -/
theorem Took.same (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) (p : Nat)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  cases T with
  | idle _ _ _ _ same => exact ⟨e', by simpa only [packets, same] using now, .refl _⟩
  | serve _ _ _ _ _ stored _ _ table =>
    rw [table] at now
    beta_reduce at now
    split at now
    · rename_i here; subst here
      obtain rfl := Option.some.inj now
      exact ⟨_, stored, .refl _⟩
    · exact ⟨e', now, .refl _⟩

theorem Took.shorter (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) :
    ∀ p ∈ N.queue, p ∈ R.queue := by
  cases T with
  | idle _ _ _ after => subst after; exact fun _ mem => mem
  | serve _ _ _ _ after => subst after; exact fun _ mem => List.mem_of_mem_eraseIdx mem

/-- **`Real` survives the call.** -/
theorem Took.real (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N)
    (real : Real (storage sentBits hosts) x) (agree : hosts y = hosts x) : Real (storage sentBits hosts) y := by
  have M := T.moved
  have hostRows : (storage sentBits hosts).rows y .host = (storage sentBits hosts).rows x .host := agree
  have entry : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧
      e'.resident.terminal = e.resident.terminal ∧
      e.resident.transmitters + (if N.busy = some p then 1 else 0) ≤ e'.resident.transmitters := by
    intro p e' stored'
    cases T with
    | idle _ free _ after same =>
      refine ⟨e', by simpa only [packets, same] using stored', rfl, ?_⟩
      have : N.busy = none := by rw [after]; exact free
      simp [this]
    | @serve _ payload e _ _ _ _ _ _ _ _ _ _ _ after stored _ _ table =>
      have busy : N.busy = some payload.val := by rw [after]
      rw [table] at stored'
      by_cases h : p = payload.val
      · subst h
        simp only [ite_true, Option.some.injEq] at stored'
        subst stored'
        exact ⟨e, stored, rfl, by simp [busy]⟩
      · simp only [h, ite_false] at stored'
        exact ⟨e', stored', rfl, by simp [busy, Ne.symm h]⟩
  refine ⟨M.whole.trans real.whole, M.single, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ _ store => exact store
  · intro p e' stored'
    obtain ⟨e, stored, _, more⟩ := entry p e' stored'
    have counted := real.counted p e stored
    have count := countP_replaced (P := fun r : Row Kept => decide (r.busy = some p)) (b := N) M.old
    simp only [T.free, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero,
      decide_eq_true_eq] at count
    simp only [serving, hostRows, M.new] at counted ⊢
    have count' : (((storage sentBits hosts).rows x .switch).set slot N).countP (·.busy = some p) =
        ((storage sentBits hosts).rows x .switch).countP (·.busy = some p) + if N.busy = some p then 1 else 0 :=
      count
    omega
  · intro p e' stored' gone k r mem
    obtain ⟨e, stored, same, _⟩ := entry p e' stored'
    rw [same] at gone
    cases k with
    | host => exact real.idle p e stored gone .host r (hostRows ▸ mem)
    | switch =>
      rw [M.new] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact real.idle p e stored gone .switch r old'
      · exact fun waits => real.idle p e stored gone .switch _ (List.mem_of_getElem? M.old)
          (T.shorter p waits)

/-! ## The arm -/

/-- What a discipline owes for the packet it starts, on the LPs that satisfy
    `good`. A start pays for no virtual time and keeps the class order. -/
structure Starts (policy : Policy) (good : Kept → Prop) : Prop where
  keeps : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → good (policy.start kept seen i parent)
  clock : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → wfqOf (policy.start kept seen i parent) = wfqOf kept
  lines : ∀ {kept : Kept} {queue : List Nat} {seen : List Seen} {i : Nat} {parent : event.Event}
    {cursor : Nat} {later : U64}, good kept → Lines kept cursor seen →
    seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some →
    policy.pick kept queue seen = some i → cursor ≤ later.val →
    Lines (policy.start kept seen i parent) later.val (seen.eraseIdx i)

variable {image : SimulationImage (family (Role H))}

/-- A way out of a switch port leaves over a link of the image. -/
theorem way_link {way : Option spray.DecodedPath} {kept : Kept} {packet : RustTime.image.PacketDescriptor}
    {l : TimeProof.Hop} {t : U64} (path : wayOut way kept packet = some (l, t)) :
    ∃ egress, linkOf kept.net egress = some l ∧ pathVia kept.net way egress packet = some (l, t) := by
  unfold wayOut at path
  split at path
  · obtain ⟨egress, _, path⟩ := Option.bind_eq_some_iff.mp path
    exact ⟨egress, via_link path, path⟩
  · cases path

/-- The way out does not depend on the packet's CE bit. -/
theorem way_congr {way : Option spray.DecodedPath} {kept : Kept} {c d : RustTime.image.PacketDescriptor}
    (flow : c.flow = d.flow) (kind : c.kind = d.kind) : wayOut way kept c = wayOut way kept d := by
  unfold wayOut
  split
  · refine congrArg _ (funext fun egress => ?_)
    simp only [pathVia, HostArm.pathOf, HostArm.onward, flow, kind]
  · rfl

/-- **The arm `switch_tx_ready`** for any row that supplies its effect. -/
theorem ready_handles {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage}
    {other : Port (Role H)}
    {good : Kept → Prop} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : Facts → Prop} {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    {call' : Rust → RustTime.image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      x.image = y.image → hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxReady call')
    (took : ∀ {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
      {before out : alloc.vec.Vec event.Event}, Real (storage fix.sent hosts) x → Good fix.sent hosts good x →
      (∀ r, ((storage fix.sent hosts).rows x .switch)[node.state_slot.val]? = some r →
        r.queue.Nodup ∧ Named x r.queue) →
      call' x node parent before = ok (.Ok (), y, out) →
      ∃ R N, Took fix.sent SPRAY hosts policy x y node parent before out node.state_slot.val R N)
    (starts : Starts policy good)
    (wired : Wired image net (pathsOf fix.chosen) course (Known fix.identity))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (switchPort (pathsOf fix.chosen) policy other)) reached)
    (buf : TimerBuffer d (view (storage fix.sent hosts) image (Inv fix.sent image hosts good course payloads reached)))
    (held : buf.held = (storage fix.sent hosts).timers)
    (rest' : buf.rest = Rest (storage fix.sent hosts) image (Inv fix.sent image hosts good course payloads reached)) :
    HandlesAt buf image (Serves image (switchPort (pathsOf fix.chosen) policy other)) fix.marks .SwitchTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (storage fix.sent hosts).timers x shown before n .SwitchTxReady a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have told := run.marked here call'
  have sends := run.sent here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨timeless, range, real, fine, sound, on, ticking, issued, lining, trace⟩ := sync.valid
  have shape : handler .SwitchTxReady = (.switch, .txReady) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxReady := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .switch, n.state_slot.val⟩
  rw [slotted] at read
  have single : ∀ r, ((storage fix.sent hosts).rows x .switch)[n.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue := by
    intro r at3
    have eq : before.localState mid =
        decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) r := SwitchArm.input read at3
    have copies := sound.copies _ mem
    have clock := (ticking.clocks _ mem)
    rw [eq] at copies clock
    have both := clock.named
    simp only [List.map_append, RoleState.wireCopies] at both
    exact ⟨(List.nodup_append.mp copies).1, (List.append_inj both (by simp [decode])).1⟩
  obtain ⟨R, N, T⟩ := took real fine single arm
  have M := T.moved
  have input : before.localState mid =
      decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) R := SwitchArm.input read M.old
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have busyR := T.free
  let p := (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) R).privateState
  let bits := (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    rw [input]; simp only [decode, busyR, p, bits, Option.toList_none]
  have unique : R.queue.Nodup := (single R M.old).1
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := storage fix.sent hosts) ids range mem
  have oldRow : R ∈ (storage fix.sent hosts).rows x .switch := List.mem_of_getElem? M.old
  have suits : good R.rest := fine _ oldRow
  have onNet : R.rest.net = net := by
    obtain ⟨_, rfl⟩ := row_of M.old
    exact (run.still trace).1
  -- The values that the run fixed for a packet that waits here.
  have known : ∀ {i : Nat} {payload : event.PayloadId} {e}, R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      HostArm.Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v → v = pathsOf fix.chosen e.descriptor.id := by
    intro i payload e waits stored named
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [input]; exact List.mem_of_getElem? waits
    have identity : fix.identity payload.val = some (factsOf e.descriptor) :=
      run.known trace _ _ (by
        change (packets x payload.val).map _ = _
        rw [stored]; rfl)
    obtain ⟨⟨t, is, travels⟩, path⟩ := run.waits trace mid mem _ waiting
    obtain rfl := Option.some.inj (identity.symm.trans is)
    obtain ⟨w, now, fixed⟩ := path (by
      change (packets x payload.val).map _ ≠ none
      rw [stored]; simp)
    refine ⟨listed.agrees (by rw [named]; exact identity), by rw [listed.packet identity]; exact travels, fun decoded => ?_⟩
    rw [chosen_decodes stored now decoded, named]
    simp only [pathsOf, fixed, Option.join_some]
  have counter : cursorAt (storage fix.sent hosts) image x id = before.nextOriginSeq id := congrFun sync.cursor id
  have start : R.cursor = cursorAt (storage fix.sent hosts) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 := M.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
  have waiting : p.waiting = seenIn x R.queue := rfl
  have stateN : Wrote (storage fix.sent hosts) x shown mid N :=
    { own := M.new
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ M.hosts M.segments M.net
        | switch => exact absurd rfl ne
      others := fun k i r at' other => .of fun i' mem => T.table i' }
  have tables : (storage fix.sent hosts).table shown = (storage fix.sent hosts).table x := funext T.table
  have real' := T.real real (agree _ _ M.hosts M.segments M.net)
  have clock : Clock p.rest R.queue p.waiting := by
    have := ticking.clocks _ mem
    rw [inputEq] at this
    have serving : p.serving = [] := by simp only [p, decode, busyR]; rfl
    simpa only [ClockAt, RoleState.wireCopies, serving, List.append_nil] using this
  have behind : ∀ wfq, wfqOf p.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val := by
    have := ticking.past _ mem _ live.1
    rwa [inputEq] at this
  have lined : Lines p.rest R.cursor p.waiting := by
    have := lining _ mem
    rwa [inputEq] at this
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role H)) mid.kind},
      Serves image (switchPort (pathsOf fix.chosen) policy other) .SwitchTxReady mid a (fix.marks a) (before.localState mid)
        seq rows none r →
      seq.val = cursorAt (storage fix.sent hosts) image x id →
      children.val = rows.map Recorded.event → (∀ row ∈ rows, fix.marks row.event = row.marked) →
      decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table shown) N = r.nextState →
      N.cursor = seq.val + rows.length → good N.rest →
      ClockAt r.nextState → BehindAt a.key.time_ns.val r.nextState → LinedAt r.nextState →
      (∀ {i : Nat} {v : Service} {d' arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        r.children = (servicePair v d' arr nxt).map Recorded.wire →
        Next course v.payload.val mid.id v.target.val) →
      (∀ c ∈ r.children, Arrives c → SwitchArm.content shown c.payload ≠ none) →
      ∃ seq rows req r, Shown buf image (Serves image (switchPort (pathsOf fix.chosen) policy other)) fix.marks before x shown mid
        .SwitchTxReady a children seq rows req r := by
    intro seq rows r body started batch marked written advanced good' clock' behind' lined' forwards alive
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked, ?_, ?_, ?_, ?_⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [M.timers, List.append_nil]
    · change Model.arena (storage fix.sent hosts) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem advanced
    · have travels := body.travels course forwards
      have wire := body.effects before
      have grows : counters payloads (before.localState mid) ≤ counters payloads r.nextState := by
        rw [← written, inputEq]
        change R.cursor ≤ N.cursor
        rw [advanced, started, start]; exact Nat.le_add_right _ _
      have on' := on.step distinct wf.1 ids mem live.1 owner travels
      have issued' := issued.step (e := project fix.marks a) wf.1 ids mem (body.issues issued mem grows)
      have keeps := body.keeps on distinct mem owner travels
      have moves : Moves image (counters payloads) course before mid (project fix.marks a) r := by
        have old : ∀ p, (p ∈ r.nextState.serviceQueue ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) →
            ¬Unused image before p := fun p used unused =>
          unused.1 mid mem (List.mem_append_left _ (body.old p (used.imp (List.mem_append_left _) fun sent => sent)))
        exact ⟨travels, fun p waits unused => absurd unused (old p (.inl waits)),
          fun c inside came unused => absurd unused (old _ (.inr ⟨c, inside, came, rfl⟩)),
          fun c inside timer => absurd timer.1 (body.untimed c inside), keeps.starts, grows, keeps.copies, on, issued,
          on', issued'⟩
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued', lining.step lined',
        stays body (started.trans counter) batch marked
          ((congrArg (fun t => t.val) M.timers).trans timeless)
          (stores (run.still trace) M.net (.of_hosts M.hosts (HostArm.switches_kept (.inr ⟨_, _, M.new⟩)) M.calm) (.of M.net M.spray) real'.store T.same grows
            (fun p waits => body.old p (.inl (List.mem_append_left _ waits)))
            (fun m _ p => .inl (M.records m p)) (fun p => .inl (congrFun T.content p)) alive) moves⟩
      · intro r inside
        rw [M.new] at inside
        rcases List.mem_or_eq_of_mem_set inside with old' | rfl
        · exact fine r old'
        · exact good'
      · exact sound.step wf.1 ids mem live.1 owner wire.wire keeps
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨clock', behind', body.later⟩
  cases T with
  | idle _ _ nothing after same none' =>
    obtain ⟨seq, seqEq⟩ : ∃ seq : U64, seq.val = R.cursor := by
      obtain ⟨s, rfl⟩ := row_of M.old
      exact ⟨s.next_origin_seq, rfl⟩
    refine finish (seq := seq) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      (seqEq.trans start) ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun c inside => absurd inside List.not_mem_nil
    · rw [show (switchPort (pathsOf fix.chosen) policy other).pick mid.kind p.rest a R.queue p.waiting = none from nothing]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · rw [tables, after]
      simp only [decode, idleFrame, spent, p, bits, busyR, Option.toList_none]
    · rw [after, seqEq]; rfl
    · rw [after]; exact suits
    · change Clock p.rest (R.queue ++ []) (p.waiting ++ p.serving)
      have serving : p.serving = [] := by simp only [p, decode, busyR]; rfl
      rw [serving, List.append_nil, List.append_nil]; exact clock
    · exact behind
    · exact lined
    · intro i v _ _ _ _ _ none
      simp [idleFrame, servicePair] at none
  | @serve i payload e link target arrival departure cursor last way _ _ picks at'' after stored named
      store table source choice path arrives departs started' send =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, cursor, 0,
      bits.contains payload.val⟩
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    obtain ⟨_, _, _, count, grown⟩ := sent_result sent
    have entry : (storage fix.sent hosts).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨agrees, lane, chose⟩ := known at'' stored named
    have wireless : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain rfl := chose choice
    obtain ⟨egress, linked, onward⟩ := way_link path
    rw [onNet] at linked onward
    obtain ⟨peer, forwards, channel⟩ := wired.onward agrees onward (by
      rw [here]
      exact ⟨_, run.known trace _ _ (by
        change (packets x payload.val).map _ = _
        rw [stored]; rfl)⟩) (by rw [here]; exact lane)
    have ours : link.source = a.target := by rw [source]; exact UScalar.eq_of_val_eq owner'
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := by have := agrees.size; rw [here] at this; exact this
        lane := lane, path := channel }
    have seenAt : p.waiting[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((storage fix.sent hosts).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, at'']; simp [entry]
    -- The run fixes the bit that the packet keeps until it completes.
    have bitsR : bits = R.queue.filter fun i => ((storage fix.sent hosts).table x i).any Resident.marked := by
      simp only [bits, decode, busyR, Option.toList_none, List.filter_nil, List.append_nil]
    have bitS : ((storage fix.sent hosts).table shown payload.val).any Resident.marked =
        bits.contains payload.val := by
      rw [tables, bitsR, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      exact ⟨fun bit => ⟨List.mem_of_getElem? at'', bit⟩, And.right⟩
    have markS : (reads SPRAY net fits payloads).mark shown payload.val = bits.contains payload.val := by
      rw [← bitS]
      change (packets shown payload.val).any _ = ((packets shown payload.val).map resident).any _
      cases packets shown payload.val <;> rfl
    have sentS : fix.sent .switch n.state_slot.val payload.val = bits.contains payload.val := by
      rw [← markS]
      exact sends { v.done departure with marked := v.marked }.event (by rw [grown]; simp) rfl
        owner.symm (by rw [input]; exact List.mem_of_getElem? at'')
    have leaves : Leaves (k := mid.kind) image (switchPort (pathsOf fix.chosen) policy other) a cursor p R.queue bits i v
        departure arrival nxt :=
      { parent := rfl, first := rfl, hop := rfl, at' := at''
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, seenAt, rfl,
          (way_congr rfl rfl).trans path⟩
        marked := rfl, sent := ⟨_, _, wireless ▸ sent⟩, routed := routed }
    have cursorN : N.cursor = cursor.val + 2 := by rw [after]; exact count
    have restN : N.rest = policy.start p.rest p.waiting i a := by rw [after]; rfl
    refine finish (seq := cursor) (rows := servicePair v departure arrival nxt)
      (r := (serveFrame image mid p (started p (policy.start p.rest p.waiting i a) i cursor.val)
        R.queue bits i v departure arrival nxt).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      (started'.symm.trans start) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show (switchPort (pathsOf fix.chosen) policy other).pick mid.kind p.rest a R.queue p.waiting = some i from picks]
      exact ⟨v, departure, arrival, nxt, leaves, rfl, rfl⟩
    · rw [grown, empty]; rfl
    · have ownKeys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧
          before.nextOriginSeq id ≤ e.key.origin_seq.val := by
        have inc := (sent_result sent).2.2.1
        have low : before.nextOriginSeq id = cursor.val := by rw [← counter, ← start, started']
        intro e inside
        rw [grown, empty, List.nil_append] at inside
        rw [low]
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨owner.symm, Nat.le_refl _⟩
        · obtain rfl := List.mem_singleton.mp inside
          exact ⟨owner.symm, by change cursor.val ≤ nxt.val; rw [inc]; exact Nat.le_add_right _ _⟩
      have said := told ownKeys
      intro row inside
      rcases List.mem_cons.mp inside with rfl | inside
      · refine (said _ (by rw [grown]; simp)).trans ?_
        exact markS
      · obtain rfl := List.mem_singleton.mp inside
        refine (said _ (by rw [grown]; simp)).trans ?_
        exact markS
    · rw [tables]
      have marksN : (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) N).marked =
          remark bits payload.val := by
        rw [after]
        simp only [decode, Option.toList_some]
        rw [sentS, bitsR, ← remarked at'' unique, List.filter_append]
        congr 1
        rw [← bitsR, ← bitS, tables]
        rfl
      have privateN : (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) N).privateState =
          started p (policy.start p.rest p.waiting i a) i cursor.val := by
        simp only [decode, restN, cursorN, started]
        rw [after]
        simp only [p, decode, List.eraseIdx_map, Option.toList_some, List.map_cons, List.map_nil,
          List.getElem?_map, at'', Option.map_some]
      refine RoleState.mk.injEq .. |>.mpr ⟨privateN, ?_, ?_, marksN⟩
      · change N.queue = R.queue.eraseIdx i
        rw [after]
      · change N.busy.toList = _
        rw [after]; rfl
    · exact cursorN
    · rw [restN]; exact starts.keeps suits
    · change Clock (policy.start p.rest p.waiting i a) (R.queue.eraseIdx i ++ [payload.val])
        (p.waiting.eraseIdx i ++ p.waiting[i]?.toList)
      rw [seenAt]
      exact clock_served clock (starts.clock suits) at'' seenAt
    · change ∀ wfq, wfqOf (policy.start p.rest p.waiting i a) = some wfq → _
      exact fun wfq which => behind wfq ((starts.clock suits).symm.trans which)
    · change Lines (policy.start p.rest p.waiting i a) (cursor.val + 2) (p.waiting.eraseIdx i)
      rw [← count]
      exact starts.lines suits lined clock.named picks (by
        rw [started', count]; exact Nat.le_add_right _ _)
    · intro i v' _ _ _ _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        have := congrArg (fun l => (l[1]?).map fun c => (c.payload, c.target)) same'
        simp only [serveFrame, servicePair, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at this
        obtain ⟨one, two⟩ := Prod.mk.inj this
        exact ⟨(UScalar.eq_of_val_eq one).symm, (UScalar.eq_of_val_eq two).symm⟩
      rw [eq.1, eq.2]
      have forwards : Next course e.descriptor.id.val link.source.val target.val := forwards
      rw [here, ours] at forwards
      exact (show mid.id = a.target.val from owner) ▸ forwards
    · intro c inside _
      have eq : c.payload = payload.val := by
        have inside : c ∈ (servicePair v departure arrival nxt).map Recorded.wire := inside
        simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl <;> rfl
      rw [eq, SwitchArm.content_kept stored table]
      exact SwitchArm.content_waits real (k := .switch) (R := R) (List.mem_of_getElem? M.old) (List.mem_of_getElem? at'') stored

end DispatchProof.SwitchReady
