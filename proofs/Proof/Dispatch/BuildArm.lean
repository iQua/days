import Proof.Dispatch.BuildResides
import Proof.Dispatch.HostJoin

/-! # A host builds a packet and sends it, on the shipped state

`Launch` says in rows what one call does to the run: the sender's host has a new private rest
and a new cursor, and one new packet is in the shared table and in service. `Launch.shown` draws every
consequence for the body `Builds`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

variable {sentBits : SentBits}

/-- **What a call that builds a packet and sends it does to the run.** The host at `place` has row
    `R` before and `N` after. Its queue stays. -/
structure Launch (sentBits : SentBits) (x y : Rust) (place : Nat) (R N : Row Kept) (d : Draft Kept) (seq now : U64) :
    Prop where
  old : ((hostStorage sentBits).rows x .host)[place]? = some R
  own : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set place N
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  free : R.busy = none
  same : N = { R with busy := some d.packet.id.val, sent := sentBits .host place d.packet.id.val, wake := false
                      cursor := seq.val + d.ops.length + 2, rest := d.rest }
  start : R.cursor = seq.val
  whole : y.local_node = x.local_node
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  net : y.image = x.image
  /-- The packet is new. It is sourced now, it has no mark, and its transmission has begun. -/
  absent : packets x d.packet.id.val = none
  enter : ∃ e, packets y d.packet.id.val = some e ∧ e.descriptor = d.packet ∧ e.sourceTime = some now.val ∧
    e.resident.terminal = false ∧ e.resident.transmitters = 1
  plain : d.packet.ecn_marked = false
  /-- It has its full length, and no stored packet has another length to remember. -/
  intact : kindOf d.packet.kind ≠ .roceTrimmed
  lengths : saved y.packets = saved x.packets
  kept : ∀ p, p ≠ d.packet.id.val → packets y p = packets x p

variable {x y : Rust} {R N : Row Kept} {D : Draft Kept} {seq now : U64}
  {image : SimulationImage (family (Role Kept))} {before : MachineState (family (Role Kept))} {id place : Nat}

theorem Launch.table (L : Launch sentBits x y place R N D seq now) {p : Nat} (other : p ≠ D.packet.id.val) :
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p := by
  change (packets y p).map _ = (packets x p).map _
  rw [L.kept p other]

/-- **The new packet as the model sees it.** -/
theorem Launch.shows (L : Launch sentBits x y place R N D seq now) :
    ((hostStorage sentBits).table y D.packet.id.val).map Resident.seen = some (some now.val, D.packet) := by
  obtain ⟨e, stored, eq, time, _⟩ := L.enter
  change ((packets y _).map resident).map _ = _
  rw [stored]
  simp only [Option.map_some, resident, Resident.seen, eq, time, ← L.plain]

/-- **The records of the call** are those of a result `t` that records the new packet and starts it without a mark. -/
theorem Launch.reports (L : Launch sentBits x y place R N D seq now) {n : NodeDescriptor} {e : DaysExecutor.Event}
    {t : TransitionResult (family (Role Kept)) n.kind} (reports : Reports x before) (wf : MachineWellFormed image before)
    (booked : Ledger.Booked kindOf before.observedPackets [.sourced D.packet] t.notes)
    (wrote : Completion.Wrote [.sourced D.packet] x y)
    (unused : ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ D.packet.id.val)
    (alone : ∀ q ∈ t.observedPackets, q.id = D.packet.id.val)
    (starts : ∀ c ∈ t.children, c.kind = .txComplete → c.payload = D.packet.id.val ∧ c.ecnMarked = false) :
    Reports y (materializeScalarResult image n e t before) := by
  obtain ⟨e0, stored, eq, _⟩ := L.enter
  refine reports.step wf booked wrote (fun p e' now => ?_) fun c mem is e' now => ?_
  · by_cases new : p = D.packet.id.val
    · subst new
      obtain rfl := Option.some.inj (stored.symm.trans now)
      have bare : e0.descriptor.ecn_marked = false := by rw [eq]; exact L.plain
      exact .inr (.inr ⟨fun h => absurd h (by simp [bare]), .inr ⟨bare, unused⟩⟩)
    · rw [L.kept p new] at now
      exact .inr (.inr ⟨fun _ q mem is => new (is.symm.trans (alone q mem)), .inl ⟨e', now, rfl⟩⟩)
  · obtain ⟨same, plain⟩ := starts c mem is
    rw [same, stored] at now
    obtain rfl := Option.some.inj now
    rw [eq, plain]; exact L.plain

/-- **From `Launch` to D1g's interface**, for the body `Builds`. A protocol adds its own step `does`, what its packet
    is, and what it adds to the run's record. -/
theorem Launch.shown {A Y : Type} {d : Driver A Rust Y} {drafts : Drafts (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {a : Raw} {children blank between : Children} {timers : List Recorded} {front due dest next last : U64}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {source : Nat → Option CutSource}
    (L : Launch sentBits x y place R N D seq a.key.time_ns) (filled : Filled sentBits image x)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (call : CutCall image course source before ⟨id, .host, place⟩ (project marks a) (children.val.map (project marks))
      (IsHeader x) (IsHeader y) fun p => (reads (H := Kept) SPRAY net fits payloads).identity x p ≠ none ∨
        ¬Below image (counters payloads) before p)
    (quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival → marks e = false)
    (told : (∀ e ∈ children.val, e.key.origin_node.val = id ∧ before.nextOriginSeq id ≤ e.key.origin_seq.val) →
      ∀ e ∈ children.val, marks e = (reads (H := Kept) SPRAY net fits payloads).bit y e)
    (sends : ∀ e ∈ children.val, e.kind = .TxComplete → e.target.val = id →
      e.payload.val ∈ (before.localState ⟨id, .host, place⟩).serviceQueue ∨
        ¬Below image (counters payloads) before e.payload.val →
      sentBits .host place e.payload.val = (reads (H := Kept) SPRAY net fits payloads).mark y e.payload.val)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val) (ready : a.kind = .TxReady)
    (empty : blank.val = []) (batch : Batch a seq blank timers front between)
    (wires : timers.map Recorded.wire = emits a seq.val D.ops)
    (sent : Sent (D.service a front) between due dest next last children)
    (local' : ∀ t ∈ timers, t.event.target = a.target ∧ t.marked = false ∧
      (t.event.kind = .PacingTimer ∧ (image.packetIdentity t.event.payload.val).kind = .rocePacingTimer ∨
        t.event.kind = .RetransmissionTimeout))
    (does : drafts .host (before.localState ⟨id, .host, place⟩) a D)
    (counted : D.packet.id.val % image.nodes.length = id ∧ R.rest.payloads ≤ D.packet.id.val / image.nodes.length ∧
      D.packet.id.val / image.nodes.length < D.rest.payloads) (grows : R.rest.payloads ≤ D.rest.payloads)
    (routed : Routed image (D.service a front)) (onward : After course D.packet.id.val id D.target.val)
    {req : Option scalar.SupersededTimer}
    (superseded : y.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (request : Request req (project marks a) D.retired)
    (timing :
      let mid : NodeDescriptor := ⟨id, .host, place⟩
      let input := before.localState mid
      let result := built image (n := mid) a seq.val input.privateState R.queue input.marked D
        (servicePair (D.service a front) due dest next)
      TimerUpdateValid image mid (project marks a) input result before.pending)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x) (paths : PreservesPaths x y)
    (noted : ∀ p, Noted y p → Noted x p ∨ p = D.packet.id.val)
    (renewed : Renewed R.rest D.rest) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts) (ledger : y.tcp_sent_segments = x.tcp_sent_segments)
    (segments : Segments net y.tcp_sent_segments) (fit : fits (factsOf D.packet))
    (known : (factsOf D.packet).travels ∧ chosenPath SPRAY y D.packet.id.val ≠ none)
    (records : ∀ m p, HostArm.held y m p = HostArm.held x m p)
    (next' : ∀ {seq rows req r}, Builds image drafts .HostTxReady ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before))
    (mode : (reads (H := Kept) SPRAY net fits payloads).mode) (drives : SwitchArm.Drives SPRAY x y a.payload [D.packet])
    (hosted : ∀ n ∈ net.nodes.val, n.id.val = id → n.kind = .Host)
    (identity : image.packetIdentity D.packet.id.val = copyOf D.packet.id.val D.packet)
    (identified : Trace.descriptor kindOf D.packet = recordOf image D.packet.id.val false)
    (reports : ∀ {t : TransitionResult (family (Role Kept)) .host},
      t.notes = Ledger.notes kindOf [.sourced D.packet] → (∀ q ∈ t.observedPackets, q.id = D.packet.id.val) →
      (∀ c ∈ t.children, c.kind = .txComplete → c.payload = D.packet.id.val ∧ c.ecnMarked = false) →
      (∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ D.packet.id.val) → Reports x before →
      Reports y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) t before)) :
    ∃ seq rows req r, Shown buf image (Builds image drafts) marks before x y ⟨id, .host, place⟩ .HostTxReady a children
      seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, lining, _⟩ := sync.valid
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  obtain rfl : blank = noChildren := alloc.vec.Vec.ext _ _ empty
  have read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := read mid mem
    change ((hostStorage sentBits).rows x .host)[place]?.map _ = _ at this
    rw [L.old] at this
    exact (Option.some.inj this).symm
  have silent : marks a = false := quiet a (by simp [ready]) (by simp [ready]) (by simp [ready])
  have phase : a.key.phase.val = 2 :=
    (sound.phases _ live.1).trans (by change eventPhase (kind a.kind) = 2; rw [ready]; rfl)
  have clean := lining.2.ready sound live (show (project marks a).kind = .txReady by change kind a.kind = _; rw [ready]; rfl)
  have start' : R.rest.payloads = counters payloads (before.localState mid) := by rw [here]; rfl
  have fresh : ¬Below image (counters payloads) before D.packet.id.val := fun below =>
    Nat.not_lt.mpr (le_of_eq_of_le start'.symm counted.2.1) (below mid mem counted.1.symm)
  have unused := issued.fresh fresh
  have nowhere : ∀ (k : NodeKind) (i : Nat) (r : Row (Role Kept k)),
      ((hostStorage sentBits).rows x k)[i]? = some r → D.packet.id.val ∉ r.wire := by
    intro k i r at' inside
    obtain ⟨m, declared, _, _, _, wires'⟩ := filled.at_node owned read at'
    exact unused.1 m declared ((wires' _).mp inside)
  have waits : D.packet.id.val ∉ R.queue := fun mem' => nowhere .host place R L.old (List.mem_append_left _ mem')
  let p := (before.localState mid).privateState
  let bits := (before.localState mid).marked
  let pair := servicePair (D.service a front) due dest next
  let result := built image (n := mid) a seq.val p R.queue bits D pair
  have readEq : before.localState mid = ⟨p, R.queue, [], bits⟩ := by
    simp only [p, bits, here, decode, L.free, Option.toList_none]
  obtain ⟨e0, stored, eq, time, alive, one⟩ := L.enter
  have notHeader : ¬IsHeader y D.packet.id.val := by
    rintro ⟨e', now, marked⟩
    obtain rfl := Option.some.inj (stored.symm.trans now)
    rw [eq] at marked; exact L.intact marked
  obtain ⟨before0, after0, grown0⟩ := batch_result batch
  obtain ⟨_, _, step, count, grown1⟩ := sent_result sent
  have grown : children.val = (timers ++ pair).map Recorded.event := by
    rw [List.map_append, show children.val = _ from grown1, grown0]; rfl
  have counts : timers.length = D.ops.length ∧ front.val = seq.val + D.ops.length := by
    have same := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at same
    exact ⟨same, same ▸ after0⟩
  have length := counts.1
  have start : seq.val = cursorAt (hostStorage sentBits) image x id := by
    refine Eq.trans ?_ (cursorAt_declared (S := hostStorage sentBits) ids range mem).symm
    have at3 := L.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, L.start]
  have first : seq.val = before.nextOriginSeq id := start.trans (congrFun sync.cursor id)
  have markY : (reads (H := Kept) SPRAY net fits payloads).mark y D.packet.id.val = false := by
    change (packets y _).any _ = false
    rw [stored, Option.any_some, eq]; exact L.plain
  have keys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧ before.nextOriginSeq id ≤ e.key.origin_seq.val := by
    intro e inside
    rw [grown, List.map_append] at inside
    rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      obtain ⟨node, low, _⟩ := keyed timers seq.val before0 row there
      exact ⟨node.trans owner.symm, first ▸ low⟩
    · have low := counts.2
      simp only [pair, servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · refine ⟨owner.symm, ?_⟩
        change _ ≤ front.val; omega
      · refine ⟨owner.symm, ?_⟩
        change _ ≤ next.val
        have : next.val = front.val + 1 := step
        omega
  have marked' : ∀ row ∈ timers ++ pair, marks row.event = row.marked := by
    intro row inside
    rcases List.mem_append.mp inside with there | there
    · obtain ⟨_, plain, how⟩ := local' row there
      rw [plain]
      rcases how with ⟨k, _⟩ | k <;> exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · refine (told keys row.event (grown ▸ List.mem_map_of_mem inside)).trans ?_
      simp only [pair, servicePair, List.mem_cons, List.not_mem_nil, or_false] at there
      rcases there with rfl | rfl <;> exact markY
  have position : BuildOrder image mid a D.packet.id.val (children.val.map (project marks)) := by
    have now : project marks a = wire a false := by rw [project, silent]
    exact .of_call (now ▸ call) ids mem rfl ready (.inr fresh)
      (fun ⟨_, now, _⟩ => by rw [L.absent] at now; cases now) notHeader
  have batch' : children.val.map (project marks) = result.children := by
    rw [grown, List.map_map, List.map_congr_left (g := Recorded.wire) fun row inside => by
      change wire row.event (marks row.event) = _
      rw [marked' row inside]; rfl, List.map_append, wires]; rfl
  have body : Built image drafts .HostTxReady mid a (marks a) (before.localState mid) seq (timers ++ pair) req result
      p R.queue bits R.rest.payloads D.rest.payloads D timers front due dest next :=
    { member := mem, owner := owner, host := rfl, ready := ready, branch := rfl, phase := phase, plain := silent, timer := ⟨request, timing.1⟩
      read := readEq
      once := by
        have := sound.copies mid mem
        rw [readEq] at this; exact (List.nodup_append.mp this).1
      valid := sound.marks mid mem, does := does, flow := (congrArg PacketDescriptor.flow identified).symm, new := waits, counted := counted, grows := grows, local' := local'
      wires := wires, sent := ⟨between, last, children, batch, sent⟩, routed := routed, rows' := rfl, position := batch' ▸ position, result := rfl }
  have whole : Builds image drafts .HostTxReady mid a (marks a) (before.localState mid) seq (timers ++ pair) req result :=
    ⟨p, R.queue, bits, _, _, D, timers, front, due, dest, next, body⟩
  have stop : D.rest.payloads = counters payloads result.nextState := rfl
  have moves := body.moves issued on distinct wf.1 ids live.1 start' stop onward
  have keeps := body.keeps on distinct unused moves.travels
  have sentN : sentBits .host place D.packet.id.val = false := by
    rw [← markY]
    exact sends ({ (D.service a front).done due with marked := false } : Recorded).event
      (by rw [grown]; simp [pair, servicePair, Draft.service]) rfl owner.symm (.inr fresh)
  have wrote : Model.Wrote (hostStorage sentBits) x y mid N :=
    { own := L.own
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact L.switches
      others := fun k i r at' _ => .of (fun q inside => L.table fun is => nowhere k i r at' (is ▸ inside))
        fun q busy => serving_kept (congrFun L.lengths q) (L.table fun is => nowhere k i r at' (is ▸ List.mem_append_right _ busy)) }
  have queueN : N.queue = R.queue := by rw [L.same]
  have busyN : N.busy = some D.packet.id.val := by rw [L.same]
  have leftover : ∀ q ∈ R.queue, (hostStorage sentBits).table y q = (hostStorage sentBits).table x q :=
    fun q inside => L.table fun is => waits (is ▸ inside)
  have written : decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table y) N = result.nextState := by
    have front' : R.queue.filter (fun q => ((hostStorage sentBits).table y q).any Resident.marked) = bits := by
      rw [List.filter_congr fun q inside => by rw [leftover q inside]]
      simp only [bits, here, decode, L.free, Option.toList_none, List.filter_nil, List.append_nil]
    have shown' : (R.queue.map fun q => ((hostStorage sentBits).table y q).map Resident.seen) = p.waiting := by
      rw [List.map_congr_left fun q inside => by rw [leftover q inside]]
      simp only [p, here, decode]
    have left' : R.departed = p.departed := by simp only [p, here, decode]
    rw [L.same]
    have active : ((hostStorage sentBits).table y).serving D.packet.id.val = some (some a.key.time_ns.val, D.packet) :=
      (serving_clear _ _ _ ((congrFun L.lengths _).trans (clean _))).trans L.shows
    simp only [decode, Option.toList_some, List.map_cons, List.map_nil, active, front', shown', left', sentN,
      List.filter_cons, List.filter_nil, Bool.false_eq_true, ite_false, List.append_nil]
    rfl
  have real' : Real (hostStorage sentBits) y := by
    have count := fun q => countP_replaced (P := fun r : Row (Role Kept .host) => decide (r.busy = some q)) (b := N) L.old
    simp only [L.free, busyN, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero, decide_eq_true_eq,
      Option.some.injEq] at count
    refine ⟨L.whole.trans real.whole, L.single, L.store, fun q e now => ?_, fun q e now gone k r inside => ?_, fun q e now gone => ?_⟩
    · have more := count q
      by_cases new : q = D.packet.id.val
      · subst new
        have none : ∀ k, ((hostStorage sentBits).rows x k).countP (fun r => decide (r.busy = some D.packet.id.val)) = 0 := by
          intro k
          rw [List.countP_eq_zero]
          intro r inside busy
          obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
          exact nowhere k i r at' (List.mem_append_right _ (by simpa using busy))
        have h := none .host
        have s := none .switch
        rw [stored] at now
        obtain rfl := Option.some.inj now
        simp only [serving, L.own, L.switches, one] at more h s ⊢
        simp only [ite_true] at more
        omega
      · rw [L.kept q new] at now
        have old := real.counted q e now
        rw [ite_eq_right (Ne.symm new)] at more
        simp only [serving, L.own, L.switches] at more old ⊢
        omega
    · have old : q ≠ D.packet.id.val := by
        rintro rfl
        rw [stored] at now
        obtain rfl := Option.some.inj now
        rw [alive] at gone; cases gone
      rw [L.kept q old] at now
      cases k with
      | switch => exact real.idle q e now gone .switch r (L.switches ▸ inside)
      | host =>
        rw [L.own] at inside
        rcases List.mem_or_eq_of_mem_set inside with old' | rfl
        · exact real.idle q e now gone .host r old'
        · rw [queueN]; exact real.idle q e now gone .host R (List.mem_of_getElem? L.old)
    · have old : q ≠ D.packet.id.val := by
        rintro rfl
        rw [stored] at now
        obtain rfl := Option.some.inj now
        rw [alive] at gone; cases gone
      rw [L.kept q old] at now
      exact real.leaves q e now gone
  have same : ∀ q, q ≠ D.packet.id.val → content y q = content x q := fun q other => by
    unfold content; rw [L.kept q other]
  have ident : (reads (H := Kept) SPRAY net fits payloads).identity y D.packet.id.val = some (factsOf D.packet) := by
    change (packets y _).map _ = _
    rw [stored, Option.map_some, eq, Facts.intact (show (factsOf D.packet).kind ≠ .roceTrimmed from L.intact)]
  have direct : Direct image (reads SPRAY net fits payloads) y before result D.packet.id.val :=
    ⟨by rw [body.goes.2.2.1]; exact List.mem_singleton.mpr rfl, unused, ⟨_, ident, known.1⟩, known.2⟩
  have low : (reads (H := Kept) SPRAY net fits payloads).counter (before.localState mid) = R.rest.payloads := start'.symm
  have kept : ∀ q t, (reads (H := Kept) SPRAY net fits payloads).identity y q = some t →
      (reads (H := Kept) SPRAY net fits payloads).identity x q = some t ∨ q % image.nodes.length = mid.id ∧
        counters payloads (before.localState mid) ≤ q / image.nodes.length ∧
          q / image.nodes.length < counters payloads result.nextState ∧ fits t := by
    intro q t held'
    by_cases new : q = D.packet.id.val
    · subst new
      obtain rfl := Option.some.inj (ident.symm.trans held')
      exact .inr ⟨counted.1, start' ▸ counted.2.1, stop ▸ counted.2.2, fit⟩
    · refine .inl (Eq.trans ?_ held')
      change (packets x q).map _ = (packets y q).map _
      rw [L.kept q new]
  have arrives := fun {c} => body.arrives (c := c)
  have copies : SavedCopies image y (materializeScalarResult image mid (project marks a) result before) := by
    refine lining.2.launched (q := D.packet.id.val) wf.1 sound live (by change kind a.kind = _; rw [ready]; rfl) L.lengths L.kept ?_
      position.host (unissued_free wf sound issued fresh) fun c inside done => ?_
    · intro e' now
      obtain rfl := Option.some.inj (stored.symm.trans now)
      rw [eq]
      exact ⟨L.intact, identity⟩
    · rcases body.child inside with ⟨_, _, _, _, _, ⟨k, _⟩ | k⟩ | rfl | rfl
      · rw [done] at k; cases k
      · rw [done] at k; cases k
      · exact ⟨owner.symm, rfl⟩
      · cases done
  have stores : Stores image (reads SPRAY net fits payloads) x y before mid (project marks a) result :=
    { grows := by rw [low]; exact grows
      kept := kept
      still := still.set (bits := sentBits) L.net paths.toAddsPaths L.old L.own (by rw [L.same]; exact renewed)
        (by rw [L.same]; exact grows) flag form (switches_kept (bits := sentBits) (hosts := hosts sentBits) (.inl L.switches)) segments
      chosen := fun q w chose there => by
        obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp there
        obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
        by_cases new : q = D.packet.id.val
        · change chosenPath SPRAY x q = _ at chose
          simp [chosenPath, new, L.absent] at chose
        · have was := L.kept q new ▸ now
          exact chosen_stays L.net still.choosing paths L.store was now (.refl _) chose
      noted := fun q now => (noted q now).imp_right fun is => .inr (by rw [is]; exact direct)
      spent := spent_kept paths.toAddsPaths still.choosing
      queued := fun q inside => .inl (body.goes.1 ▸ inside)
      records := fun m _ q => .inl (records m q)
      content := fun q => by
        by_cases new : q = D.packet.id.val
        · exact .inr (.inr (.inr (.inl (new ▸ fresh))))
        · exact .inl (same q new)
      sends := fun c inside came => by
        rw [arrives inside came]
        exact content_alive stored alive
      carries := fun c inside books => by
        rcases body.child inside with ⟨_, _, _, _, _, ⟨_, token⟩ | k⟩ | rfl | rfl
        · exact absurd books.2 (not_deferred token)
        · exact absurd (k.symm.trans books.1) (by simp)
        · cases books.1
        · cases books.1
      flies := fun c inside is => .inr (by rw [arrives inside (.inl is)]; exact direct)
      unchanged := fun q ⟨v, was, kind⟩ _ => by
        by_cases new : q = D.packet.id.val
        · rw [new, L.absent] at was; cases was
        · exact ⟨v, (L.kept q new).trans was, kind⟩
      shortened := fun q ⟨v, now, kind⟩ => by
        by_cases new : q = D.packet.id.val
        · exact absurd ⟨v, new ▸ now, kind⟩ notHeader
        · exact .inl ⟨v, (L.kept q new).symm.trans now, kind⟩
      portUse := fun sw => by cases sw
      resides := body.resides same (logs_kept (r := result) (SPRAY := SPRAY) (net := net) (fits := fits) mem ledger kept) }
  have requests : (hostStorage sentBits).timers y = req.toList := by
    change y.superseded_timers.val = _
    rw [superseded, show x.superseded_timers.val = [] from sync.valid.1, List.nil_append]
  refine ⟨seq, timers ++ pair, req, result, ⟨whole, start, grown, marked', ?_, ?_, ?_, ?_, fun sees => ?_, ?_⟩⟩
  · rw [held]
    exact superseded
  · change Model.arena (hostStorage sentBits) y = _
    rw [wrote.arena, written]; rfl
  · refine wrote.cursor owned ids range mem ?_
    rw [L.same, List.length_append, length]; rfl
  · rw [rest']
    refine ⟨wrote.range range, real', ?_, ?_, moves.course, ?_, moves.issued, ⟨lining.1.step trivial, copies⟩,
      next' whole first grown marked' requests stores moves⟩
    · intro r inside; exact fine r (L.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (whole.effects before timing).wire keeps
    · exact ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, body.later⟩
  · refine reports ?_ (fun q inside => ?_) (fun c inside is => ?_) (unissued_free wf sound issued fresh) sees
    · change _ = Ledger.notes kindOf ([D.packet].map .sourced)
      rw [notes_sourced, List.map_cons, List.map_nil, identified]; rfl
    · obtain rfl := List.mem_singleton.mp (show q ∈ [recordOf image D.packet.id.val false] from inside)
      rfl
    · rcases body.child inside with ⟨_, _, _, _, _, ⟨k, _⟩ | k⟩ | rfl | rfl
      · rw [is] at k; cases k
      · rw [is] at k; cases k
      · exact ⟨rfl, rfl⟩
      · cases is
  · change SwitchArm.Drew x y _ [recordOf image D.packet.id.val false]
    rw [← identified]
    refine drives.drew (front := []) rfl (fun live' => mode (still.sprays ▸ live')) nofun (fun is => ?_)
      fun _ => by rw [still.image]; exact atSwitch_host fun n inside eq => hosted n inside (eq.trans owner.symm)
    have k : (project marks a).kind = .txReady := by change kind a.kind = _; rw [ready]; rfl
    rcases is with is | is <;> rw [k] at is <;> cases is

end DispatchProof.HostArm
