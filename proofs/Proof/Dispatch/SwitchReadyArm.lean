import Proof.Dispatch.ReadyFacts
import Proof.Dispatch.ServiceIngress

/-! # The arm `switch_tx_ready` at D1g's interface

`ready_handles` holds for any discipline and any queue position. A row
supplies the effect of the call (`ReadyAt`) and `Starts`. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf pathVia via_link decodes Paths Known Wired Listed pathsOf service_sent remarked kindOf senders)
open scoped HostArm

variable {sentBits : SentBits} {HPCC SPRAY TRIM : Bool} {policy : Policy} {x y : Rust}
  {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
  {slot : Nat} {R N : Row Kept}

variable {image : SimulationImage (family (Role H))}

/-- **The arm `switch_tx_ready`** for any row that supplies its effect. -/
theorem ready_handles {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage}
    {other : Port (Role H)}
    {good : Kept → Prop} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : SwitchArm.Facts → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {call' : Rust → RustTime.image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxReady call')
    (took : ∀ {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
      {before out : alloc.vec.Vec event.Event}, Real (hostStorage fix.sent) x → HostArm.Still net x →
      Good fix.sent (HostArm.hosts fix.sent) good x →
      (∃ s, reached x s) → node.id = parent.target → node.kind = .Switch →
      (⟨parent.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes →
      Selected x node parent (fix.slot parent) → LanesAt fix.sent SPRAY (pathsOf fix.chosen) x node parent →
      (∀ r, ((hostStorage fix.sent).rows x .switch)[node.state_slot.val]? = some r →
        ReadyInput fix.sent SPRAY TRIM good (pathsOf fix.chosen) x parent r) → AheadAt fix.sent SPRAY x node →
      call' x node parent before = ok (.Ok (), y, out) →
      ∃ U V w R N, ReadyAt fix.sent HPCC SPRAY TRIM (policy.atRow U (fix.slot parent)) x y node parent before out
        node.state_slot.val (fix.slot parent) U V w R N ∧
        ConfirmedAt (pathsOf fix.chosen) (policy.atRow U (fix.slot parent)) HPCC x U (fix.slot parent) R parent)
    (starts : Starts (counting HPCC policy) good)
    (stable : ∀ k u v, good k → good { k with arrived := u, dropped := v })
    (frames : Frames image net course fits policy good)
    (tuned : Tuned image net TRIM)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (portOf HPCC TRIM fix policy other)) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)) :
    HandlesAt buf image (Serves image (portOf HPCC TRIM fix policy other)) fix.marks .SwitchTxReady := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (hostStorage fix.sent).timers x shown before n .SwitchTxReady a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have point := run.cuts here call'
  have told := run.marked here call'
  have sends := run.sent here call'
  have given := run.hands here call'
  have made := run.made here call'
  have begun := fun {seq rows req r} => run.begun (seq := seq) (rows := rows) (req := req) (r := r) here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨timeless, range, real, fine, sound, on, ticking, issued, lines', trace⟩ := sync.valid
  obtain ⟨lining, copied⟩ := lines'
  have shape : handler .SwitchTxReady = (.switch, .txReady) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxReady := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have isSwitch : n.kind = .Switch := by
    cases k : n.kind with
    | Switch => rfl
    | Host => simp only [descriptor, k] at kindN; cases kindN
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  have selected : Selected x n a (fix.slot a) := by
    intro s i got
    have read : fix.slot a = portRead SPRAY net x a := (Prod.mk.inj (run.observe trace call')).2
    exact read.trans (portRead_ready ids tuned.nodes mem (UScalar.eq_of_val_eq owner') timeless kindA got)
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  let mid : NodeDescriptor := ⟨id, .switch, n.state_slot.val⟩
  rw [slotted] at read
  have named' : ∀ p e, packets x p = some e → image.packetIdentity p =
      let t := (factsOf e.descriptor).original net
      ⟨p, t.flow.val, t.size.val, t.kind⟩ := fun p e held => listed.packet (run.known trace _ _ (by
    change (packets x p).map _ = _
    rw [held]; rfl))
  -- The values that the run fixed for a packet that waits here.
  have known : ∀ {r}, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r →
      ∀ {i : Nat} {payload : event.PayloadId} {e}, r.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      HostArm.Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v →
          Trip.Matches (Trip.Shares net) (.outgoing id) v (pathsOf fix.chosen e.descriptor.id) := by
    intro r at3 i payload e waits stored named
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have identity : fix.identity payload.val = some ((factsOf e.descriptor).original net) :=
      run.known trace _ _ (by
        change (packets x payload.val).map _ = _
        rw [stored]; rfl)
    obtain ⟨⟨t, is, travels⟩, path⟩ := run.waits trace mid mem _ waiting
    obtain rfl := Option.some.inj (identity.symm.trans is)
    obtain ⟨w, u, now, fixed, agree⟩ := path (by
      change (packets x payload.val).map _ ≠ none
      rw [stored]; simp)
    refine ⟨listed.copy (net := net) (by rw [named]; exact identity) fun marked => ?_,
      by rw [listed.packet identity]; exact travels, fun decoded => ?_⟩
    · have some' := (point.state.active _ ⟨e, stored, marked⟩).1
      cases setting : image.trimming with
      | none => exact absurd (by simp [SimulationImage.cut, setting]) some'
      | some t => exact ⟨t, rfl, by rw [named]; exact copied.header _ e stored marked t setting⟩
    rw [chosen_decodes stored now decoded, named]
    simp only [pathsOf, fixed, Option.join_some]
    exact agree
  have still0 := run.still trace
  have readyInput : ∀ r, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some r →
      ReadyInput fix.sent SPRAY TRIM good (pathsOf fix.chosen) x a r := by
    intro r at3
    have eq : before.localState mid =
        decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) r := SwitchArm.input read at3
    have copies := sound.copies _ mem
    have clocks := ticking.clocks _ mem
    have past := ticking.past _ mem _ live.1
    have lines := lining _ mem
    rw [eq] at copies clocks past lines
    have ports := (perPort_iff (H := H)).mpr ⟨fine r (List.mem_of_getElem? at3), clocks, past, lines⟩
    exact ReadyInput.make at3 ports tuned still0 real copies fun waits stored named decoded off =>
      Trip.unchanged off ((known at3 waits stored named).2.2 decoded)
  -- A header leaves only from a switch, and a whole packet only where the run has not cut it.
  have crosses : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
      {link : RustTime.image.LinkDescriptor},
      ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → link.source = n.id → Wiring.Crosses image net e.descriptor link := by
    intro R i payload e link at3 waits stored named source
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have place : link.source.val = id := by rw [source]; exact owner'.trans owner.symm
    refine ⟨fun marked => ⟨⟨mid, mem, place.symm, rfl⟩, ?_⟩, fun plain => ?_⟩
    · have identity : fix.identity payload.val = some ((factsOf e.descriptor).original net) :=
        run.known trace _ _ (by
          change (packets x payload.val).map _ = _
          rw [stored]; rfl)
      rw [named, listed.bytes identity]
      exact header_bytes marked
    · rw [named, place]
      refine Bool.eq_false_iff.mpr fun h => ?_
      obtain ⟨e', now, marked⟩ := (point.state.queued mid mem _ waiting).mp h
      obtain rfl := Option.some.inj (stored.symm.trans now)
      exact plain marked
  -- The packet that leaves reaches the next LP of its course, and that LP does not hold it.
  have reaches : ∀ {R : Row Kept} {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
      {way : Option spray.DecodedPath} {link : RustTime.image.LinkDescriptor} {t : event.NodeId} {k : Kept},
      ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some R → R.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload → decodes SPRAY x e.descriptor = ok way →
      k.net = x.image → wayOut way k e.descriptor = some (link, t) → link.source = n.id →
      Next course payload.val id t.val := by
    intro R i payload e way link t k at3 waits stored named decoded base path source
    obtain ⟨agrees, lane, chose⟩ := known at3 waits stored named
    have same := chose decoded
    rw [← show link.source.val = id by rw [source]; exact owner'.trans owner.symm] at same
    have here' : k.net = net := base.trans still0.image
    obtain ⟨egress, _, onward⟩ := way_link (forwarded same here' path)
    rw [here'] at onward
    have next := (wired.onward agrees onward (by
      rw [named]
      exact ⟨x, before, trace, by rw [stored]; simp⟩) (by rw [named]; exact lane)
      (crosses at3 waits stored named source)).2.1
    rw [named, source, show n.id.val = id from owner'.trans owner.symm] at next
    exact next
  have clear : AheadAt fix.sent SPRAY x n := by
    intro R i payload e way link t k at3 waits stored named decoded base path source n' declared aim r there holds
    have onward := (reaches at3 waits stored named decoded base path source).after (distinct _)
    have member := wired.nodes n' ((run.still trace).1 ▸ declared)
    have here : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [show before.localState mid = _ from SwitchArm.input read at3]; exact List.mem_of_getElem? waits
    have copy : payload.val ∈ (before.localState (descriptor n')).wireCopies := by
      rw [SwitchArm.input (sync.arena _ member) there]; exact List.mem_append_left _ holds
    have named' : (descriptor n').id = t.val := congrArg UScalar.val aim
    have back := (on.queued mid mem _ here).1 _ member (fun eq => onward.ne (by rw [← named', eq])) copy
    rw [named'] at back
    exact Nat.lt_asymm back.2.2 onward.2.2
  have lanes : LanesAt fix.sent SPRAY (pathsOf fix.chosen) x n a := by
    intro r j p link l oldRow hit found source payload inside e stored eq way decoded
    obtain ⟨i, waits⟩ := List.mem_iff_getElem?.mp (port_mem hit inside)
    rw [← eq] at waits stored
    have agreed := (known oldRow waits stored rfl).2.2 decoded
    rw [← still0.image] at agreed
    exact Trip.lane_same _ (by rw [source, ← owner]; exact agreed) found
  obtain ⟨U, V, w, R, N, T, confirmed⟩ := took real still0 fine ⟨_, trace⟩ (UScalar.eq_of_val_eq owner') isSwitch
    (by rw [← owner]; exact mem) selected lanes readyInput clear arm
  let localPolicy := policy.atRow U (fix.slot a)
  have localStarts : Starts (counting HPCC localPolicy) good :=
    ⟨@starts.keeps, @starts.clock, @starts.order, @starts.mixed, @starts.wires, @starts.classes⟩
  have M := T.moved
  have input : before.localState mid =
      decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) U := SwitchArm.input read M.old
  have phase : a.key.phase.val = 2 := by
    have := sound.phases _ live.1
    exact this.trans (by change eventPhase (kind a.kind) = 2; rw [kindA]; rfl)
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have busyR := T.free
  let p := snapshot ((hostStorage fix.sent).table x) U
  let bits := marksOf ((hostStorage fix.sent).table x) U
  obtain ⟨occ, free⟩ := M.free (k := p) busyR rfl
  have inputEq : before.localState mid = ⟨p, U.queue, p.occupied, bits⟩ := by
    rw [input, read_switch, ← occ]
  have info := readyInput U M.old
  have unique : (U.queue ++ p.occupied).Nodup := by rw [← occ]; exact info.unique
  let Q := portOf HPCC TRIM fix policy other
  let P := Q.select p.layout a
  have access : Access x U R a (fix.slot a) P (portOf HPCC TRIM fix localPolicy other) := M.access
  have localMarks : LocalMarksValid image (before.localState mid) := sound.marks _ mem
  have declared := cursorAt_declared (S := hostStorage fix.sent) ids range mem
  have oldRow : U ∈ (hostStorage fix.sent).rows x .switch := List.mem_of_getElem? M.old
  have suits : good R.rest := (M.localStep info.ports busyR).configured
  have onNet : R.rest.net = net := M.network.trans still0.image
  have localCursor : R.cursor = U.cursor := by rw [M.input]; rfl
  have counter : cursorAt (hostStorage fix.sent) image x id = before.nextOriginSeq id := congrFun sync.cursor id
  have start : R.cursor = cursorAt (hostStorage fix.sent) image x id := by
    rw [localCursor]
    refine Eq.trans ?_ declared.symm
    have at3 := M.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
  -- The control packet is new: its id is the LP's next one.
  have here' : n.id = a.target := UScalar.eq_of_val_eq owner'
  have allowed : ∀ {i : Nat} {first : U64} {f : Recorded} {d packet : RustTime.image.PacketDescriptor}
      {way : Option spray.DecodedPath} {link : RustTime.image.LinkDescriptor} {target : event.NodeId},
      localPolicy.sends R.rest (seenIn x R.queue) i a first = some (f, d) → link.source = n.id →
      wayOut way R.rest packet = some (link, target) → Allowed image course fits mid a first f d :=
    fun sent source path => frames mem owner suits onNet path (source.trans here') (Policy.atRow_sent sent)
  have counts : counters payloads (before.localState mid) = R.cursor := by rw [inputEq, localCursor]; rfl
  have unissued : ∀ {p : Nat}, p % image.nodes.length = id → R.cursor ≤ p / image.nodes.length →
      ¬Below image (counters payloads) before p := by
    intro p mod high below
    have := below mid mem mod.symm
    change _ < counters payloads (before.localState mid) at this
    rw [counts] at this; omega
  have numbered : ∀ {p : Nat}, Added localPolicy x shown n a R p →
      p % image.nodes.length = id ∧ p / image.nodes.length = R.cursor := by
    rintro p ⟨i, first, f, d, packet, way, link, target, start, sent, rfl, _, _, source, path⟩
    have ok := allowed sent source path
    rw [ok.packet, start]; exact ok.id
  -- A control packet is no packet of the service lane.
  have fresh : ∀ {p e'}, Added localPolicy x shown n a R p → packets shown p = some e' →
      (kindOf e'.descriptor.kind).deliveryLane ≠ some .service := by
    rintro p e' ⟨i, first, f, d, packet, way, link, target, _, sent, _, _, entered, source, path⟩ stored
    obtain rfl := Option.some.inj (stored.symm.trans entered)
    exact (allowed sent source path).lane
  have plainly : ∀ {p e'}, Added localPolicy x shown n a R p → packets shown p = some e' →
      (factsOf e'.descriptor).kind ≠ .roceTrimmed :=
    fun new now marked => fresh new now (by rw [show kindOf _ = _ from marked]; rfl)
  have apart : ∀ p, Added localPolicy x shown n a R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage fix.sent).rows x k → p ∉ r.wire := by
    intro p new k r inside held'
    obtain ⟨mod, div⟩ := numbered new
    obtain ⟨i, at3⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have at4 := sync.arena m declared'
    change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
    rw [List.getElem?_map, at3] at at4
    refine (issued.fresh (unissued mod div.ge)).1 m declared' ?_
    rw [← Option.some.inj at4]; exact held'
  have old' : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k → ∀ p ∈ r.wire,
      ¬Added localPolicy x shown n a R p := fun k r inside p held' new => apart p new k r inside held'
  have rowAt : ∀ m ∈ image.nodes, ∀ r, ((hostStorage fix.sent).rows x m.kind)[m.stateSlot]? = some r →
      before.localState m = decode (R := Role H) ((hostStorage fix.sent).table x) r :=
    fun m mem' r at3 => SwitchArm.input (sync.arena m mem') at3
  have ready : (project fix.marks a).kind = .txReady := by change kind a.kind = _; rw [kindA]; rfl
  have clean := copied.ready sound live ready
  have serving' : ∀ q, ((hostStorage fix.sent).table shown).serving q =
      (((hostStorage fix.sent).table shown) q).map Resident.seen :=
    fun q => serving_clear _ _ _ ((congrFun T.lengths q).trans (clean q))
  -- The packet that leaves waits at no other LP.
  have leaving' : ∀ {q : Nat}, N.busy = some q → q ∈ U.queue := by
    intro q is
    cases T with
    | idle _ _ _ after => rw [after] at is; exact absurd (is.symm.trans busyR) nofun
    | serve _ _ _ here _ after => rw [after] at is; cases is; exact M.waits (List.mem_of_getElem? here)
  have foreign : ∀ (k : NodeKind) (i : Nat) (r : Row (Role H k)), ((hostStorage fix.sent).rows x k)[i]? = some r →
      ¬(k = mid.kind ∧ i = mid.stateSlot) → ∀ q ∈ r.queue, N.busy ≠ some q := by
    intro k i r at3 other' q inside is
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have ne : m ≠ mid := fun eq => other' (by subst eq; exact ⟨rfl, rfl⟩)
    have here : q ∈ (before.localState mid).serviceQueue := by rw [input]; exact leaving' is
    have there : q ∈ (before.localState m).serviceQueue := by rw [rowAt m declared' r at3]; exact inside
    exact Nat.lt_asymm ((on.queued mid mem _ here).1 m declared' ne (List.mem_append_left _ there)).2.2
      ((on.queued m declared' _ there).1 mid mem ne.symm (List.mem_append_left _ here)).2.2
  have stateN : Wrote (hostStorage fix.sent) x shown mid V :=
    { own := M.new
      kinds := by
        intro k ne
        cases k with
        | host => exact M.hosts
        | switch => exact absurd rfl ne
      others := fun k i r at' other' => ⟨fun q inside =>
          T.table (old' k r (List.mem_of_getElem? at') q (List.mem_append_left _ inside)) (foreign k i r at' other' q inside),
        fun q busy => by
          rw [serving', serving_clear _ _ _ (clean q)]
          exact T.seen (old' k r (List.mem_of_getElem? at') q (List.mem_append_right _ busy))⟩ }
  have calm' : ∀ p ∈ U.queue, ¬Added localPolicy x shown n a R p :=
    fun p waits => old' .switch U oldRow p (List.mem_append_left _ waits)
  have real' := ReadyAt.real T real apart
  have valid : EventCopyValid image (wire a false) := by
    have h := point.valid (by rw [ready]; decide)
    rwa [project, silent] at h
  -- A packet that waits here whole is not cut yet.
  have early : ∀ {q e}, q ∈ U.queue → packets x q = some e → kindOf e.descriptor.kind ≠ .roceTrimmed →
      BeforeCut image (project fix.marks a) (children.val.map (project fix.marks)) q := by
    intro q e waits stored plain
    have whole : ¬IsHeader x q := by
      rintro ⟨e', now, marked⟩
      obtain rfl := Option.some.inj (stored.symm.trans now)
      exact plain marked
    refine point.before q (.inl ?_) whole ?_
    · change (packets x q).map _ ≠ none
      rw [stored]; simp
    · rintro ⟨e', now, marked⟩
      obtain ⟨v, was, alike⟩ := T.same (calm' q waits) _ now
      exact whole ⟨v, was, alike.kind.symm.trans marked⟩
  obtain ⟨last, cur, le, enough⟩ := ReadyAt.progress T
  obtain ⟨post, wired'⟩ := ReadyAt.outputs T localStarts info.ports info.unique stable (old' .switch U oldRow)
    clean cur le enough
  obtain ⟨good', clockAt, behindAt, linedAt⟩ := (perPort_iff (H := H)).mp post
  -- The part of the call that both cases share, once the body is known.
  have finish : ∀ {seq : U64} {rows : List Recorded}
      {r : TransitionResult (family (Role H)) mid.kind},
      Serves image (portOf HPCC TRIM fix policy other) .SwitchTxReady mid a (fix.marks a) (before.localState mid)
        seq rows none r →
      seq.val = cursorAt (hostStorage fix.sent) image x id →
      children.val = rows.map Recorded.event → (∀ row ∈ rows, fix.marks row.event = row.marked) →
      decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table shown) V = r.nextState →
      N.cursor = seq.val + rows.length →
      (∀ {i : Nat} {v : Service} {arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        (v.arrival arr nxt).wire ∈ r.children → Next course v.payload.val mid.id v.target.val) →
      (∀ f, framed (portOf HPCC TRIM fix policy other) before mid a seq = some f →
        Added localPolicy x shown n a R f.wire.payload ∧ f.wire.target ∈ course f.wire.payload ∧
          f.wire.payload / image.nodes.length < N.cursor) →
      (∀ p, Added localPolicy x shown n a R p →
        ∃ f, framed (portOf HPCC TRIM fix policy other) before mid a seq = some f ∧
          p = f.wire.payload ∧ p / image.nodes.length < N.cursor) →
      (∀ c ∈ r.children, Arrives c → SwitchArm.content shown c.payload ≠ none) →
      (∀ m ∈ image.nodes, ∀ p, HostArm.held shown m p = HostArm.held x m p ∨
        m = mid ∧ (p ∈ r.nextState.wireCopies ∨ Arrives (project fix.marks a) ∧ a.payload.val = p) ∨
        ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id) →
      (∀ q, N.busy = some q → ∃ c ∈ r.children, c.payload = q) →
      ∀ es, Ledger.Booked kindOf before.observedPackets es r.notes → Wrote es x shown →
      KeepsMarks x shown before r.observedPackets →
      ∃ seq rows req r, Shown buf image (Serves image (portOf HPCC TRIM fix policy other)) fix.marks before x shown mid
        .SwitchTxReady a children seq rows req r := by
    intro seq rows r body started batch marked written advanced forwards joins joins' alive recorded sent' es booked wrote bits'
    have clock' := clockAt
    have behind' := behindAt
    have lined' := linedAt
    rw [written] at clock' behind' lined'
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked, ?_, ?_, ?_, ?_, fun sees => ?_,
      .none M.paths (firstSent_ready ready (by
        rw [still0.1]
        exact atSwitch_node tuned.nodes mem (owner.symm)))⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [M.timers, List.append_nil]
    · change Model.arena (hostStorage fix.sent) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem (M.cursor.trans advanced)
    · have travels := body.travels course forwards mem fun f is => by
        obtain ⟨new, onward, _⟩ := joins f is
        obtain ⟨mod, div⟩ := numbered new
        exact ⟨issued.fresh (unissued mod div.ge), onward⟩
      have wire := body.effects before
      have cursorR : counters payloads r.nextState = N.cursor := by rw [← written]; exact M.cursor
      have grows : counters payloads (before.localState mid) ≤ counters payloads r.nextState := by
        rw [← written, inputEq]
        change U.cursor ≤ V.cursor
        rw [M.cursor, ← localCursor]
        rw [advanced, started, start]; exact Nat.le_add_right _ _
      have on' := on.step distinct wf.1 ids mem live.1 owner travels
      have issued' := issued.step (e := project fix.marks a) wf.1 ids mem (body.issues issued mem grows fun f is _ => by
        obtain ⟨new, _, low⟩ := joins f is
        exact ⟨(numbered new).1, cursorR ▸ low⟩)
      have keeps := body.keeps on distinct mem owner travels
      have old : ∀ p ∈ r.nextState.serviceQueue, p ∈ (before.localState mid).serviceQueue := by
        intro p waits
        rw [inputEq]
        rw [← written] at waits
        exact M.shorter T.shorter waits
      have moves : Moves image (counters payloads) course before mid (project fix.marks a) r := by
        refine ⟨travels, fun p waits unused => absurd (List.mem_append_left _ (old p waits)) (unused.1 mid mem),
          fun c inside came unused => ?_, fun c inside timer => absurd timer.1 (body.untimed c inside),
          keeps.starts,
          fun c inside => ⟨fun came => absurd came (body.sourceless c inside), fun came => absurd came (body.untimed c inside)⟩, grows, keeps.copies, on, issued, on', issued'⟩
        rcases body.origins c.payload (.inr ⟨c, inside, came, rfl⟩) with here | ⟨f, is, _, eq⟩
        · exact absurd (List.mem_append_left _ here) (unused.1 mid mem)
        · obtain ⟨mod, div⟩ := numbered (joins f is).1
          rw [← eq]; exact .inl (unissued mod div.ge)
      have quiet : HostArm.Quiet x shown := quiet_rows M.hosts (HostArm.switches_kept (.inr ⟨_, _, _, M.new, M.old, wired'⟩)) M.calm
      have still := still0
      have kept : ∀ p t, (reads (H := H) SPRAY net fits payloads).identity shown p = some t →
          (reads (H := H) SPRAY net fits payloads).identity x p = some t ∨
            p % image.nodes.length = mid.id ∧ counters payloads (before.localState mid) ≤ p / image.nodes.length ∧
              p / image.nodes.length < counters payloads r.nextState ∧ fits t := by
        intro p t now
        obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
        by_cases new : Added localPolicy x shown n a R p
        · obtain ⟨mod, div⟩ := numbered new
          obtain ⟨_, _, _, low⟩ := joins' p new
          have plain := plainly new stored
          obtain ⟨i, first, f, d, packet, way, link, target, _, sent, _, _, entered, source, path⟩ := new
          obtain rfl := Option.some.inj (stored.symm.trans entered)
          exact .inr ⟨mod, by rw [counts, div], by rw [cursorR]; exact low, by
            rw [Facts.intact plain]; exact (allowed sent source path).fits⟩
        · obtain ⟨e, before', alike⟩ := T.same new e' stored
          exact .inl (Option.map_eq_some_iff.mpr ⟨e, before', congrArg (Facts.original net) alike.facts.symm⟩)
      have stores : Stores image course (reads SPRAY net fits payloads) x shown before mid (project fix.marks a) r :=
        { grows := grows
          kept := kept
          still := still.quiet M.net M.paths quiet
          chosen := by
            intro p w chose stored
            obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
            obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
            have was := (reads (H := H) SPRAY net fits payloads).stored (p := p) (x := x) (by rw [chose]; simp)
            have old : ¬Added localPolicy x shown n a R p := by
              rintro ⟨_, _, _, _, _, _, _, _, _, _, _, none, _⟩
              exact was (by change (packets x p).map _ = _; rw [none]; rfl)
            obtain ⟨e, before', alike⟩ := T.same old e' now
            exact .inl ((chosen_kept M.net still.choosing M.paths real'.store before' now alike).trans chose)
          noted := fun p now => .inl (noted_same M.paths still.choosing now)
          spent := spent_kept M.paths still.choosing
          queued := fun p waits => .inl (old p waits)
          records := recorded
          content := by
            intro p
            by_cases new : Added localPolicy x shown n a R p
            · obtain ⟨mod, div⟩ := numbered new
              exact .inr (.inr (.inr (.inl (unissued mod div.ge))))
            · by_cases leaves : N.busy = some p
              · exact .inr (.inl (by rw [input]; exact leaving' leaves))
              · exact .inl (T.content new leaves)
          sends := alive
          carries := fun c inside timer => absurd timer.1 (body.untimed c inside)
          flies := fun c inside is => .inl (body.flies c inside is)
          unchanged := by
            rintro p ⟨v, was, marked⟩ kept'
            obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp (Option.ne_none_iff_exists'.mp kept').choose_spec
            have old : ¬Added localPolicy x shown n a R p := by
              rintro ⟨_, _, _, _, _, _, _, _, _, _, _, none, _⟩
              rw [none] at was; cases was
            obtain ⟨v', was', alike⟩ := T.same old e' now
            obtain rfl := Option.some.inj (was.symm.trans was')
            exact ⟨e', now, alike.kind.trans marked⟩
          shortened := by
            rintro p ⟨e', now, marked⟩
            by_cases new : Added localPolicy x shown n a R p
            · exact absurd marked (plainly new now)
            · obtain ⟨v, was, alike⟩ := T.same new e' now
              exact .inl ⟨v, was, alike.kind.symm.trans marked⟩
          portUse := body.portUse
          resides := body.resides (fun p other => T.content (fun new => by
              obtain ⟨f, is, eq, _⟩ := joins' p new
              exact other f.wire (body.frames is) eq.symm) fun leaves => by
              obtain ⟨c, inside, eq⟩ := sent' p leaves
              exact other c inside eq) alive
            (logs_kept (r := r) (SPRAY := SPRAY) (net := net) (fits := fits) mem quiet.calm.ledger kept) }
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued', ⟨lining.step lined', copied.serviced (net := net) wf.1 sound live
          ready point.state mem named' (fun p e' now => ?_) T.lengths body.completes⟩,
        stays body (started.trans counter) batch marked
          ((congrArg (fun t => t.val) M.timers).trans timeless)
          stores moves⟩
      · intro r inside
        rw [M.new] at inside
        rcases List.mem_or_eq_of_mem_set inside with old' | rfl
        · exact fine r old'
        · exact good'
      · exact sound.step wf.1 ids mem live.1 owner wire.wire keeps
      · exact ticking.step wf.1 mem live.1 (least_first live) ⟨clock', behind', body.later⟩
      · by_cases new : Added localPolicy x shown n a R p
        · obtain ⟨mod, div⟩ := numbered new
          refine .inr ⟨plainly new now, fun waits => ?_,
            unissued_free wf sound issued (unissued mod div.ge)⟩
          rw [input] at waits
          exact calm' p waits new
        · exact .inl (T.same new e' now)
    · refine Reports.step sees wf booked wrote bits' fun c inside done e' now => ?_
      refine .trans ?_ (begun body (started.trans counter) batch marked c inside done)
      change _ = (packets shown c.payload).any _
      rw [now]; rfl
  -- A packet that does not leave keeps its CE bit. A control packet has none.
  have resting : ∀ {p e'}, packets shown p = some e' → N.busy ≠ some p →
      (∃ old, packets x p = some old ∧ old.descriptor.ecn_marked = e'.descriptor.ecn_marked) ∨
        e'.descriptor.ecn_marked = false ∧ ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ p := by
    intro p e' now stays'
    by_cases new : Added localPolicy x shown n a R p
    · obtain ⟨mod, div⟩ := numbered new
      have free := unissued_free wf sound issued (unissued mod div.ge)
      obtain ⟨_, _, _, _, _, _, _, _, _, sent, _, _, entered, source, path⟩ := new
      obtain rfl := Option.some.inj (now.symm.trans entered)
      exact .inr ⟨(allowed sent source path).bit, free⟩
    · exact .inl ⟨e', T.elsewhere new stays' ▸ now, rfl⟩
  have T' := T
  cases T with
  | idle _ _ nothing after same none' quietly silently =>
    have silent' : ∀ p, ¬Added localPolicy x shown n a R p := by
      rintro p ⟨_, _, _, _, _, _, _, _, _, _, _, none, now, _⟩
      have : packets shown p = packets x p := by simp only [packets, same]
      rw [this, none] at now; cases now
    have picks : P.pick mid.kind p.rest a U.queue p.waiting = none :=
      access.picks.trans (congrArg (Option.map _) nothing)
    have seqEq : last.val = R.cursor := cur.symm.trans (by rw [after]; rfl)
    refine finish (seq := last) (rows := []) (r := (idleFrame image mid p U.queue bits a (fix.slot a)).result)
      ⟨p, U.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, ⟨unique, free⟩,
        ⟨localMarks, valid⟩, rfl, ?_⟩
      (seqEq.trans start) ?_ (by simp) ?_ ?_ ?_ ?_ (fun p new => absurd new (silent' p))
      (fun c inside => absurd inside List.not_mem_nil) (fun _ _ _ => .inl (quietly _ _))
      (fun q is => by rw [after] at is; exact absurd (is.symm.trans busyR) nofun) [] (.of rfl) (.silent silently)
      fun p e' now => .inr (.inr ⟨fun _ q mem' => absurd mem' List.not_mem_nil, .inl ⟨e', by
        rw [show packets shown p = packets x p by simp only [packets, same]] at now; exact now, rfl⟩⟩)
    · change match P.pick mid.kind p.rest a U.queue p.waiting with | none => _ | some i => _
      rw [picks]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · exact M.idle busyR after same
    · exact cur
    · intro i v _ _ _ _ none
      simp [idleFrame] at none
    · intro f is
      unfold framed at is
      rw [inputEq] at is
      change (P.pick mid.kind p.rest a U.queue p.waiting).bind _ = _ at is
      rw [picks] at is; cases is
  | @serve i payload e link target arrival departure first cursor last way mid' frame _ _ picks at'' short after
      stored named store sent' novel table lengths source choice path arrives departs started' prior send records handed
      sacked settled wrote =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, cursor, 0,
      bits.contains payload.val || marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩⟩
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    have wireless : blank = noChildren := alloc.vec.Vec.ext _ _ empty
    have whole : Batch a first noChildren ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt) last
        children := batch_append (wireless ▸ prior) (pair_batch sent)
    obtain ⟨keys, count, grown⟩ := batch_result whole
    replace grown : children.val = ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).map
        Recorded.event := by rw [grown]; rfl
    let pos := PortRow.offset U.ports (fix.slot a) + i
    have globalAt : U.queue[pos]? = some payload.val := M.atIndex at''
    have ahead : P.ahead mid.kind p.rest p.waiting pos a first = frame.map (·.1) :=
      (congrFun (access.ahead i) first).trans (congrArg (Option.map _) sent')
    have picked : P.pick mid.kind p.rest a U.queue p.waiting = some pos :=
      access.picks.trans (congrArg (Option.map _) picks)
    have framed' : framed Q before mid a first = frame.map (·.1) := by
      unfold framed
      rw [inputEq]
      change (P.pick mid.kind p.rest a U.queue p.waiting).bind _ = _
      rw [picked]; exact ahead
    have entry : (hostStorage fix.sent).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨agrees, lane, chose⟩ := known M.old globalAt stored named
    have here : e.descriptor.id.val = payload.val := by rw [named]
    have matches' := chose choice
    rw [← show link.source.val = id by rw [source]; exact owner'.trans owner.symm] at matches'
    have settledPath := forwarded matches' onNet path
    obtain ⟨egress, linked, onward⟩ := way_link settledPath
    rw [onNet] at linked onward
    obtain ⟨peer, forwards, channel⟩ := wired.onward agrees onward (by
      rw [here]
      exact ⟨x, before, trace, by rw [stored]; simp⟩) (by rw [here]; exact lane)
      (crosses M.old globalAt stored named source)
    have ours : link.source = a.target := source.trans here'
    have waitsHere : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [input]; exact List.mem_of_getElem? globalAt
    have form := point.state.queued mid mem _ waitsHere
    -- The copy that goes on the wire has the stored length.
    have physical : image.copyAt a.target.val payload.val = copyOf payload.val e.descriptor := by
      rw [← owner]; exact copied.physical (net := net) stored form (named' _ e stored)
    have routed : Routed image v :=
      { source := ours, declared := wired.link _ _ linked, peer := peer
        bytes := fun _ _ => by
          change (if image.headerAt a.target.val payload.val then (image.copyAt a.target.val payload.val).sizeBytes
            else image.payloadBytes payload.val) = _
          split
          · rw [physical]; rfl
          · rename_i plain
            have := agrees.size fun marked => plain (owner ▸ form.mpr ⟨e, stored, marked⟩)
            rw [here] at this; exact this
        lane := lane, path := channel }
    have seenAt : (seenIn x R.queue)[i]? = some (some (resident e).seen) := by
      change (R.queue.map fun i => ((hostStorage fix.sent).table x i).map Resident.seen)[i]? = _
      rw [List.getElem?_map, at'']; simp [entry]
    -- The run fixes the bit that the packet keeps until it completes.
    have seenGlobal : p.waiting[pos]? = some (some (resident e).seen) := by
      change (U.queue.map fun i => ((hostStorage fix.sent).table x i).map Resident.seen)[pos]? = _
      rw [List.getElem?_map, globalAt]; simp [entry]
    have bitX : bits.contains payload.val = e.descriptor.ecn_marked := by
      unfold bits
      rw [marksOf.contains _ info.unique (List.mem_of_getElem? globalAt), entry]
      rfl
    -- The packet in service, with the CE bit that the port decides.
    have stored1 : packets shown payload.val = some { e with
        descriptor := remarkedAt e.descriptor (marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩)
        resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
      rw [table]
      cases frame with
      | none => exact ite_eq_left rfl
      | some f =>
        refine Eq.trans (ite_eq_right fun eq => ?_) (ite_eq_left rfl)
        have none' := novel f rfl
        rw [← eq, stored] at none'; cases none'
    have markS : (reads SPRAY net fits payloads).mark shown payload.val = v.marked := by
      change (packets shown payload.val).any _ = _
      rw [stored1]
      change (e.descriptor.ecn_marked || _) = (bits.contains payload.val || _)
      rw [bitX]
    have sentS : fix.sent .switch n.state_slot.val payload.val = v.marked := by
      rw [← markS]
      exact sends { v.done departure with marked := v.marked }.event (by rw [grown]; simp [servicePair]) rfl
        owner.symm (.inl (by rw [input]; exact List.mem_of_getElem? globalAt))
    -- The record that the packet takes to the next LP is the run's.
    have hands' : P.hands .switch p.rest p.waiting pos v := by
      change P.hands .switch U.rest (seenIn x U.queue) (PortRow.offset U.ports (fix.slot a) + i) v
      erw [access.hands i]
      have arrives' := fun n' declared' aimed => given (v.arrival arrival nxt).event (by rw [grown]; simp [servicePair])
        (.inl rfl) (.inl ⟨waitsHere, reaches M.old globalAt stored named choice M.network path source⟩) (descriptor n')
        (wired.nodes n' ((run.still trace).1 ▸ declared')) aimed
      refine ⟨fun on => ⟨(handed on).1, fun int hops dep => ?_⟩, fun on q is ack => ?_, settled⟩
      swap
      · rw [seenAt, Option.join_some] at is
        obtain rfl := Option.some.inj is
        obtain ⟨n', declared', aim, reply, mine, theirs⟩ := sacked on ack
        have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
        change HostArm.SackTable.Delivered (fix.carried payload.val target.val) (R.rest.options payload.val)
        rw [← aimed]
        refine ⟨reply, mine, ?_⟩
        exact (congrArg (fun r : SideRecords => r.read (HostArm.SackTable.tagged reply))
          (arrives' n' declared' aimed)).trans theirs
      obtain ⟨n', declared', aim, theirs⟩ := (handed on).2 int hops dep
      have aimed : (descriptor n').id = target.val := congrArg UScalar.val aim
      change (fix.carried payload.val target.val).1 = some hops
      rw [← aimed]
      exact (congrArg SideRecords.hops (arrives' n' declared' aimed)).trans theirs
    -- The control packet, if there is one.
    have control : ∀ f d, frame = some (f, d) → Added localPolicy x shown n a R f.event.payload.val ∧
        packets shown f.event.payload.val = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ ∧
        Allowed image course fits mid a first f d := by
      rintro f d rfl
      have entered : packets shown f.event.payload.val = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
        rw [table]; exact ite_eq_left rfl
      exact ⟨⟨i, first, f, d, _, _, link, target, started', sent', rfl, novel _ rfl, entered, source, path⟩,
        entered, allowed sent' source path⟩
    have onward' : ∀ f d, frame = some (f, d) → (f.event.target.val ∈ course f.event.payload.val ∧
        ∃ k ∈ image.channels, ChannelCarries image id f.wire k ∧ ChannelAdvance image (wire a false) f.wire k) ∧
        (image.packetIdentity f.wire.payload).kind.deliveryLane ≠ some .service := by
      intro f d is
      obtain ⟨new, entered, ok⟩ := control f d is
      obtain ⟨mod, div⟩ := numbered new
      have identity := made _ _ (show (packets shown f.event.payload.val).map _ = some (factsOf d) by
          rw [entered, Option.map_some, Facts.intact (plainly new entered)])
        (unissued mod div.ge) ok.fits
      have known := listed.packet identity
      refine ⟨?_, by change (image.packetIdentity f.event.payload.val).kind.deliveryLane ≠ _; rw [known]; exact ok.lane⟩
      rw [ok.packet] at known ⊢
      exact ok.onward known
    have first' : ∀ f ∈ frame.map (·.1), SentFirst image mid a bits f := by
      intro f mem'
      obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp mem'
      obtain ⟨new, entered, ok⟩ := control f d is
      refine ⟨by change EventProof.kind f.event.kind = _; rw [ok.kind]; rfl, ok.plain, fun held' => ?_,
        by_contra fun cut => (onward' f d is).2 (by rw [point.map.data cut]; rfl), ok.away, ok.peer,
        (onward' f d is).2, (onward' f d is).1.2⟩
      exact apart _ new .switch U oldRow (marksOf.mem held')
    -- A packet that the port looks at as it leaves is no header.
    have notedPlain : (leavesBy R.rest (seenIn x R.queue) i).isSome = true → kindOf e.descriptor.kind ≠ .roceTrimmed := by
      intro some' marked
      obtain ⟨q, one, trims⟩ := leaves_plain seenAt some'
      rcases trims with none' | data
      · have cut := (point.state.active _ ⟨e, stored, marked⟩).1
        obtain ⟨ws, hit, member⟩ := M.tuning still0 one
        have all := tuned.trims (fun no => cut (by simp [SimulationImage.cut, no])) _
          (List.mem_of_getElem? hit) _ member
        simp [tuningOf, none'] at all
      · have := (data_kind data).symm.trans marked; cases this
    have recordEq : (leavesBy R.rest (seenIn x R.queue) i).isSome = true →
        recordOf image payload.val v.marked = Trace.descriptor kindOf
          (remarkedAt e.descriptor (marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩)) := by
      intro some'
      have whole := named' _ e stored
      rw [Facts.intact (show (factsOf e.descriptor).kind ≠ .roceTrimmed from notedPlain some')] at whole
      simp only [recordOf, whole, PacketIdentity.toDescriptor, Trace.descriptor, remarkedAt, v, bitX, here, factsOf]
    have offMark : (leavesBy R.rest (seenIn x R.queue) i).isSome = false →
        marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩ = false := by
      intro none'
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at none'
      simp only [marksLeaving, none']
    have uncut : kindOf e.descriptor.kind ≠ .roceTrimmed →
        BeforeCut image (wire a false) (children.val.map (project fix.marks)) payload.val := by
      have := early (List.mem_of_getElem? globalAt) stored
      rwa [project, silent] at this
    have wholeAt : kindOf e.descriptor.kind ≠ .roceTrimmed → image.headerAt id payload.val = false := fun plain =>
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨e', now, marked⟩ := form.mp h
        obtain rfl := Option.some.inj (stored.symm.trans now)
        exact plain marked
    have ordered : ServiceOrder image mid (wire a false) payload.val := by
      by_cases marked : kindOf e.descriptor.kind = .roceTrimmed
      · have isHeader : IsHeader x payload.val := ⟨e, stored, marked⟩
        obtain ⟨some', later⟩ := point.state.active _ isHeader
        unfold ServiceOrder
        cases cut : image.cut payload.val with
        | none => trivial
        | some c =>
          dsimp only
          rw [ite_eq_left (form.mpr isHeader)]
          refine ⟨rfl, ?_⟩
          cases c with
          | imported => trivial
          | arrival port key rest => exact (by
              have := later port key rest cut _ point.pending
              rwa [project, silent] at this)
      · exact (uncut marked).service (wholeAt marked)
    have rowMarks : ∀ row ∈ (frame.map (·.1)).toList ++ servicePair v departure arrival nxt, fix.marks row.event = row.marked := by
      have ownKeys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧
          before.nextOriginSeq id ≤ e.key.origin_seq.val := by
        have low : before.nextOriginSeq id = first.val := by rw [← counter, ← start, started']
        have all : ∀ {rows : List Recorded} {k : Nat}, Keys a k rows → ∀ r ∈ rows,
            r.event.key.origin_node.val = a.target.val ∧ k ≤ r.event.key.origin_seq.val := by
          intro rows
          induction rows with
          | nil => intro k _ r mem'; cases mem'
          | cons r' rs ih =>
            intro k keys r mem'
            rcases List.mem_cons.mp mem' with rfl | mem'
            · exact ⟨keys.1.1, keys.1.2.1.ge⟩
            · obtain ⟨one, two⟩ := ih keys.2 r mem'
              exact ⟨one, by omega⟩
        intro e inside
        rw [grown] at inside
        obtain ⟨r, mem', rfl⟩ := List.mem_map.mp inside
        rw [low]
        obtain ⟨one, two⟩ := all keys r mem'
        exact ⟨one.trans owner.symm, two⟩
      have said := told ownKeys
      intro row inside
      have event : row.event ∈ children.val := by rw [grown]; exact List.mem_map_of_mem inside
      rcases List.mem_append.mp inside with inside | inside
      · obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        obtain ⟨_, entered, ok⟩ := control f d is
        refine (said _ event).trans ?_
        rw [ok.plain]
        have arrive : (reads (H := H) SPRAY net fits payloads).bit shown f.event =
            (packets shown f.event.payload.val).any fun e => e.descriptor.ecn_marked := by
          simp only [Reads.bit, ok.kind]; rfl
        rw [arrive, entered]
        exact ok.bit
      rcases List.mem_cons.mp inside with rfl | inside
      · exact (said _ event).trans markS
      · obtain rfl := List.mem_singleton.mp inside
        exact (said _ event).trans markS
    have notes : P.notes mid.kind p.rest p.waiting pos = (leavesBy R.rest (seenIn x R.queue) i).isSome :=
      access.notes i
    have issued : P.confirmed mid.kind p.rest (P.start mid.kind p.rest p.waiting pos a)
        p.waiting pos a (frame.map (·.1)) := by
      change P.confirmed .switch U.rest (P.start .switch U.rest (seenIn x U.queue)
        (PortRow.offset U.ports (fix.slot a) + i) a) (seenIn x U.queue)
        (PortRow.offset U.ports (fix.slot a) + i) a _
      erw [access.start i, access.confirmed i, ← sent']
      exact confirmed i first picks started'
    have leaves : Leaves (k := mid.kind) image P a first p U.queue bits pos v
        departure arrival nxt (frame.map (·.1)) :=
      { parent := rfl, hop := rfl, at' := globalAt
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, seenGlobal, rfl,
          (congrFun access.path _).trans ((way_congr rfl rfl).trans settledPath)⟩
        marked := congrArg (fun b => bits.contains payload.val || b) (access.departure i)
        gain := fun marked fresh => by
          have left : marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩ = true := by
            rcases Bool.or_eq_true_iff.mp marked with old | new
            · exact absurd (List.contains_iff_mem.mp old) fresh
            · exact new
          have some' : (leavesBy R.rest (seenIn x R.queue) i).isSome = true := by
            by_contra none'
            exact absurd (left.symm.trans (offMark (Bool.eq_false_iff.mpr none'))) (by decide)
          obtain ⟨q, one, ramp, marks⟩ := leaves_marks left
          refine ⟨rfl, ?_, ?_⟩
          · rw [← owner]
            obtain ⟨ws, hit, member⟩ := M.tuning still0 one
            refine (tuned.points mid mem rfl ws hit).1.trans (List.any_eq_true.mpr ⟨_, member, ?_⟩)
            exact ramp
          · rw [physical]
            exact marks e.sourceTime { e.descriptor with ecn_marked := false } seenAt
        order := fun m atHere sw => by
          have same' : ServiceOrder image m (wire a false) payload.val = ServiceOrder image mid (wire a false) payload.val := by
            unfold ServiceOrder
            rw [atHere.trans owner.symm, sw]
          exact same' ▸ ordered
        copies := fun b inside => by
          have mine := inside
          obtain ⟨row, mem', rfl⟩ := List.mem_map.mp inside
          have pair : row.wire.payload = payload.val ∧ row.wire.key.originNode = id ∧
              (row.wire.kind = .txReady ∨ row.wire.kind = .txComplete ∨ row.wire.kind = .remoteArrival) := by
            simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at mem'
            rcases mem' with rfl | rfl <;> exact ⟨rfl, owner.symm, by first | exact .inr (.inl rfl) | exact .inr (.inr rfl)⟩
          by_cases marked : kindOf e.descriptor.kind = .roceTrimmed
          · have isHeader : IsHeader x payload.val := ⟨e, stored, marked⟩
            obtain ⟨some', later⟩ := point.state.active _ isHeader
            have after' := Alarm.sent_later whole _ (by rw [List.map_append]; exact List.mem_append_right _ mine)
            unfold EventCopyValid
            rw [pair.1, pair.2.1]
            cases cut : image.cut payload.val with
            | none => trivial
            | some c =>
              cases c with
              | imported => exact pair.2.2
              | arrival port key rest =>
                dsimp only
                rw [ite_eq_left (form.mpr isHeader)]
                exact ⟨EventKey.lt_trans (later port key rest cut _ point.pending) after', pair.2.2⟩
          · have here'' : project fix.marks row.event ∈ children.val.map (project fix.marks) :=
              List.mem_map_of_mem (by rw [grown]; exact List.mem_map_of_mem (List.mem_append_right _ mem'))
            rw [project, rowMarks row (List.mem_append_right _ mem')] at here''
            exact ((uncut marked).sent _ here'' pair.1 (by
              change row.wire.kind ≠ _
              rcases pair.2.2 with k | k | k <;> rw [k] <;> decide)).1
        noted := fun some' => by
          have plain := notedPlain (notes ▸ some')
          have before' := uncut plain
          have identity : (recordOf image payload.val v.marked).identity = image.packetIdentity payload.val := by
            have whole := named' _ e stored
            simp only [recordOf, whole, PacketIdentity.toDescriptor, DaysExecutor.PacketDescriptor.identity]
          unfold ObservationAt
          change match image.cut payload.val with | none => _ | some cut => _
          cases cut : image.cut payload.val with
          | none => exact identity
          | some c =>
            dsimp only
            have quiet' : ¬((recordOf image payload.val v.marked).id = (wire a false).payload ∧
                ((wire a false).kind = .remoteArrival ∨ (wire a false).kind = .txComplete)) := by
              rintro ⟨_, k | k⟩ <;> · simp only [wire, kindA] at k; cases k
            rw [ite_eq_right quiet']
            refine ⟨identity, ?_⟩
            cases c with
            | imported => exact absurd cut before'.original
            | arrival port key rest => exact before'.earlier port key rest cut
        sent := ⟨_, _, _, wireless ▸ prior, sent⟩, routed := routed, handed := hands', confirmed := issued }
    have cursorN : N.cursor = first.val + ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).length := by
      rw [after]; exact count
    have low : first.val < N.cursor := by rw [cursorN]; simp [servicePair]
    have noteEq : recordedAt (k := mid.kind) image P p pos v =
        if (leavesBy R.rest (seenIn x R.queue) i).isSome then [recordOf image payload.val v.marked] else [] := by
      exact congrArg (fun b : Bool => if b then [recordOf image payload.val v.marked] else []) notes
    let launched := p.launch (putPort U (fix.slot a) ((counting HPCC localPolicy).start R.rest (seenIn x R.queue) i a))
      (fix.slot a) pos payload.val cursor.val v.marked p.waiting[pos]?.toList
    refine finish (seq := first) (rows := (frame.map (·.1)).toList ++ servicePair v departure arrival nxt)
      (r := (serveFrame image mid p launched U.queue bits pos v departure arrival nxt (frame.map (·.1))
        (recordedAt (k := mid.kind) image P p pos v) (fix.slot a)).result)
      ⟨p, U.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, ⟨unique, free⟩,
        ⟨localMarks, valid⟩, rfl, ?_⟩
      (started'.symm.trans start) grown ?_ ?_ cursorN ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ wrote ?_
    · change match P.pick mid.kind p.rest a U.queue p.waiting with | none => _ | some i => _
      rw [picked]
      refine ⟨v, departure, arrival, nxt, ?_⟩
      dsimp only
      have init : P.start mid.kind p.rest p.waiting pos a =
          putPort U (fix.slot a) ((counting HPCC localPolicy).start R.rest (seenIn x R.queue) i a) := access.start i
      have sendView : P.sends mid.kind p.waiting[pos]?.toList a = p.waiting[pos]?.toList := access.sends _
      rw [ahead, init, sendView]
      exact ⟨leaves, first', rfl, rfl⟩
    · exact rowMarks
    · have others : ∀ q ∈ U.queue, q ≠ payload.val → (hostStorage fix.sent).table shown q = (hostStorage fix.sent).table x q :=
        fun q waits ne => T'.table (calm' q waits) (by rw [after]; exact fun is => ne (Option.some.inj is).symm)
      have busy : ∀ q ∈ U.committed, ((hostStorage fix.sent).table shown).serving q =
          ((hostStorage fix.sent).table x).serving q := by
        intro q mem'
        rw [serving', serving_clear _ _ _ (clean q)]
        exact T'.seen (old' .switch U oldRow _ (List.mem_append_right _ mem'))
      have packet : ((hostStorage fix.sent).table shown).serving payload.val =
          ((hostStorage fix.sent).table x payload.val).map Resident.seen :=
        (serving' _).trans (T'.seen (calm' _ (List.mem_of_getElem? globalAt)))
      have final : last.val = cursor.val + 2 := (sent_result sent).2.2.2.1
      rw [final, sentS] at after
      exact M.launch info.unique busyR at'' after others busy packet fun on => Bool.or_eq_true_iff.mpr (.inl on)
    · intro i v' arr' nxt' _ found same'
      have eq : v'.payload = v.payload ∧ v'.target = v.target := by
        have wired' : (v'.arrival arr' nxt').wire ∈ ((frame.map (·.1)).toList ++
          servicePair v departure arrival nxt).map Recorded.wire := by simpa only [serveFrame, List.map_append] using same'
        rw [List.map_append] at wired'
        rcases List.mem_append.mp wired' with inside | inside
        · obtain ⟨f, inside, eq⟩ := List.mem_map.mp inside
          obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
          have waits := List.mem_of_getElem? found
          rw [inputEq] at waits
          have eq : f.event.payload.val = v'.payload.val := congrArg DaysExecutor.Event.payload eq
          exact absurd (List.mem_append_left _ (eq ▸ waits)) (apart _ (control f d is).1 .switch U oldRow)
        · rcases List.mem_cons.mp inside with eq | inside
          · cases congrArg DaysExecutor.Event.kind eq
          · have eq := List.mem_singleton.mp inside
            exact ⟨UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.payload eq),
              UScalar.eq_of_val_eq (congrArg DaysExecutor.Event.target eq)⟩
      rw [eq.1, eq.2]
      have forwards : Next course e.descriptor.id.val link.source.val target.val := forwards
      rw [here, ours] at forwards
      exact (show mid.id = a.target.val from owner) ▸ forwards
    · intro f is
      rw [framed'] at is
      obtain ⟨⟨f, d⟩, one, rfl⟩ := Option.map_eq_some_iff.mp is
      obtain ⟨new, _, _⟩ := control f d one
      exact ⟨new, (onward' f d one).1.1, by
        change f.event.payload.val / _ < _
        rw [(numbered new).2, started']; exact low⟩
    · intro q new
      have new' := new
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, none, now, _⟩ := new'
      cases frame with
      | none =>
        rw [table] at now
        change (if q = payload.val then _ else packets x q) = _ at now
        split at now
        · rename_i eq; rw [eq, stored] at none; cases none
        · rw [none] at now; cases now
      | some fd =>
        refine ⟨fd.1, framed', ?_, by rw [(numbered new).2, started']; exact low⟩
        by_contra other
        have other : ¬q = fd.1.event.payload.val := other
        rw [table] at now
        change (if q = fd.1.event.payload.val then _ else if q = payload.val then _ else packets x q) = _ at now
        rw [ite_eq_right other] at now
        split at now
        · rename_i eq; rw [eq, stored] at none; cases none
        · rw [none] at now; cases now
    · intro c inside _
      have inside : c ∈ ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).map Recorded.wire := by
        simpa only [serveFrame, List.map_append] using inside
      obtain ⟨g, held', rfl⟩ := List.mem_map.mp inside
      rcases List.mem_append.mp held' with inside | inside
      · obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
        obtain ⟨_, entered, _⟩ := control f d is
        change SwitchArm.content shown f.event.payload.val ≠ none
        simp [SwitchArm.content, entered]
      · have eq : g.wire.payload = payload.val := by
          simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> rfl
        have shows := SwitchArm.content_waits real (k := .switch) (R := U) oldRow (List.mem_of_getElem? globalAt) stored
        rw [eq]
        unfold SwitchArm.content at shows ⊢
        rw [stored1]
        rw [stored] at shows
        revert shows
        cases terminal : e.resident.terminal <;> simp [terminal]
    · intro m declared' p
      refine (records m p).imp_right ?_
      rintro ⟨rfl, ours | ⟨n', declared'', aim, there⟩⟩
      · exact .inl ⟨HostArm.sole owned declared' mem ours,
          .inl (List.mem_append_right _ ((p.engage_perm (fix.slot a) payload.val).mem_iff.mpr (.head _)))⟩
      · obtain rfl := HostArm.sole owned declared' (wired.nodes n' ((run.still trace).1 ▸ declared'')) there
        exact .inr ⟨(v.arrival arrival nxt).wire, by simp [serveFrame, servicePair], .inl rfl, rfl,
          (congrArg UScalar.val aim).symm⟩
    · intro q is
      rw [after] at is
      obtain rfl := Option.some.inj is
      exact ⟨(v.arrival arrival nxt).wire, by simp [serveFrame, servicePair], rfl⟩
    · change Ledger.Booked kindOf before.observedPackets _ { packets := recordedAt (k := mid.kind) image P p pos v, .. }
      refine .of ?_
      rw [noteEq]
      split
      · rename_i on; rw [recordEq on]; rfl
      · rfl
    · change KeepsMarks x shown before (recordedAt (k := mid.kind) image P p pos v)
      rw [noteEq]
      intro q e' now
      by_cases mine : q = payload.val
      · subst mine
        obtain rfl := Option.some.inj (stored1.symm.trans now)
        have bitE : (remarkedAt e.descriptor (marksLeaving localPolicy R.rest (seenIn x R.queue) i a ⟨BitVec.ofNat _ (fix.slot a)⟩)).ecn_marked = v.marked := by
          simp only [remarkedAt, v, bitX]
        cases on : (leavesBy R.rest (seenIn x R.queue) i).isSome with
        | false =>
          exact .inr (.inr ⟨fun _ _ mem' => absurd mem' (by simp), .inl ⟨e, stored, by
            simp only [remarkedAt, offMark on, Bool.or_false]⟩⟩)
        | true =>
          cases bit : v.marked with
          | true => exact .inr (.inl ⟨_, by simp only [ite_true]; exact List.mem_cons_self, rfl, rfl⟩)
          | false =>
            refine .inr (.inr ⟨fun yes => ?_, .inl ⟨e, stored, ?_⟩⟩)
            · rw [bitE, bit] at yes; cases yes
            · rw [bitE, bit]
              exact bitX.symm.trans (Bool.or_eq_false_iff.mp bit).1
      · refine .inr (.inr ⟨fun _ g mem' is => ?_, resting now (by rw [after]; exact fun is => mine (Option.some.inj is).symm)⟩)
        split at mem'
        · obtain rfl := List.mem_singleton.mp mem'; exact mine is.symm
        · cases mem'

end DispatchProof.SwitchReady
