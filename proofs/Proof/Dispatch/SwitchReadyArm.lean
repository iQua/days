import Proof.Dispatch.SwitchReady
import Proof.Dispatch.HostArm
import Proof.Dispatch.CreditChoice

/-! # The arm `switch_tx_ready` at D1g's interface

`ready_handles` holds for any discipline and any queue position. A row
supplies the effect of the call (`Took`) and `Starts`. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf pathVia via_link decodes Paths Known Wired Listed pathsOf service_sent remarked kindOf senders)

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

/-- **`p` is the control packet of this call.** The policy sent it from the LP's
    cursor. It was not stored before, and the port has a link out. -/
def Added (policy : Policy) (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (R : Row Kept)
    (p : Nat) : Prop :=
  ∃ (i : Nat) (first : U64) (f : Recorded) (d packet : image.PacketDescriptor)
    (way : Option spray.DecodedPath) (link : image.LinkDescriptor) (target : event.NodeId),
    R.cursor = first.val ∧ policy.sends R.rest (seenIn x R.queue) i parent first = some (f, d) ∧
      p = f.event.payload.val ∧ packets x p = none ∧
      packets y p = some ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩ ∧
      link.source = node.id ∧ wayOut way R.rest packet = some (link, target)

/-- What the call did to one packet of the store. -/
theorem Took.entry (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) (p : Nat) :
    Added policy x y node parent R p ∨ packets y p = packets x p ∧ N.busy ≠ some p ∨
      p ∈ R.queue ∧ ∃ e, packets x p = some e ∧ packets y p =
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
  cases T with
  | idle _ free _ after same =>
    refine .inr (.inl ⟨by simp only [packets, same], ?_⟩)
    rw [after]; simp [free]
  | @serve i payload e link target arrival departure first cursor last way mid frame
      moved _ _ at' _ after stored _ _ sends novel table source _ path _ _ started =>
    have old : (∀ f ∈ frame, p ≠ f.1.event.payload.val) → packets y p = packets x p ∧ N.busy ≠ some p ∨
        p ∈ R.queue ∧ ∃ e, packets x p = some e ∧ packets y p =
          some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } } := by
      intro other
      have : packets y p = if p = payload.val then
          some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
          else packets x p := by
        rw [table]
        cases frame with
        | none => rfl
        | some f => exact ite_eq_right (other f rfl)
      by_cases here : p = payload.val
      · subst here
        exact .inr ⟨List.mem_of_getElem? at', e, stored, by rw [this, ite_eq_left rfl]⟩
      · exact .inl ⟨by rw [this, ite_eq_right here], by rw [after]; simpa using Ne.symm here⟩
    cases frame with
    | none => exact .inr (old (by simp))
    | some f =>
      by_cases here : p = f.1.event.payload.val
      · refine .inl ⟨i, first, f.1, f.2, _, way, link, target, started, sends, here, here ▸ novel f rfl, ?_, source, path⟩
        rw [table]; exact ite_eq_left here
      · exact .inr (old fun g mem => by cases mem; exact here)

/-- The table that every LP decodes keeps every packet, except that the control
    packet enters it. -/
theorem Took.table (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) :
    (storage sentBits hosts).table y p = (storage sentBits hosts).table x p := by
  change (packets y p).map _ = (packets x p).map _
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, was, now⟩
  · rw [same]
  · rw [was, now]; rfl

/-- The packets that the store shows as running stay as they are, but for the control packet. -/
theorem Took.content (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p) : SwitchArm.content y p = SwitchArm.content x p := by
  unfold SwitchArm.content
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, was, now⟩
  · rw [same]
  · rw [was, now]; rfl

/-- The call changes no descriptor. -/
theorem Took.same (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) {p : Nat}
    (old : ¬Added policy x y node parent R p)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (now : packets y p = some e') :
    ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor := by
  rcases (T.entry p).resolve_left old with ⟨same, _⟩ | ⟨_, e, was, now'⟩
  · exact ⟨e', same ▸ now, .refl _⟩
  · obtain rfl := Option.some.inj (now.symm.trans now')
    exact ⟨e, was, .refl _⟩

theorem Took.shorter (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N) :
    ∀ p ∈ N.queue, p ∈ R.queue := by
  cases T with
  | idle _ _ _ after => subst after; exact fun _ mem => mem
  | serve _ _ _ _ _ after => subst after; exact fun _ mem => List.mem_of_mem_eraseIdx mem

/-- **`Real` survives the call**, if no LP held the id of the control packet. -/
theorem Took.real (T : Took sentBits SPRAY hosts policy x y node parent before out slot R N)
    (real : Real (storage sentBits hosts) x) (agree : hosts y = hosts x)
    (apart : ∀ p, Added policy x y node parent R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (storage sentBits hosts).rows x k → p ∉ r.wire) : Real (storage sentBits hosts) y := by
  have M := T.moved
  have hostRows : (storage sentBits hosts).rows y .host = (storage sentBits hosts).rows x .host := agree
  have oldRow : R ∈ (storage sentBits hosts).rows x .switch := List.mem_of_getElem? M.old
  have busy : ∀ p, N.busy = some p → p ∈ R.queue := by
    intro p at'
    cases T with
    | idle _ free _ after => rw [after] at at'; simp [free] at at'
    | serve _ _ _ here _ after => rw [after] at at'; cases at'; exact List.mem_of_getElem? here
  have none' : ∀ p, Added policy x y node parent R p → serving (storage sentBits hosts) x p = 0 ∧ N.busy ≠ some p := by
    intro p new
    refine ⟨?_, fun at' => apart p new .switch R oldRow (List.mem_append_left _ (busy p at'))⟩
    have away : ∀ k, ((storage sentBits hosts).rows x k).countP (fun r => decide (r.busy = some p)) = 0 := by
      intro k
      rw [List.countP_eq_zero]
      intro r inside at'
      exact apart p new k r inside (List.mem_append_right _ (by simpa using at'))
    simp only [serving]
    exact Nat.add_eq_zero_iff.mpr ⟨away .host, away .switch⟩
  refine ⟨M.whole.trans real.whole, M.single, ?_, ?_, ?_⟩
  · cases T with
    | idle _ _ _ _ same => rw [same]; exact real.store
    | serve _ _ _ _ _ _ _ _ store => exact store
  · intro p e' stored'
    have count := countP_replaced (P := fun r : Row Kept => decide (r.busy = some p)) (b := N) M.old
    simp only [T.free, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero,
      decide_eq_true_eq] at count
    have count' : (((storage sentBits hosts).rows x .switch).set slot N).countP (·.busy = some p) =
        ((storage sentBits hosts).rows x .switch).countP (·.busy = some p) + if N.busy = some p then 1 else 0 :=
      count
    have more : serving (storage sentBits hosts) y p =
        serving (storage sentBits hosts) x p + if N.busy = some p then 1 else 0 := by
      simp only [serving, hostRows, M.new]; omega
    rw [more]
    rcases T.entry p with new | ⟨same, idle⟩ | ⟨_, e, was, now⟩
    · obtain ⟨zero, idle⟩ := none' p new
      simp [zero, idle]
    · rw [ite_eq_right idle]; exact real.counted p e' (same ▸ stored')
    · obtain rfl := Option.some.inj (stored'.symm.trans now)
      have := real.counted p e was
      change _ ≤ e.resident.transmitters + 1
      split <;> omega
  · intro p e' stored' gone k r mem
    rcases T.entry p with new | old
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, now, _⟩ := new
      obtain rfl := Option.some.inj (stored'.symm.trans now)
      cases gone
    have was : ∃ e, packets x p = some e ∧ e.resident.terminal = true := by
      rcases old with ⟨same, _⟩ | ⟨_, e, was, now⟩
      · exact ⟨e', same ▸ stored', gone⟩
      · obtain rfl := Option.some.inj (stored'.symm.trans now)
        exact ⟨e, was, gone⟩
    obtain ⟨e, was, gone⟩ := was
    cases k with
    | host => exact real.idle p e was gone .host r (hostRows ▸ mem)
    | switch =>
      rw [M.new] at mem
      rcases List.mem_or_eq_of_mem_set mem with old' | rfl
      · exact real.idle p e was gone .switch r old'
      · exact fun waits => real.idle p e was gone .switch _ oldRow (T.shorter p waits)

/-! ## The arm -/

/-- What a discipline owes for the packet it starts, on the LPs that satisfy
    `good`. A start pays for no virtual time and keeps both orders of the queue. -/
structure Starts (policy : Policy) (good : Kept → Prop) : Prop where
  keeps : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → good (policy.start kept seen i parent)
  clock : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → wfqOf (policy.start kept seen i parent) = wfqOf kept
  order : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → ∀ rest, SameOrder kept (policy.start kept seen i parent) rest
  wires : ∀ {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event},
    good kept → HostArm.wiresOf (policy.start kept seen i parent).queues = HostArm.wiresOf kept.queues
  classes : ∀ {kept : Kept} {queue : List Nat} {seen : List Seen} {i : Nat} {parent : event.Event}
    {cursor : Nat} {later : U64}, good kept → Lines kept cursor seen → queue.Nodup →
    seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some →
    policy.pick kept queue seen = some i → i ≤ Usize.max → cursor + 2 ≤ later.val →
    Classes (policy.start kept seen i parent) later.val (seen.eraseIdx i)

variable {image : SimulationImage (family (Role H))}

/-- **What the image and the run say of a control frame** that LP `n` sends for the
    event `a` from cursor `seq`: its packet has the next id of this LP, and it goes
    over a declared channel to the LP on its course. -/
structure Allowed (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (n : NodeDescriptor) (a : Raw) (seq : U64) (f : Recorded) (d : RustTime.image.PacketDescriptor) : Prop where
  kind : f.event.kind = .RemoteArrival
  packet : f.event.payload = d.id
  plain : f.marked = false
  bit : d.ecn_marked = false
  id : d.id.val % image.nodes.length = n.id ∧ d.id.val / image.nodes.length = seq.val
  fits : fits (factsOf d)
  lane : (kindOf d.kind).deliveryLane ≠ some .service
  away : f.event.target.val ≠ n.id
  peer : ∃ peer ∈ image.nodes, f.event.target.val = peer.id
  onward : image.packetIdentity d.id.val = ⟨d.id.val, d.flow.val, d.size_bytes.val, kindOf d.kind⟩ →
    f.event.target.val ∈ course d.id.val ∧
      ∃ k ∈ image.channels, ChannelCarries image n.id f.wire k ∧ ChannelAdvance image (wire a false) f.wire k

/-- **Each control frame of the policy is allowed**, at every port that satisfies `good`. -/
def Frames (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (course : Course)
    (fits : Facts → Prop) (policy : Policy) (good : Kept → Prop) : Prop :=
  ∀ {n : NodeDescriptor} {kept : Kept} {seen : List Seen} {i : Nat} {a : Raw} {seq : U64} {f : Recorded}
    {d packet : RustTime.image.PacketDescriptor} {way : Option spray.DecodedPath}
    {link : RustTime.image.LinkDescriptor} {target : event.NodeId},
    n ∈ image.nodes → n.id = a.target.val → good kept → kept.net = net →
    wayOut way kept packet = some (link, target) → link.source = a.target →
    policy.sends kept seen i a seq = some (f, d) → Allowed image course fits n a seq f d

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
      (∃ s, reached x s) → node.id = parent.target → (∀ r, ((storage fix.sent hosts).rows x .switch)[node.state_slot.val]? = some r →
        (r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY (pathsOf fix.chosen) x r.queue) ∧
          Lines r.rest r.cursor (seenIn x r.queue)) →
      call' x node parent before = ok (.Ok (), y, out) →
      ∃ R N, Took fix.sent SPRAY hosts policy x y node parent before out node.state_slot.val R N)
    (starts : Starts policy good)
    (frames : Frames image net course fits policy good)
    (filled : ∀ {x s}, reached x s → ∀ k, ((storage fix.sent hosts).rows x k).length = (image.stateArena k).length)
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached))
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
  have made := run.made here call'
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
  -- The values that the run fixed for a packet that waits here.
  have known : ∀ {r}, ((storage fix.sent hosts).rows x .switch)[n.state_slot.val]? = some r →
      ∀ {i : Nat} {payload : event.PayloadId} {e}, r.queue[i]? = some payload.val →
      packets x payload.val = some e → e.descriptor.id = payload →
      HostArm.Agrees image e.descriptor ∧ (image.packetIdentity payload.val).kind.deliveryLane = some .service ∧
        ∀ {v}, decodes SPRAY x e.descriptor = ok v → v = pathsOf fix.chosen e.descriptor.id := by
    intro r at3 i payload e waits stored named
    have waiting : payload.val ∈ (before.localState mid).serviceQueue := by
      rw [SwitchArm.input read at3]; exact List.mem_of_getElem? waits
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
  have paths : ∀ r, ((storage fix.sent hosts).rows x .switch)[n.state_slot.val]? = some r →
      (r.queue.Nodup ∧ Named x r.queue ∧ Chosen SPRAY (pathsOf fix.chosen) x r.queue) ∧
        Lines r.rest r.cursor (seenIn x r.queue) := by
    intro r at3
    have lines := lining _ mem
    rw [SwitchArm.input read at3] at lines
    refine ⟨?_, lines⟩
    obtain ⟨unique, names⟩ := single r at3
    refine ⟨unique, names, fun p inside e stored way decoded => ?_⟩
    obtain ⟨i, at4⟩ := List.mem_iff_getElem?.mp inside
    have id : e.descriptor.id.val = p := by
      have := congrArg (·[i]?) names
      simp only [seenIn, List.getElem?_map, at4, Option.map_some, stored, Option.some.injEq] at this
      exact this
    rw [← id] at at4 stored
    exact (known at3 at4 stored rfl).2.2 decoded
  obtain ⟨R, N, T⟩ := took real fine ⟨_, trace⟩ (UScalar.eq_of_val_eq owner') paths arm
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
  have counter : cursorAt (storage fix.sent hosts) image x id = before.nextOriginSeq id := congrFun sync.cursor id
  have start : R.cursor = cursorAt (storage fix.sent hosts) image x id := by
    refine Eq.trans ?_ declared.symm
    have at3 := M.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
  have waiting : p.waiting = seenIn x R.queue := rfl
  -- The control packet is new: its id is the LP's next one.
  have here' : n.id = a.target := UScalar.eq_of_val_eq owner'
  have allowed : ∀ {i : Nat} {first : U64} {f : Recorded} {d packet : RustTime.image.PacketDescriptor}
      {way : Option spray.DecodedPath} {link : RustTime.image.LinkDescriptor} {target : event.NodeId},
      policy.sends R.rest (seenIn x R.queue) i a first = some (f, d) → link.source = n.id →
      wayOut way R.rest packet = some (link, target) → Allowed image course fits mid a first f d :=
    fun sent source path => frames mem owner suits onNet path (source.trans here') sent
  have counts : counters payloads (before.localState mid) = R.cursor := by rw [inputEq]; rfl
  have unissued : ∀ {p : Nat}, p % image.nodes.length = id → R.cursor ≤ p / image.nodes.length →
      ¬Below image (counters payloads) before p := by
    intro p mod high below
    have := below mid mem mod.symm
    change _ < counters payloads (before.localState mid) at this
    rw [counts] at this; omega
  have numbered : ∀ {p : Nat}, Added policy x shown n a R p →
      p % image.nodes.length = id ∧ p / image.nodes.length = R.cursor := by
    rintro p ⟨i, first, f, d, packet, way, link, target, start, sent, rfl, _, _, source, path⟩
    have ok := allowed sent source path
    rw [ok.packet, start]; exact ok.id
  have apart : ∀ p, Added policy x shown n a R p → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (storage fix.sent hosts).rows x k → p ∉ r.wire := by
    intro p new k r inside held'
    obtain ⟨mod, div⟩ := numbered new
    obtain ⟨i, at3⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have at4 := sync.arena m declared'
    change (((storage fix.sent hosts).rows x m.kind).map _)[m.stateSlot]? = _ at at4
    rw [List.getElem?_map, at3] at at4
    refine (issued.fresh (unissued mod div.ge)).1 m declared' ?_
    rw [← Option.some.inj at4]; exact held'
  have kept' : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (storage fix.sent hosts).rows x k → ∀ p ∈ r.wire,
      (storage fix.sent hosts).table shown p = (storage fix.sent hosts).table x p :=
    fun k r inside p held' => T.table fun new => apart p new k r inside held'
  have stateN : Wrote (storage fix.sent hosts) x shown mid N :=
    { own := M.new
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ M.hosts M.segments M.net
        | switch => exact absurd rfl ne
      others := fun k i r at' _ => .of (kept' k r (List.mem_of_getElem? at')) }
  have tables : ∀ p ∈ R.queue, (storage fix.sent hosts).table shown p = (storage fix.sent hosts).table x p :=
    fun p waits => kept' .switch R oldRow p (List.mem_append_left _ waits)
  have real' := T.real real (agree _ _ M.hosts M.segments M.net) apart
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
  have wired' : HostArm.wiresOf N.rest.queues = HostArm.wiresOf R.rest.queues := by
    cases T with
    | idle _ _ _ after => rw [after]
    | serve _ _ _ _ _ after => rw [after]; exact starts.wires suits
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
      (∀ {i : Nat} {v : Service} {arr nxt : U64}, v.parent = a →
        (before.localState mid).serviceQueue[i]? = some v.payload.val →
        (v.arrival arr nxt).wire ∈ r.children → Next course v.payload.val mid.id v.target.val) →
      (∀ f, framed (switchPort (pathsOf fix.chosen) policy other) before mid a seq = some f →
        Added policy x shown n a R f.wire.payload ∧ f.wire.target ∈ course f.wire.payload ∧
          f.wire.payload / image.nodes.length < N.cursor) →
      (∀ p, Added policy x shown n a R p →
        ∃ f, framed (switchPort (pathsOf fix.chosen) policy other) before mid a seq = some f ∧
          p = f.wire.payload ∧ p / image.nodes.length < N.cursor) →
      (∀ c ∈ r.children, Arrives c → SwitchArm.content shown c.payload ≠ none) →
      ∃ seq rows req r, Shown buf image (Serves image (switchPort (pathsOf fix.chosen) policy other)) fix.marks before x shown mid
        .SwitchTxReady a children seq rows req r := by
    intro seq rows r body started batch marked written advanced good' clock' behind' lined' forwards joins joins' alive
    refine ⟨seq, rows, none, r, ⟨body, started, batch, marked, ?_, ?_, ?_, ?_⟩⟩
    · rw [held]
      change shown.superseded_timers.val = x.superseded_timers.val ++ []
      rw [M.timers, List.append_nil]
    · change Model.arena (storage fix.sent hosts) shown = _
      rw [stateN.arena, written]; rfl
    · exact stateN.cursor owned ids range mem advanced
    · have travels := body.travels course forwards mem fun f is => by
        obtain ⟨new, onward, _⟩ := joins f is
        obtain ⟨mod, div⟩ := numbered new
        exact ⟨issued.fresh (unissued mod div.ge), onward⟩
      have wire := body.effects before
      have cursorR : counters payloads r.nextState = N.cursor := by rw [← written]; rfl
      have grows : counters payloads (before.localState mid) ≤ counters payloads r.nextState := by
        rw [← written, inputEq]
        change R.cursor ≤ N.cursor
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
        exact T.shorter p waits
      have moves : Moves image (counters payloads) course before mid (project fix.marks a) r := by
        refine ⟨travels, fun p waits unused => absurd (List.mem_append_left _ (old p waits)) (unused.1 mid mem),
          fun c inside came unused => ?_, fun c inside timer => absurd timer.1 (body.untimed c inside),
          keeps.starts,
          fun c inside => ⟨fun came => absurd came (body.sourceless c inside), fun came => absurd came (body.untimed c inside)⟩, grows, keeps.copies, on, issued, on', issued'⟩
        rcases body.origins c.payload (.inr ⟨c, inside, came, rfl⟩) with here | ⟨f, is, _, eq⟩
        · exact absurd (List.mem_append_left _ here) (unused.1 mid mem)
        · obtain ⟨mod, div⟩ := numbered (joins f is).1
          rw [← eq]; exact .inl (unissued mod div.ge)
      have quiet : HostArm.Quiet x shown := .of_hosts M.hosts (HostArm.switches_kept (.inr ⟨_, _, _, M.new, M.old, wired'⟩)) M.calm
      have still := run.still trace
      have stores : Stores image (reads SPRAY net fits payloads) x shown before mid (project fix.marks a) r :=
        { grows := grows
          kept := by
            intro p t now
            obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
            by_cases new : Added policy x shown n a R p
            · obtain ⟨mod, div⟩ := numbered new
              obtain ⟨_, _, _, low⟩ := joins' p new
              obtain ⟨i, first, f, d, packet, way, link, target, _, sent, _, _, entered, source, path⟩ := new
              obtain rfl := Option.some.inj (stored.symm.trans entered)
              exact .inr ⟨mod, by change counters payloads (before.localState mid) ≤ _; rw [counts, div], by change _ < counters payloads r.nextState; rw [cursorR]; exact low, (allowed sent source path).fits⟩
            · obtain ⟨e, before', alike⟩ := T.same new e' stored
              exact .inl (Option.map_eq_some_iff.mpr ⟨e, before', alike.facts.symm⟩)
          still := still.quiet M.net (.of M.net M.spray) quiet
          chosen := by
            intro p w chose stored
            obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
            obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
            have was := (reads (H := H) SPRAY net fits payloads).stored (p := p) (x := x) (by rw [chose]; simp)
            have old : ¬Added policy x shown n a R p := by
              rintro ⟨_, _, _, _, _, _, _, _, _, _, _, none, _⟩
              exact was (by change (packets x p).map _ = _; rw [none]; rfl)
            obtain ⟨e, before', alike⟩ := T.same old e' now
            exact (chosen_kept M.net still.choosing (.of M.net M.spray) real'.store before' now alike).trans chose
          queued := fun p waits => .inl (old p waits)
          records := fun m _ p => .inl (M.records m p)
          content := by
            intro p
            by_cases new : Added policy x shown n a R p
            · obtain ⟨mod, div⟩ := numbered new
              exact .inr (.inr (.inr (.inl (unissued mod div.ge))))
            · exact .inl (T.content new)
          sends := alive
          carries := fun c inside timer => absurd timer.1 (body.untimed c inside)
          flies := body.flies }
      rw [rest']
      refine ⟨stateN.range range, real', ?_, ?_, on', ?_, issued', lining.step lined',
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
  have T' := T
  cases T with
  | idle _ _ nothing after same none' =>
    have silent' : ∀ p, ¬Added policy x shown n a R p := by
      rintro p ⟨_, _, _, _, _, _, _, _, _, _, _, none, now, _⟩
      have : packets shown p = packets x p := by simp only [packets, same]
      rw [this, none] at now; cases now
    obtain ⟨seq, seqEq⟩ : ∃ seq : U64, seq.val = R.cursor := by
      obtain ⟨s, rfl⟩ := row_of M.old
      exact ⟨s.next_origin_seq, rfl⟩
    refine finish (seq := seq) (rows := []) (r := (idleFrame image mid p R.queue bits a).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      (seqEq.trans start) ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun p new => absurd new (silent' p))
      fun c inside => absurd inside List.not_mem_nil
    · rw [show (switchPort (pathsOf fix.chosen) policy other).pick mid.kind p.rest a R.queue p.waiting = none from nothing]
      exact ⟨rfl, rfl⟩
    · rw [none', empty]; rfl
    · refine (decode_congr (R := Role H) (k := .switch) N (u := (storage fix.sent hosts).table x)
        (by rw [after]; exact .of (kept' .switch R oldRow))).trans ?_
      rw [after]
      simp only [decode, idleFrame, spent, p, bits, busyR, Option.toList_none]
    · rw [after, seqEq]; rfl
    · rw [after]; exact suits
    · change Clock p.rest (R.queue ++ []) (p.waiting ++ p.serving)
      have serving : p.serving = [] := by simp only [p, decode, busyR]; rfl
      rw [serving, List.append_nil, List.append_nil]; exact clock
    · exact behind
    · exact lined
    · intro i v _ _ _ _ none
      simp [idleFrame] at none
    · intro f is
      have picks : (switchPort (pathsOf fix.chosen) policy other).pick mid.kind p.rest a R.queue p.waiting = none := nothing
      simp only [framed, inputEq, picks, Option.bind_none, reduceCtorEq] at is
  | @serve i payload e link target arrival departure first cursor last way mid' frame _ _ picks at'' short after
      stored named store sent' novel table source choice path arrives departs started' prior send =>
    let v : Service := ⟨a, link, payload, target, e.descriptor.size_bytes, cursor, 0,
      bits.contains payload.val⟩
    obtain ⟨nxt, sent⟩ := service_sent (v := v) arrives departs send
    have wireless : blank = Plain.blank := alloc.vec.Vec.ext _ _ empty
    have whole : Batch a first Plain.blank ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt) last
        children := batch_append (wireless ▸ prior) (pair_batch sent)
    obtain ⟨keys, count, grown⟩ := batch_result whole
    replace grown : children.val = ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).map
        Recorded.event := by rw [grown]; rfl
    have ahead : (switchPort (pathsOf fix.chosen) policy other).ahead mid.kind p.rest p.waiting i a first =
        frame.map (·.1) := congrArg (Option.map _) sent'
    have picked : (switchPort (pathsOf fix.chosen) policy other).pick mid.kind p.rest a R.queue p.waiting = some i :=
      picks
    have framed' : framed (switchPort (pathsOf fix.chosen) policy other) before mid a first = frame.map (·.1) := by
      simp only [framed, inputEq, picked, Option.bind_some, ahead]
    have entry : (storage fix.sent hosts).table x payload.val = some (resident e) :=
      congrArg (Option.map resident) stored
    obtain ⟨agrees, lane, chose⟩ := known M.old at'' stored named
    have here : e.descriptor.id.val = payload.val := by rw [named]
    obtain rfl := chose choice
    obtain ⟨egress, linked, onward⟩ := way_link path
    rw [onNet] at linked onward
    obtain ⟨peer, forwards, channel⟩ := wired.onward agrees onward (by
      rw [here]
      exact ⟨x, before, trace, by rw [stored]; simp⟩) (by rw [here]; exact lane)
    have ours : link.source = a.target := source.trans here'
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
      rw [tables _ (List.mem_of_getElem? at''), bitsR, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
      exact ⟨fun bit => ⟨List.mem_of_getElem? at'', bit⟩, And.right⟩
    have markS : (reads SPRAY net fits payloads).mark shown payload.val = bits.contains payload.val := by
      rw [← bitS]
      change (packets shown payload.val).any _ = ((packets shown payload.val).map resident).any _
      cases packets shown payload.val <;> rfl
    have sentS : fix.sent .switch n.state_slot.val payload.val = bits.contains payload.val := by
      rw [← markS]
      exact sends { v.done departure with marked := v.marked }.event (by rw [grown]; simp [servicePair]) rfl
        owner.symm (by rw [input]; exact List.mem_of_getElem? at'')
    -- The control packet, if there is one.
    have control : ∀ f d, frame = some (f, d) → Added policy x shown n a R f.event.payload.val ∧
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
      have identity := made _ _ (show (packets shown f.event.payload.val).map _ = _ by rw [entered]; rfl)
        (unissued mod div.ge) ok.fits
      have known := listed.packet identity
      refine ⟨?_, by change (image.packetIdentity f.event.payload.val).kind.deliveryLane ≠ _; rw [known]; exact ok.lane⟩
      rw [ok.packet] at known ⊢
      exact ok.onward known
    have first' : ∀ f ∈ frame.map (·.1), SentFirst image mid a bits f := by
      intro f mem'
      obtain ⟨⟨f, d⟩, is, rfl⟩ := Option.map_eq_some_iff.mp mem'
      obtain ⟨new, entered, ok⟩ := control f d is
      refine ⟨by change EventProof.kind f.event.kind = _; rw [ok.kind]; rfl, ok.plain, fun held' => ?_, ok.away, ok.peer,
        (onward' f d is).2, (onward' f d is).1.2⟩
      rw [bitsR] at held'
      exact apart _ new .switch R oldRow (List.mem_append_left _ (List.mem_filter.mp held').1)
    have leaves : Leaves (k := mid.kind) image (switchPort (pathsOf fix.chosen) policy other) a first p R.queue bits i v
        departure arrival nxt (frame.map (·.1)) :=
      { parent := rfl, hop := rfl, at' := at''
        packet := ⟨e.sourceTime, { e.descriptor with ecn_marked := false }, seenAt, rfl,
          (way_congr rfl rfl).trans path⟩
        marked := rfl, sent := ⟨_, _, _, wireless ▸ prior, sent⟩, routed := routed }
    have cursorN : N.cursor = first.val + ((frame.map (·.1)).toList ++ servicePair v departure arrival nxt).length := by
      rw [after]; exact count
    have low : first.val < N.cursor := by rw [cursorN]; simp [servicePair]
    have restN : N.rest = policy.start p.rest p.waiting i a := by rw [after]; rfl
    refine finish (seq := first) (rows := (frame.map (·.1)).toList ++ servicePair v departure arrival nxt)
      (r := (serveFrame image mid p (started p (policy.start p.rest p.waiting i a) i cursor.val)
        R.queue bits i v departure arrival nxt (frame.map (·.1))).result)
      ⟨p, R.queue, bits, mem, owner, kindA, rfl, phase, silent, inputEq, unique, localMarks, rfl, ?_⟩
      (started'.symm.trans start) grown ?_ ?_ cursorN ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [picked]
      refine ⟨v, departure, arrival, nxt, ?_⟩
      dsimp only
      rw [ahead]
      exact ⟨leaves, first', rfl, rfl⟩
    · have ownKeys : ∀ e ∈ children.val, e.key.origin_node.val = id ∧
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
    · have wireN : ∀ p ∈ N.wire, p ∈ R.queue := by
        rw [after]
        intro p inside
        rcases List.mem_append.mp inside with inside | inside
        · exact List.mem_of_mem_eraseIdx inside
        · obtain rfl : p = payload.val := by simpa using inside
          exact List.mem_of_getElem? at''
      rw [decode_congr (R := Role H) (k := .switch) N (Same.of fun p inside => tables p (wireN p inside))]
      have marksN : (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) N).marked =
          remark bits payload.val := by
        rw [after]
        simp only [decode, Option.toList_some]
        rw [sentS, bitsR, ← remarked at'' unique, List.filter_append]
        congr 1
        rw [← bitsR, ← bitS, tables _ (List.mem_of_getElem? at'')]
        rfl
      have cursorL : N.cursor = cursor.val + 2 := by rw [after]; exact (sent_result sent).2.2.2.1
      have privateN : (decode (R := Role H) (k := .switch) ((storage fix.sent hosts).table x) N).privateState =
          started p (policy.start p.rest p.waiting i a) i cursor.val := by
        simp only [decode, restN, cursorL, started]
        rw [after]
        simp only [p, decode, List.eraseIdx_map, Option.toList_some, List.map_cons, List.map_nil,
          List.getElem?_map, at'', Option.map_some]
      refine RoleState.mk.injEq .. |>.mpr ⟨privateN, ?_, ?_, marksN⟩
      · change N.queue = R.queue.eraseIdx i
        rw [after]
      · change N.busy.toList = _
        rw [after]; rfl
    · rw [restN]; exact starts.keeps suits
    · change Clock (policy.start p.rest p.waiting i a) (R.queue.eraseIdx i ++ [payload.val])
        (p.waiting.eraseIdx i ++ p.waiting[i]?.toList)
      rw [seenAt]
      exact clock_served clock (starts.clock suits) at'' seenAt
    · change ∀ wfq, wfqOf (policy.start p.rest p.waiting i a) = some wfq → _
      exact fun wfq which => behind wfq ((starts.clock suits).symm.trans which)
    · change Lines (policy.start p.rest p.waiting i a) (cursor.val + 2) (p.waiting.eraseIdx i)
      rw [← (sent_result sent).2.2.2.1]
      refine ⟨starts.classes suits lined unique clock.named picks short ?_, lined.order.serve i (starts.order suits)⟩
      rw [started', count]; simp [servicePair]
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
          exact absurd (List.mem_append_left _ (eq ▸ waits)) (apart _ (control f d is).1 .switch R oldRow)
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
        rw [eq, T'.content fun new => apart _ new .switch R oldRow (List.mem_append_left _ (List.mem_of_getElem? at''))]
        exact SwitchArm.content_waits real (k := .switch) (R := R) oldRow (List.mem_of_getElem? at'') stored

end DispatchProof.SwitchReady
