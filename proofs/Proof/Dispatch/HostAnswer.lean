import Proof.Dispatch.HostJoin
import Proof.Dispatch.Answers

/-! # An arrival at a host, from the shipped state to the run

`Seats.answers` is the run-level half of `host_remote_arrival`, once for all its
branches. A branch supplies its host row (`Seats`), its protocol step and its rows. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits} {x y : Rust} {R N : Row Kept} {seq : U64}
  {image : SimulationImage (family (Role Kept))} {before : MachineState (family (Role Kept))}
  {id place : Nat}

/-- **What a call records at an arrival**, and what it injects (`Drives`). If the packet of the event ends here, it is recorded first, with
    its CE bit. Then come the packets `ds` that join the queue. -/
def Booking (SPRAY : Bool) (image : SimulationImage (family (Role Kept))) (x y : Rust) (a : Raw) (mark : Bool) (marked : List Nat)
    (plan : Plan Kept) : Prop :=
  ∃ (e : StoreSpec.Entry RustTime.image.PacketDescriptor) (ds : List RustTime.image.PacketDescriptor),
    (plan.ends ≠ none → packets x a.payload.val = some e ∧
      Trace.descriptor kindOf e.descriptor = arrivalRecord image a mark) ∧
    Completion.Wrote (plan.ends.toList.map (.arrived e.descriptor a.key) ++ ds.map .sourced) x y ∧
    ds.map (Trace.descriptor kindOf) = plan.join.sourced image a mark marked ∧ SwitchArm.Drives SPRAY x y a.payload ds

/-- These are the records of the event in the model. -/
theorem answered_notes {n : NodeDescriptor} {a : Raw} {mark : Bool} {start : Nat} {p : Private (Role Kept n.kind)}
    {busy : Option Nat} {marked : List Nat} {plan : Plan (Role Kept n.kind)} {timer : Option ArmedTimer}
    {d : RustTime.image.PacketDescriptor} {ds : List RustTime.image.PacketDescriptor}
    (ends : plan.ends ≠ none → Trace.descriptor kindOf d = arrivalRecord image a mark)
    (same : ds.map (Trace.descriptor kindOf) = plan.join.sourced image a mark marked) :
    Ledger.notes kindOf (plan.ends.toList.map (.arrived d a.key) ++ ds.map .sourced) =
      (answered image a mark start p busy marked plan timer).notes := by
  unfold TransitionResult.notes answered
  cases which : plan.ends with
  | none =>
    simp only [Option.toList_none, List.map_nil, List.nil_append]
    rw [notes_sourced, same]; rfl
  | some e =>
    have eq := ends (by rw [which]; nofun)
    have size : d.size_bytes.val = (image.wirePacket (wire a mark)).sizeBytes := congrArg PacketDescriptor.sizeBytes eq
    have id' : d.id.val = a.payload.val := congrArg PacketDescriptor.id eq
    have rest := notes_sourced (classify := kindOf) ds
    unfold Ledger.notes at rest ⊢
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.foldr_cons]
    rw [rest]
    simp only [Ledger.Entry.note, eq, size, id', same]
    rfl

/-- Even with senders that can replace a timer on their own turn,
    a link arrival must satisfy the feedback rule. -/
theorem arrival_timer {n : NodeDescriptor} {e : Event} {input : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind} (remote : e.kind = .remoteArrival)
    (action : TimerAction image n e input r) : FeedbackTimerEffect image n e input r := by
  unfold TimerAction at action
  split at action
  · exact action
  rcases action with reply | tick
  · exact reply
  unfold TickTimerEffect at tick
  split at tick
  · contradiction
  obtain ⟨_, _, _, _, _, _, _, _, sender⟩ := tick
  split at sender <;> simp [remote] at sender

/-- **From `Seats` to D1g's interface**, for the body `Answers`. The proof follows
    `Seats.shown`. New here are an echo, which may carry the event's bit, and the
    released timer `req`. `timed` comes from the run (`InRun.released`). No row is the arrival of a new packet at its source: a later packet comes with a timer. -/
theorem Seats.answers {A Y : Type} {d : Driver A Rust Y} {replies : Replies (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {h : model.TransitionHandler} {a : Raw} {children blank : Children} {last : U64} {rows : List Recorded}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {plan : Plan Kept}
    {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (E : Seats sentBits x y place R N plan.join (marks a) seq plan.ops.length)
    (apart : Apart sentBits image x y before plan.join) (filled : Filled sentBits image x)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival → marks e = false)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, kind a.kind)) (event : EventMarkValid image (wire a (marks a)))
    (remote : a.kind = .RemoteArrival) (stays : plan.join.stays = false) (soon : ∀ r ∈ rows, r.event.kind ≠ .PacketArrival)
    (order : plan.join.queue.Perm (R.queue ++ plan.join.own a ++ plan.join.fresh))
    (grows : R.rest.payloads ≤ N.rest.payloads) (new : (plan.join.fresh ++ plan.join.later).Nodup)
    (counted : ∀ p ∈ plan.join.fresh ++ plan.join.later, p % image.nodes.length = id ∧
      R.rest.payloads ≤ p / image.nodes.length ∧ p / image.nodes.length < N.rest.payloads)
    (echo : ∀ p ∈ plan.join.echo, p ∈ plan.join.fresh ∧
      (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
      (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow)
    (brought : rows.filterMap plan.join.brings = plan.join.later)
    (own : ∀ r ∈ rows, plan.join.Here image a r)
    (again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r')
    (starts : ∀ p ∈ plan.join.fresh ++ plan.join.later, id ∈ course p)
    (booked : Booked image (counters payloads) before)
    (carried : ∀ b ∈ before.pending, Books image b → ∃ u, content x b.payload = some u ∧ ForLater u)
    (empty : blank.val = []) (batch : Batch a seq blank rows last children)
    (wires : rows.map Recorded.wire = emits a seq.val plan.ops)
    (does : replies .host (before.localState ⟨id, .host, place⟩) a plan timer)
    (request : Request req (wire a (marks a)) timer)
    (timed : ∀ {seq rows req r}, r.supersededTimer = timer → Replied image replies h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r → TimerUpdateValid image ⟨id, .host, place⟩
        (project marks a) (before.localState ⟨id, .host, place⟩) r before.pending)
    (wake : N.wake = plan.wake) (rest : N.rest = plan.rest)
    (waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table y p).map Resident.seen)
    (timers : y.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x) (paths : PreservesPaths x y)
    (noted : ∀ p, Noted y p → Noted x p ∨ p ∈ plan.join.queue)
    (renewed : Renewed R.rest N.rest) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts)
    (segments : Segments net y.tcp_sent_segments)
    (shows : ∀ p, p ∉ plan.join.fresh ++ plan.join.later → content y p = content x p ∨ p ∈ R.queue ∨
      Arrives (wire a (marks a)) ∧ a.payload.val = p ∨ ¬Below image (counters payloads) before p ∨
      (plan.join.stays = true ∨ Books image (wire a false) ∧
        ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire → r.event.payload.val ≠ p) ∧ a.payload.val = p)
    (fit : ∀ p ∈ plan.join.fresh ++ plan.join.later, ∀ e, packets y p = some e → fits (factsOf e.descriptor))
    (laters : ∀ r ∈ rows, r.event.kind = .PacingTimer → r.event.payload.val ∈ plan.join.later →
      Deferred (image.packetIdentity r.event.payload.val).kind ∧
        ∀ e, packets y r.event.payload.val = some e → e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify)
    (queued' : ∀ p ∈ plan.join.own a ++ plan.join.fresh,
      (∃ e, packets y p = some e ∧ (factsOf e.descriptor).travels) ∧ chosenPath SPRAY y p ≠ none)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held y m p = HostArm.held x m p ∨
      m = ⟨id, .host, place⟩ ∧
        (p ∈ plan.join.queue ++ R.busy.toList ∨ Arrives (wire a (marks a)) ∧ a.payload.val = p))
    (now : ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns) (over : content y a.payload.val = none)
    (logs : HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) before p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ plan.join.queue)
    (stays' : ∀ {seq rows req r}, Answers image replies h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image course (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before))
    {source : Nat → Option CutSource}
    (call : Uncut image net course source x y before ⟨id, .host, place⟩ marks a children)
    (names : ∀ o ∈ plan.ops, o.kind = .TxReady →
      o.payload.val ∈ plan.join.queue ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (trimmed : plan.ends = some .Trimmed ↔ (image.wirePacket (wire a (marks a))).kind = .roceTrimmed)
    (silent : plan.ends = some .Trimmed → plan.join.echo = [])
    (mode : (reads (H := Kept) SPRAY net fits payloads).mode)
    (books : Booking SPRAY image x y a (marks a)
      ((before.localState ⟨id, .host, place⟩).marked) plan) :
    ∃ seq rows req r, Shown buf image (Answers image replies) marks before x y ⟨id, .host, place⟩ h a children
      seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, ⟨lining, copies⟩, _⟩ := sync.valid
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  obtain rfl : blank = noChildren := alloc.vec.Vec.ext _ _ empty
  have count : rows.length = plan.ops.length := by
    have := congrArg List.length wires
    simpa [emits] using this
  have grown : children.val = rows.map Recorded.event := by
    rw [(batch_result batch).2.2]; rfl
  have read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := read mid mem
    change ((hostStorage sentBits).rows x .host)[place]?.map _ = _ at this
    rw [E.old] at this
    exact (Option.some.inj this).symm
  let result := answered image (n := mid) a (marks a) seq.val (before.localState mid).privateState R.busy
    ((before.localState mid).marked) plan timer
  have after : result.nextState =
      hostAfter (before.localState mid) ((hostStorage sentBits).table y) a (marks a) R N plan.join := by
    have cursor : N.cursor = seq.val + plan.ops.length := by rw [E.same]; rfl
    simp only [result, answered, queued, hostAfter, waiting, wake, rest, cursor]
  have phases : ∀ row ∈ rows, row.event.key.phase.val = eventPhase (kind row.event.kind) := by
    intro row inside
    have there : row.wire ∈ emits a seq.val plan.ops := wires ▸ List.mem_map_of_mem inside
    obtain ⟨i, fits', eq⟩ := List.mem_mapIdx.mp there
    have one := congrArg (fun e : DaysExecutor.Event => e.key.phase) eq
    have two := congrArg (fun e : DaysExecutor.Event => e.kind) eq
    change eventPhase _ = row.event.key.phase.val at one
    change kind _ = kind row.event.kind at two
    rw [← one, two]
  have settled := E.settles (SPRAY := SPRAY) (net := net) (fits := fits) (r := result) (course := course)
    (rows := rows) (image := image) apart real filled owned ids distinct wf.1 read sound on issued booked carried mem owner
    live.1 event (by simp [remote]) (by simp [stays]) (by simp [stays]) order grows new counted
    (fun p there => ⟨(echo p there).1, remote, (echo p there).2⟩) brought (fun r there => .inl (own r there)) again phases
    (fun r inside is => by
      obtain ⟨_, _, k | ⟨k, _⟩ | k | ⟨_, later⟩⟩ := own r inside
      · rw [is] at k; cases k
      · rw [is] at k; cases k
      · rw [is] at k; cases k
      · exact absurd is (soon r inside)) starts (by simp [stays]) (.none own) after
    wires.symm still paths noted renewed flag form segments shows fit laters queued' records (wakes_now wires now)
    (fun _ _ alive => absurd over alive) logs
  have start : seq.val = cursorAt (hostStorage sentBits) image x id := by
    refine Eq.trans ?_ (cursorAt_declared (S := hostStorage sentBits) ids range mem).symm
    have at3 := E.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, E.start]
  have first : seq.val = before.nextOriginSeq id := start.trans (congrFun sync.cursor id)
  have later : ∀ row ∈ rows, a.key.time_ns.val ≤ row.event.key.time_ns.val ∧
      row.event.key.origin_node.val = id ∧ seq.val ≤ row.event.key.origin_seq.val := by
    intro row inside
    obtain ⟨node, low, less⟩ := keyed rows seq.val (batch_result batch).1 row inside
    refine ⟨?_, node.trans owner.symm, low⟩
    rcases less with less | ⟨same, _⟩
    · exact Nat.le_of_lt less
    · exact Nat.le_of_eq same
  have marked' : ∀ row ∈ rows, marks row.event = row.marked := by
    intro row inside
    obtain ⟨_, unmarked, how⟩ := own row inside
    rw [unmarked]
    rcases how with k | ⟨k, _⟩ | k | ⟨k, brings⟩
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · exact absurd k (soon row inside)
  have unissued : ∀ p ∈ plan.join.fresh ++ plan.join.later, ¬Below image (counters payloads) before p := by
    refine fun p new below => ?_
    have := below mid mem (counted p new).1.symm
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr (counted p new).2.1)
  have order' := E.order call ids mem owner on issued (by rw [here]; rfl) settled.joins unissued carried
    (fun on => by rw [stays] at on; cases on) grown marked' (batch_result batch).1
    (wakes_name (named := fun p => p ∈ plan.join.queue ∨ (image.packetIdentity p).kind ≠ .data) wires names)
  have replied : Replied image replies h mid a (marks a) (before.localState mid) seq rows req result :=
    ⟨(before.localState mid).privateState, R.queue, R.busy, (before.localState mid).marked, _, _, plan, timer,
      { member := mem, owner := owner, host := rfl, branch := role, remote := remote
        request := request, event := event, read := by rw [here, decode_host (host_layout E.old)]
        once := by
          have := sound.copies mid mem
          rw [here, decode_host (host_layout E.old)] at this; exact this
        valid := sound.marks mid mem
        absent := by
          have := sound.coming _ live.1 (.inl (by change kind a.kind = _; rw [remote]; rfl)) mid mem owner
          rw [here, decode_host (host_layout E.old)] at this; exact this
        does := does, joins := settled.joins, copies := order', trimmed := trimmed, silent := silent
        sent := ⟨last, children, batch⟩, wires := wires, result := rfl }⟩
  have body : Answers image replies h mid a (marks a) (before.localState mid) seq rows req result :=
    ⟨replied, arrival_timer (by change kind a.kind = _; rw [remote]; rfl) (timed rfl replied).1⟩
  refine ⟨seq, rows, req, result, ⟨body, start, grown, marked', ?_, ?_, ?_, ?_, fun sees => ?_, ?_⟩⟩
  rotate_right
  · obtain ⟨e, ds, arrives, wrote, same, drives⟩ := books
    have came : (project marks a).kind = .remoteArrival := by change kind a.kind = _; rw [remote]; rfl
    change SwitchArm.Drew x y _ ((plan.ends.toList.map fun _ => arrivalRecord image a (marks a)) ++ plan.join.sourced image a (marks a) _)
    rw [← same]
    refine drives.drew rfl (fun live => mode (still.sprays ▸ live)) (fun q mem => ?_) (fun _ d inside eq => ?_)
      fun is => by rw [came] at is; cases is
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; exact ⟨rfl, .inl came⟩
    · have there : d.id.val ∈ plan.join.fresh := by
        have := congrArg (List.map PacketDescriptor.id) same
        simp only [Join.sourced, Join.own, stays, Bool.false_eq_true, ite_false, List.nil_append, List.map_map] at this
        have inside := List.mem_map_of_mem (f := PacketDescriptor.id ∘ Trace.descriptor kindOf) inside
        rw [this] at inside
        obtain ⟨p, is, eq⟩ := List.mem_map.mp inside
        exact (show p = d.id.val from eq) ▸ is
      have low := counted _ (List.mem_append_left _ there)
      rw [eq] at low
      have below := issued.flying _ live.1 (.inl came) mid mem low.1.symm
      rw [here] at below
      exact absurd below (Nat.not_lt.mpr low.2.1)
  rotate_right
  · obtain ⟨e, ds, arrives, wrote, same, _⟩ := books
    refine E.reports (e := project marks a) sees wf (.of (answered_notes (fun ends => (arrives ends).2) same)) wrote (fun p inside => ?_)
      (fun c inside is => ?_) (fun on p inside => ?_) fun q inside old e' now on => ?_
    · exact unissued_free wf sound issued (unissued p inside)
    · rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact own_calm (.inl (own row there)) is
    · refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ (echo p inside).1)), rfl, ?_⟩
      simp [recordOf, PacketIdentity.toDescriptor, Join.bit, on, inside]
    · rcases List.mem_append.mp inside with parent | new
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp parent
        have ends : plan.ends ≠ none := by intro none'; rw [none'] at parent; cases parent
        obtain ⟨stored, is⟩ := arrives ends
        obtain ⟨e0, was, _, bit, _⟩ := E.kept _ old e' now
        obtain rfl := Option.some.inj (was.symm.trans stored)
        have mark : e0.descriptor.ecn_marked = marks a := congrArg PacketDescriptor.ecnMarked is
        exact ⟨_, inside, rfl, mark.symm.trans (bit.symm.trans on)⟩
      · obtain ⟨p, which, rfl⟩ := List.mem_map.mp new
        rw [Join.own, stays] at which
        exact absurd (List.mem_append_left _ which) old
  · rw [held]
    exact timers
  · change Model.arena (hostStorage sentBits) y = _
    rw [settled.wrote.arena, settled.written]; rfl
  · refine settled.wrote.cursor owned ids range mem ?_
    rw [E.same, count]; rfl
  · rw [rest']
    have remote' : (project marks a).kind = .remoteArrival := by change kind a.kind = _; rw [remote]; rfl
    have late : ∀ c ∈ result.children, a.key.time_ns.val ≤ c.key.timeNs := fun c inside => by
      rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact (later row there).1
    have quiet' : ∀ c ∈ result.children, c.kind ≠ .txComplete := fun c inside => by
      rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact own_calm (.inl (own row there))
    refine ⟨settled.wrote.range range, settled.real, ?_, ?_, settled.moves.course, ?_, settled.moves.issued,
      ⟨lining.step trivial, E.copied copies wf.1 live.1 (fun is => by rw [remote'] at is; cases is) late quiet'
        fun p new => unissued_free wf sound issued (unissued p new)⟩, stays' body first grown marked'
        (timers.trans (by
          have idle : x.superseded_timers.val = [] := sync.valid.1
          rw [idle, List.nil_append])) settled.stores settled.moves⟩
    · intro r inside; exact fine r (E.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (body.effects before (timed rfl replied)).wire settled.keeps
    · refine ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, late⟩

end DispatchProof.HostArm
