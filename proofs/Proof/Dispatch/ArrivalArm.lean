import Proof.Dispatch.HostInjected

/-! # The arm of `host_packet_arrival`

The packet joins its host's queue, its constant-rate source makes the next packet,
and an idle transmitter wakes up. A TCP sender's first segment is not covered yet. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Arrival

variable {sentBits : SentBits}

/-- **How a packet arrives at its source**: it is stored and alive, it is data, its
    descriptor and CE bit are what the run fixed, and its course starts here. -/
structure Comes (x : Rust) (brings : Raw → Seen) (marks : Mark) (course : Course) (a : Raw)
    (e : StoreSpec.Entry image.PacketDescriptor) : Prop where
  stored : packets x a.payload.val = some e
  brings : brings a = some (e.sourceTime, unmarked e.descriptor)
  alive : e.resident.terminal = false
  data : kindOf e.descriptor.kind = .data
  marked : e.descriptor.ecn_marked = marks a
  first : (course a.payload.val).head? = some a.target.val

section

variable {x y : Rust} {t : scalar.HostTables} {slot : Usize} {a : Raw}
  {e : StoreSpec.Entry image.PacketDescriptor} {h h' state : image.HostState}
  {next : Option (image.PacketDescriptor × U64)} {look : SourceTick.Look} {port : scalar.HostPort}
  {before out : Children} {carried : Option Hops}

/-- What the call leaves of the run besides its packets and its hosts. -/
theorem Left.frame (E : Left x y t slot.val a e h h' state next look port before out)
    (table : x.hosts = .Table t) :
    y.local_node = x.local_node ∧ y.image = x.image ∧ y.spray = x.spray ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers = x.superseded_timers ∧ states y.hosts = (states x.hosts).set slot.val h' ∧
    hosts sentBits y = (hosts sentBits x).set slot.val (rowOf sentBits x slot.val h') ∧
    (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch := by
  obtain ⟨ps, sts, ⟨_, _, _, _, rfl⟩, set⟩ := E.fields
  have own : states (scalar.HostStore.Table { t with states := sts }) = (states x.hosts).set slot.val h' := by
    rw [table]; exact set
  refine ⟨rfl, rfl, rfl, rfl, rfl, own, hosts_set own ?_ rfl rfl, rfl⟩
  rw [table]; rfl

/-- The private rest of the new row is what the plan says. -/
theorem Left.rest (E : Left x y t slot.val a e h h' state next look port before out)
    (inv : SourceTick.Inv x.packets) (stored : packets x a.payload.val = some e)
    (away : a.payload.val ∉ h.queue.contents.map (·.val))
    (record : recordIn (recordsOf h.pfc) a.payload.val = carried) :
    (rowOf sentBits x slot.val h').rest =
      (plansFor sentBits x slot.val h a e.descriptor carried state next).rest := by
  have queue := E.seated (sentBits := sentBits) inv stored away carried
  have flows : ∀ f : event.FlowId, (h'.generators.val.any fun g => g.flow = f) = h.generators.val.any fun g => g.flow = f := by
    intro f
    have := congrArg (fun l : List event.FlowId => l.any fun g => g = f) E.flows
    simp only [List.any_map] at this
    exact this
  have records : shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc) = fun q =>
      if q = a.payload.val then carried else shown (h.queue.contents.map (·.val)) (recordsOf h.pfc) q := by
    funext q
    have mem : q ∈ h'.queue.contents.map (·.val) ↔ q = a.payload.val ∨ q ∈ h.queue.contents.map (·.val) := by
      rw [queue]
      have fits := seat_le (unmarked e.descriptor) a.key.time_ns.val
        ((h.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen)
      rw [List.length_map] at fits
      exact List.mem_insertIdx fits
    unfold shown
    rw [E.pfc]
    by_cases eq : q = a.payload.val
    · rw [if_pos eq, if_pos (mem.mpr (.inl eq)), eq, record]
    · rw [if_neg eq]
      exact if_congr (by rw [mem]; simp [eq]) rfl rfl
  simp only [plansFor, inject, decode, rowOf, row, E.erased, flows, records]

/-- **The call in rows.** -/
theorem Left.seats (E : Left x y t slot.val a e h h' state next look port before out)
    (real : Real (hostStorage sentBits) x) (table : x.hosts = .Table t)
    (stored : packets x a.payload.val = some e) (away : a.payload.val ∉ h.queue.contents.map (·.val))
    (mark : Bool) :
    Seats sentBits x y slot.val (rowOf sentBits x slot.val h) (rowOf sentBits x slot.val h')
      (plansFor sentBits x slot.val h a e.descriptor carried state next).join mark h.next_origin_seq
      (plansFor sentBits x slot.val h a e.descriptor carried state next).ops.length := by
  obtain ⟨whole, net, _, switches, _, _, own, switchRows⟩ := E.frame (sentBits := sentBits) table
  obtain ⟨_, _, _, _, count, _⟩ := E.sends (sentBits := sentBits) real.store stored carried
  have later : ∀ p ∈ ([] : List Nat) ++ (next.map (·.1.id.val)).toList, ∃ d time, next = some (d, time) ∧ d.id.val = p := by
    intro p mem
    cases next with
    | none => simp at mem
    | some q => exact ⟨q.1, q.2, rfl, by simpa [eq_comm] using mem⟩
  have made := (E.sources x.image [] (fun _ => none) rfl).made.2
  refine
    { old := row_at (by rw [table]; exact E.old), own := own, switches := switchRows
      same := ?_, start := rfl, whole := whole, single := fun s mem => real.single s (switches ▸ mem)
      store := E.inv, net := net, absent := fun p mem => ?_, enter := fun p mem => ?_
      kept := fun p old e' now => ?_ }
  · have busy : (rowOf sentBits x slot.val h').busy = (rowOf sentBits x slot.val h).busy := by
      simp only [rowOf, row, E.busy]
    have sent : (rowOf sentBits x slot.val h').sent = (rowOf sentBits x slot.val h).sent := by
      simp only [rowOf, row, E.busy]
    have departed : (rowOf sentBits x slot.val h').departed = (rowOf sentBits x slot.val h).departed := by
      simp only [rowOf, row, E.departed]
    have queue : (rowOf sentBits x slot.val h').queue = _ := E.seated (sentBits := sentBits) real.store stored away carried
    have cursor : (rowOf sentBits x slot.val h').cursor = _ := count
    rw [← queue, ← cursor, ← busy, ← sent, ← departed]
  · obtain ⟨d, time, is, rfl⟩ := later p mem
    exact (E.fresh d time is).1
  · obtain ⟨d, time, is, rfl⟩ := later p mem
    refine ⟨⟨d, some time.val, ⟨0, false⟩⟩, ?_, ?_, rfl⟩
    · rw [E.table, is]; simp [withNext, StoreSpec.Map.put]
    · rw [(made d time is).2.2.2.1]; simp [plansFor, inject]
  · have other : packets y p = StoreSpec.Map.put (packets x) a.payload.val
        { e with sourceTime := some a.key.time_ns.val } p := by
      rw [E.table]
      cases is : next with
      | none => rfl
      | some q =>
        have ne : p ≠ q.1.id.val := fun eq => old (by simp [plansFor, inject, is, eq])
        simp [withNext, StoreSpec.Map.put, ne]
    rw [other, StoreSpec.Map.put] at now
    split at now
    · rename_i eq; subst eq
      obtain rfl := Option.some.inj now
      exact ⟨e, stored, .refl _, rfl, rfl⟩
    · exact ⟨e', now, .refl _, rfl, rfl⟩

/-- The packet of the event is the only old packet that changes. -/
theorem Left.other (E : Left x y t slot.val a e h h' state next look port before out) {p : Nat}
    (old : p ∉ ([] : List Nat) ++ (next.map (·.1.id.val)).toList) :
    packets y p = StoreSpec.Map.put (packets x) a.payload.val { e with sourceTime := some a.key.time_ns.val } p := by
  rw [E.table]
  cases is : next with
  | none => rfl
  | some q =>
    have ne : p ≠ q.1.id.val := fun eq => old (by simp [is, eq])
    simp [withNext, StoreSpec.Map.put, ne]

end

/-- **The arm of a packet's arrival at its source**, for sources that are not TCP. -/
theorem arrival_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop} {brings : Raw → Seen}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (starts : ∀ {p q t u}, fix.identity p = some t → fix.identity q = some u → t.flow = u.flow →
      t.kind = .data → u.kind = .data → (course q).head? = (course p).head?)
    (dispatched : ∀ {x y n a old out}, d.ops.dispatch_into x n .HostPacketArrival a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧
        scalar.host.TransitionState.host_packet_arrival false x n a blank = ok (.Ok (), y, out))
    (tabled : ∀ {x s}, reached x s → ∃ t, x.hosts = .Table t)
    (room : ∀ {x s}, reached x s → TcpSend.size x < 2 ^ 30)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (comes : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacketArrival →
      ∃ e, Comes x brings fix.marks course a e)
    (plain : ∀ {x s} {a : Raw} {t e slot position header}, reached x s → x.hosts = .Table t →
      packets x a.payload.val = some e → SourceTick.Finds t slot e.descriptor.flow position →
      e.descriptor.kind ≠ .TcpData header)
    (made : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads false net fits payloads).timers x y s n .HostPacketArrival a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fix.identity p = some t)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads false net fits payloads).timers x y s n .HostPacketArrival a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostPacketArrival
      (Queues image (Injects brings fix.carried)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Injects brings fix.carried)) fix.marks .HostPacketArrival := by
  refine ⟨Queues.protocol ids oracle, ?_⟩
  intro x shown before n h' a old children slot this sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage sentBits) x := sync.valid.2.2.1
  have on := sync.valid.2.2.2.2.2.1
  have called : Call d image fix.marks (reads (H := Kept) false net fits payloads).timers x shown before n
      .HostPacketArrival a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler .HostPacketArrival = (.host, .packetArrival) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .PacketArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  obtain ⟨t, table⟩ := tabled there
  obtain ⟨e, came⟩ := comes there live.1 kindA
  obtain ⟨blank, empty, ran⟩ := dispatched ran
  obtain ⟨e', h, hN, state, next, look, port, stored, E⟩ := left real.store (room there) real.whole table own
    (fun e position header stored found => plain there table stored found) ran
  obtain rfl := Option.some.inj (came.stored.symm.trans stored)
  have arrives : Arrives (project fix.marks a) := .inr (congrArg kind kindA)
  -- The course of the packet starts here, so the packet is nowhere yet.
  have nowhere : ∀ m ∈ image.nodes, a.payload.val ∉ (before.localState m).wireCopies := by
    intro m declared inside
    obtain ⟨_, _, less⟩ := (on.flying _ live.1 arrives).2 m declared inside
    have first := came.first
    obtain ⟨rest, eq⟩ : ∃ rest, course a.payload.val = a.target.val :: rest := by
      cases c : course a.payload.val with
      | nil => rw [c] at first; cases first
      | cons b rest => rw [c] at first; exact ⟨rest, by rw [Option.some.inj first]⟩
    change (course a.payload.val).idxOf m.id < (course a.payload.val).idxOf a.target.val at less
    rw [eq, List.idxOf_cons_self] at less
    exact Nat.not_lt_zero _ less
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  have recordN : recordIn (recordsOf h.pfc) a.payload.val = fix.carried a.payload.val a.target.val := by
    have := run.flying there _ live.1 arrives _ mem owner
    have at' : (states x.hosts)[n.state_slot.val]? = some h := by rw [table]; exact E.old
    have here : HostArm.held x (descriptor n) a.payload.val = recordIn (recordsOf h.pfc) a.payload.val := by
      simp only [HostArm.held, kindN, place, at', Option.bind_some]
    rw [← here, ← owner]; exact this
  let slotU : Usize := UScalar.cast .Usize n.state_slot
  have cast : slotU.val = n.state_slot.val := by simp [slotU]
  rw [← cast] at E place slotted
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  let R := rowOf sentBits x slotU.val h
  have oldR : ((hostStorage sentBits).rows x .host)[slotU.val]? = some R := row_at (by rw [table]; exact E.old)
  have here : before.localState ⟨id, .host, slotU.val⟩ =
      decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := input read oldR
  have away : a.payload.val ∉ h.queue.contents.map (·.val) := by
    have := nowhere _ mem
    rw [here] at this
    exact fun waits => this (List.mem_append_left _ waits)
  have record' : recordIn (recordsOf h.pfc) a.payload.val = fix.carried a.payload.val a.target.val := recordN
  obtain ⟨whole, netY, sprayY, switches, timers, own', _, _⟩ := E.frame (sentBits := sentBits) table
  obtain ⟨rows, last, batch, wires, count, brought, sent⟩ :=
    E.sends (sentBits := sentBits) real.store came.stored (fix.carried a.payload.val a.target.val)
  have seats := E.seats (sentBits := sentBits) (carried := fix.carried a.payload.val a.target.val) real table
    came.stored away (fix.marks a)
  have rest := E.rest (sentBits := sentBits) real.store came.stored away record'
  have wake := E.woken (sentBits := sentBits) (carried := fix.carried a.payload.val a.target.val)
  have sources : Sources R.rest a (unmarked e.descriptor) state next := by
    have := E.sources x.image R.rest.segments R.rest.records rfl
    have index : R.rest.index = t.indices.val[slotU.val]? := by
      change (indices x.hosts)[slotU.val]? = _
      rw [table]; rfl
    rw [← index] at this
    exact this
  have more := sources.made
  have identity : ∀ p f, packets x p = some f → fix.identity p = some (factsOf f.descriptor) := fun p f at' =>
    run.known there p _ (by simp [reads, at'])
  have still := run.still there
  have lengths : R.rest.net.nodes.val.length = image.nodes.length := by
    change x.image.nodes.val.length = _
    rw [still.1]; exact nodes
  have low : id < image.nodes.length := small _ mem
  -- The next packet: its id, its place in the table and what the run fixed for it.
  have later : ∀ p ∈ ([] : List Nat) ++ (next.map (·.1.id.val)).toList, ∃ d time, next = some (d, time) ∧ d.id.val = p ∧
      packets shown p = some ⟨d, some time.val, ⟨0, false⟩⟩ ∧
      p % image.nodes.length = id ∧ p / image.nodes.length = h.next_payload_seq.val ∧
      state.next_payload_seq.val = h.next_payload_seq.val + 1 := by
    intro p inside
    cases is : next with
    | none => rw [is] at inside; simp at inside
    | some q =>
      obtain ⟨d, time⟩ := q
      obtain rfl : p = d.id.val := by rw [is] at inside; simpa using inside
      obtain ⟨grown, _, _, _, nodes', length, issue⟩ := more.2 d time is
      obtain ⟨l, r⟩ := cursor_refines _ _ _ _ issue (by rw [length, lengths, ← owner]; exact low)
      rw [length, lengths] at l r
      exact ⟨d, time, rfl, rfl, by rw [E.table, is]; simp [withNext, StoreSpec.Map.put], l.trans owner.symm, r, grown⟩
  have unissued : ∀ p ∈ ([] : List Nat) ++ (next.map (·.1.id.val)).toList,
      ¬Below image (reads (H := Kept) false net fits payloads).counter before p := by
    intro p inside below
    obtain ⟨_, _, _, _, _, l, r, _⟩ := later p inside
    have := below _ mem l.symm
    rw [here, r] at this
    exact Nat.lt_irrefl _ this
  have fixed : ∀ p ∈ ([] : List Nat) ++ (next.map (·.1.id.val)).toList, ∀ f, packets shown p = some f →
      fix.identity p = some (factsOf f.descriptor) := fun p inside f at' =>
    made there called p _ (by simp [reads, at']) (unissued p inside)
  have issuedA : a.payload.val ∉ ([] : List Nat) ++ (next.map (·.1.id.val)).toList := by
    intro inside
    obtain ⟨d, time, is, eq, _⟩ := later _ inside
    exact (E.fresh d time is).2 eq
  have waitsOld : ∀ p ∈ h.queue.contents.map (·.val), p ∉ ([] : List Nat) ++ (next.map (·.1.id.val)).toList := by
    intro p waits inside
    refine unissued p inside (sync.valid.2.2.2.2.2.2.2.1.held _ mem p ?_)
    rw [here]
    exact List.mem_append_left _ waits
  have entryA : packets shown a.payload.val = some { e with sourceTime := some a.key.time_ns.val } := by
    rw [E.other issuedA]; simp [StoreSpec.Map.put]
  have entryO : ∀ p, p ∉ ([] : List Nat) ++ (next.map (·.1.id.val)).toList → p ≠ a.payload.val →
      packets shown p = packets x p := by
    intro p old ne
    rw [E.other old]; simp [StoreSpec.Map.put, ne]
  refine Seats.shown (plan := plansFor sentBits x slotU.val h a e.descriptor (fix.carried a.payload.val a.target.val) state next)
    seats ?apart (filled there) owned ids distinct run.quiet told buf held rest' sync wf live mem owner role
    ?event (by simp [kindA]) (by simp [kindA]) (fun _ => .inl kindA) ?arrives ?order ?grows ?new ?counted rfl brought ?own ?again
    ?starts ?home (run.booked there) empty batch wires ?does wake rest ?waiting timers still (KeepsPaths.of netY sprayY)
    ?fit ?queued ?records stays
  case apart =>
    refine ⟨fun p old => ?_, fun p f old at' gone => ?_⟩
    · by_cases eq : p = a.payload.val
      · exact .inr (eq ▸ nowhere)
      · exact .inl (congrArg (Option.map resident) (entryO p old eq))
    · by_cases eq : p = a.payload.val
      · subst eq
        obtain rfl := Option.some.inj (entryA.symm.trans at')
        exact absurd (came.alive.symm.trans gone) (by simp)
      · exact .inl ⟨f, (entryO p old eq).symm.trans at', gone⟩
  case event =>
    intro _
    have data : (image.packetIdentity a.payload.val).kind = .data := by
      rw [listed.packet (identity _ e came.stored)]; exact came.data
    refine ⟨?_, .inl ⟨by simp [EventProof.wire, kindA, kind], data⟩⟩
    change (image.packetIdentity a.payload.val).kind.carriesMark
    rw [data]; simp [PacketKind.carriesMark]
  case arrives =>
    refine fun _ => ⟨⟨_, entryA, came.alive⟩, ?_⟩
    change ((packets x a.payload.val).map resident).any Resident.marked = _
    rw [came.stored, ← came.marked]; rfl
  case order =>
    have fits := seat_le (unmarked e.descriptor) a.key.time_ns.val
      ((h.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen)
    rw [List.length_map] at fits
    change (List.insertIdx _ _ _).Perm (h.queue.contents.map (·.val) ++ [a.payload.val] ++ [])
    rw [List.append_nil]
    exact (List.perm_insertIdx _ _ fits).trans (List.perm_append_singleton ..).symm
  case grows => rw [rest]; exact more.1
  case new =>
    change (([] : List Nat) ++ (next.map (·.1.id.val)).toList).Nodup
    cases next <;> simp
  case counted =>
    intro p inside
    obtain ⟨_, _, _, _, _, l, r, grown⟩ := later p inside
    refine ⟨l, le_of_eq r.symm, ?_⟩
    rw [rest, r]
    change _ < state.next_payload_seq.val
    omega
  case own =>
    intro r inside
    obtain ⟨target, plain, kind | kind⟩ := sent r inside
    · exact ⟨target, plain, .inl kind⟩
    · exact ⟨target, plain, .inr (.inr (.inr kind))⟩
  case again =>
    intro r inside _ _ books
    have := And.left books
    obtain ⟨_, _, k | ⟨k, _⟩⟩ := sent r inside <;>
      simp [Recorded.wire, EventProof.wire, k, kind] at this
  case starts =>
    intro p inside
    obtain ⟨d, time, is, eq, at', _⟩ := later p inside
    obtain ⟨_, flow, kind, _⟩ := more.2 d time is
    have first := starts (identity _ e came.stored) (fixed p inside _ at') flow.symm came.data
      (by simp [factsOf, kind, kindOf])
    rw [came.first] at first
    rw [owner]
    exact List.mem_of_mem_head? first
  case home =>
    intro _ books
    have := books.1
    simp [EventProof.wire, kindA, kind] at this
  case does =>
    rw [here]
    exact ⟨_, _, state, next, came.brings, sources, rfl⟩
  case waiting =>
    change List.insertIdx _ _ _ = (List.insertIdx _ _ _).map _
    rw [List.map_insertIdx]
    congr 1
    · refine List.map_congr_left fun p waits => ?_
      change ((packets x p).map resident).map Resident.seen = ((packets shown p).map resident).map Resident.seen
      rw [entryO p (waitsOld p waits) fun eq => away (eq ▸ waits)]
    · change _ = ((packets shown a.payload.val).map resident).map Resident.seen
      rw [entryA]; rfl
  case fit =>
    intro p inside f at'
    exact sized there called p _ (by simp [reads, at']) (unissued p inside)
  case queued =>
    intro p inside
    obtain rfl : p = a.payload.val := by simpa [plansFor, inject, Join.own] using inside
    refine ⟨⟨_, entryA, ?_⟩, ?_⟩
    · simp [Facts.travels, factsOf, came.data, PacketKind.deliveryLane]
    · unfold chosenPath decodes
      rw [entryA]
      simp [Result.match.ok]
  case records =>
    intro m _ p
    left
    refine held_host (slot := slotU.val) (t := h) (t' := hN) (by rw [table]; exact E.old) own' switches fun _ _ => ?_
    rw [E.pfc]

end DispatchProof.HostArm
