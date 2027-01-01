import Proof.Round.End.Adds
import Proof.Round.End.Totals
import Proof.Round.Turn
import Proof.Round.Code.Events

/-! # `gather` collects the last state of the serial engine

The proof of `Gathers`. `AddsAll` says what the LPs add, and `Last` says that the LPs together are the serial engine. Each LP belongs to one node of the image, so each event,
each host, each switch and each flow is at one LP. A packet of the serial engine that has not ended waits at an LP, or a pending event of an LP brings it, or an LP pins it
(`Last.holder`), so `gather` finds it in use there. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (choiceOf ledger retainedIn)
open DispatchProof.Resumed (segments)
open StoreProof (storeMap payloadOf storeView specOf)

variable {H M A : Type} {c : Containers H M A} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g : State} {pending : List Event} {z : Node → Seat}
  {lps : List (cpu.CpuLp H M)}

namespace Last

theorem lp (L : Last c left pin o g pending z lps) {n : Node} (mem : n ∈ g.image.nodes.val) : ∃ lp ∈ lps, lp.node = n :=
  List.mem_map.mp (L.nodes.mem_iff.mpr mem)

theorem node (L : Last c left pin o g pending z lps) {lp : cpu.CpuLp H M} (mem : lp ∈ lps) : lp.node ∈ g.image.nodes.val := L.nodes.mem_iff.mp (List.mem_map_of_mem mem)

theorem once (L : Last c left pin o g pending z lps) : g.image.nodes.val.Nodup := .of_map _ L.ids

theorem same (L : Last c left pin o g pending z lps) {n k : Node} (mn : n ∈ g.image.nodes.val) (mk : k ∈ g.image.nodes.val) (id : n.id.val = k.id.val) : n = k :=
  List.inj_on_of_nodup_map L.ids mn mk (UScalar.eq_of_val_eq id)

/-- What all LPs have is what all nodes have. -/
theorem deals (L : Last c left pin o g pending z lps) {α : Type} (f : Node → State → List α) :
    (lps.flatMap fun lp => f lp.node lp.transitions).Perm (g.image.nodes.val.flatMap fun n => f n (z n).state) := by
  refine .trans (.of_eq ?_) (L.nodes.flatMap_right fun n => f n (z n).state)
  rw [List.flatMap_map]
  exact List.flatMap_congr fun lp mem => by rw [(L.lps lp mem).1]

/-! ## Where a packet is -/

/-- The packets that wait at a node are at the port of its LP. -/
theorem waits (L : Last c left pin o g pending z lps) {n : Node} (mem : n ∈ g.image.nodes.val) (some' : n.kind = .Switch → vec (z n).state.switch_states 0 ≠ none) {q : Nat} (line : q ∈ lines g n) :
    q ∈ waiting (z n).state ∨ q ∈ queued (z n).state := by
  have P := L.whole.part n mem
  unfold lines at line
  cases kind : n.kind with
  | Host =>
    simp only [kind] at line
    obtain ⟨s, is⟩ := Option.ne_none_iff_exists'.mp (L.whole.seated n mem kind)
    rw [seat_state (P.hosts s is)] at line
    left; unfold waiting; rw [is]; exact line
  | Switch =>
    simp only [kind] at line
    obtain ⟨w, is⟩ := Option.ne_none_iff_exists'.mp (some' kind)
    rw [P.switches w is] at line
    right; unfold queued; rw [is]; exact line

/-- **An LP has each packet of the serial engine**, and has a use for it. -/
theorem holder (L : Last c left pin o g pending z lps) (firsts : ∀ n ∈ g.image.nodes.val, n.kind = .Switch → vec (z n).state.switch_states 0 ≠ none)
    {q : Nat} {x : Entry} (here : packets g q = some x) : ∃ n ∈ g.image.nodes.val, ∃ y, packets (z n).state q = some y ∧
    x.descriptor = y.descriptor ∧ (pin n q ∨ (∃ e ∈ (z n).events, e.payload = q) ∨ q ∈ waiting (z n).state ∨ q ∈ queued (z n).state) := by
  obtain ⟨s, at'⟩ := L.settled.every q x here (L.live q x here)
  have exact' {n y} (mem : n ∈ g.image.nodes.val) (has : packets (z n).state q = some y) (rest : y.resident.transmitters = 0) : x.descriptor = y.descriptor := by
    obtain ⟨_, eq, copy⟩ := ((L.whole.part n mem).held q).copy y has
    cases here.symm.trans eq
    exact (copy.exact rest).1
  cases s with
  | line i =>
    obtain ⟨n, mem, _, line⟩ := at'
    have line := L.waits mem (firsts n mem) line
    have : ∃ y, packets (z n).state q = some y ∧ y.resident.transmitters = 0 := by
      rcases line with line | line
      · obtain ⟨_, y, _, has, rest, _⟩ := ((L.whole.part n mem).held q).waits line
        exact ⟨y, has, rest⟩
      · exact (L.whole.part n mem).rests q line
    obtain ⟨y, has, rest⟩ := this
    exact ⟨n, mem, y, has, exact' mem has rest, .inr (.inr line)⟩
  | way e =>
    obtain ⟨due, brings, rfl⟩ := at'
    obtain ⟨n, mem, id⟩ := L.settled.known e due
    have inside : e ∈ (z n).events := by rw [L.whole.events n mem]; exact List.mem_filter.mpr ⟨due, decide_eq_true ⟨id.symm, nofun⟩⟩
    obtain ⟨y, has⟩ := Option.ne_none_iff_exists'.mp (L.whole.brought n mem e inside brings)
    have quiet := L.settled.quiet e due (brings.imp_right fun h => h.imp_right And.left) n mem (.inl id)
    have rest := L.whole.counts n mem e.payload
    rw [has, quiet] at rest
    exact ⟨n, mem, y, has, exact' mem has rest, .inr (.inl ⟨e, inside, rfl⟩)⟩
  | left =>
    obtain ⟨n, mem, pinned⟩ := L.spare q at' (by rw [here]; nofun)
    obtain ⟨_, _, y, has, eq⟩ := L.whole.pins n mem q pinned
    exact ⟨n, mem, y, has, (eq x here).symm, .inl pinned⟩

/-! ## The events -/

/-- `into_events` returns the pending events of the LP. -/
theorem drains (L : Last c left pin o g pending z lps) {lp : cpu.CpuLp H M} (mem : lp ∈ lps) {es : alloc.vec.Vec event.Event}
    (run : fel.FutureEvents.into_events c.store.heap c.store.map lp.futures = ok es) : (es.val.map (project c.marks)).Perm (z lp.node).events := by
  obtain ⟨_, _, perm, _⟩ := (L.lps lp mem).2.1
  have size := perm.length_eq
  rw [L.whole.events _ (L.node mem), RoundCode.small_flat] at size
  have small : ((c.store.hs lp.futures.heap).length + (c.store.ts lp.futures.timers).length) ≤ Usize.max := by
    have : List.length (here c.marks pending [] lp.node) ≤ pending.length := List.length_filter_le _ _
    simp only [Store.small, List.length_append, List.length_map] at size
    have := L.room
    omega
  obtain ⟨v, run₁, perm₁⟩ := c.store.collect lp.futures.heap (by omega)
  obtain ⟨w, run₂, perm₂⟩ := c.store.flush lp.futures.timers v (by rw [perm₁.length_eq]; exact small)
  unfold fel.FutureEvents.into_events at run
  rw [run₁, bind_ok, run₂] at run
  cases ok_injective run
  refine .trans ((perm₂.trans (perm₁.append_right _)).map _) (.trans (.of_eq ?_) perm)
  rw [RoundCode.small_flat, List.map_append]; rfl

/-- **The events of all nodes are the pending events of the serial engine.** -/
theorem due (L : Last c left pin o g pending z lps) : (g.image.nodes.val.flatMap fun n => (z n).events).Perm pending := by
  classical
  have := dealt (p := fun (n : Node) (e : Event) => decide (e.target = n.id.val)) L.once (l := pending) fun e mem => by
    obtain ⟨n, mn, id⟩ := L.settled.known e mem
    exact ⟨n, mn, decide_eq_true id.symm, fun k mk eq => L.same mk mn ((of_decide_eq_true eq).symm.trans id.symm)⟩
  refine .trans (.of_eq (List.flatMap_congr fun n mem => ?_)) this
  rw [L.whole.events n mem]
  exact List.filter_congr fun e _ => by simp

end Last

theorem viewed (t : packet_store.PacketStore scalar.ResidentPacket) : storeView t = storeMap payloadOf t := by cases t <;> rfl

/-! ## The numbers -/

/-- Two summaries with the same counts are the same. -/
theorem counts_injective {a b : scalar.RunSummary} (same : ∀ f, Counts f → f (counts a) = f (counts b)) : a = b := by
  have one := same (·.sourcedPackets) ⟨rfl, fun _ _ => rfl⟩
  have two := same (·.sourcedBytes) ⟨rfl, fun _ _ => rfl⟩
  have three := same (·.departedPackets) ⟨rfl, fun _ _ => rfl⟩
  have four := same (·.departedBytes) ⟨rfl, fun _ _ => rfl⟩
  have five := same (·.admittedPackets) ⟨rfl, fun _ _ => rfl⟩
  have six := same (·.admittedBytes) ⟨rfl, fun _ _ => rfl⟩
  have seven := same (·.receivedPackets) ⟨rfl, fun _ _ => rfl⟩
  have eight := same (·.receivedBytes) ⟨rfl, fun _ _ => rfl⟩
  have nine := same (·.droppedPackets) ⟨rfl, fun _ _ => rfl⟩
  have ten := same (·.droppedBytes) ⟨rfl, fun _ _ => rfl⟩
  have eleven := same (·.feedbackPackets) ⟨rfl, fun _ _ => rfl⟩
  have twelve := same (·.feedbackBytes) ⟨rfl, fun _ _ => rfl⟩
  cases a; cases b
  simp only [scalar.RunSummary.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq one, UScalar.eq_of_val_eq two, UScalar.eq_of_val_eq three, UScalar.eq_of_val_eq four, UScalar.eq_of_val_eq five, UScalar.eq_of_val_eq six,
    UScalar.eq_of_val_eq seven, UScalar.eq_of_val_eq eight, UScalar.eq_of_val_eq nine, UScalar.eq_of_val_eq ten, UScalar.eq_of_val_eq eleven, UScalar.eq_of_val_eq twelve⟩

/-! ## The states -/

/-- The node of a slot. -/
theorem slot_node {k : model.NodeKind} {nodes : List Node} {n i : Nat} (own : Slots.Exact k nodes n) (less : i < n) : ∃ d ∈ nodes, role d.kind = role k ∧ (home d).val = i := by
  obtain ⟨d, mem, is⟩ := List.mem_filterMap.mp ((own.2 i).mpr less)
  split at is
  · next role => cases is; exact ⟨d, mem, role, StoreProof.cast_u32 d.state_slot⟩
  · cases is

/-- A list with a state at each place. -/
theorem all_there {α : Type} {l : List (Option α)} {m : List α} (size : l.length = m.length) (each : ∀ (i : Nat) (a : α), m[i]? = some a → l[i]? = some (some a)) : l = m.map some := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  cases is : m[i]? with
  | none => exact List.getElem?_eq_none (size ▸ List.getElem?_eq_none_iff.mp is)
  | some a => exact each i a is

variable {P : fel.PendingHeap H} {F : fel.TimerMap M} {all blank : cpu.end.GatheredLps} {ys : List scalar.SprayRuntime}

/-! ## The theorem -/

/-- **`gather` collects the last state of the serial engine.** -/
theorem gathers : Gathers c := by
  classical
  intro left pin o g pending z lps blank all ys L B run
  have adds := gather_adds run
  have each := fun lp (mem : lp ∈ lps.val) => adds.each mem
  -- the LP of a node, with what it adds
  have at' {n : Node} (mem : n ∈ g.image.nodes.val) : ∃ lp ∈ lps.val, lp.node = n ∧ (z n).state = lp.transitions ∧ ∃ s es, Out (z n).state n s ∧
      fel.FutureEvents.into_events c.store.heap c.store.map lp.futures = ok es ∧ Stands n all s ∧ (∀ d,
        (∃ r, storeMap payloadOf (z n).state.packets d.id.val = some r ∧ r.descriptor = d) → Used lp es.val s d.id → d ∈ all.resident_packets.val) := by
    obtain ⟨lp, inside, rfl⟩ := L.lp mem
    obtain ⟨n, s, es, own, out, drain, stands, has⟩ := each lp inside
    have is := (L.lps lp inside).1
    rw [← is] at own out has
    obtain rfl := Option.some.inj ((L.whole.part _ mem).mine.symm.trans own)
    exact ⟨lp, inside, rfl, is, s, es, out, drain, stands, has (L.whole.part _ mem).lstore⟩
  have firsts : ∀ n ∈ g.image.nodes.val, n.kind = .Switch → vec (z n).state.switch_states 0 ≠ none := fun n mem kind => by
    obtain ⟨_, _, _, _, s, _, out, _⟩ := at' mem
    cases s with
    | Host _ => rw [out.1] at kind; cases kind
    | Switch w => rw [out.2]; nofun
  have sizes := adds.sizes
  rw [B.hosts, B.switches, List.length_replicate, List.length_replicate, L.sizes.1, L.sizes.2] at sizes
  obtain ⟨sums, departures, arrivals, silent⟩ := kept_records L.whole.books L.once L.start fun n mem => (L.whole.part n mem).mode
  exact
  { hosts := all_there sizes.1 fun i a is => by
      obtain ⟨n, mem, role, rfl⟩ := slot_node L.hosts (List.getElem?_eq_some_iff.mp is).1
      obtain ⟨lp, _, _, _, s, _, out, _, stands, _⟩ := at' mem
      cases s with
      | Switch w => obtain ⟨kind, _⟩ := out; rw [kind] at role; cases role
      | Host h =>
        obtain ⟨kind, out⟩ := out
        obtain ⟨⟨h', j⟩, seat⟩ := Option.ne_none_iff_exists'.mp (L.whole.seated n mem kind)
        have eq : h' = h := by
          have := seat_state seat
          cases store : (z n).state.hosts <;> rw [store] at this out <;> simp [scalar.HostStore.into_local_state, HostArm.states] at this out <;> exact this.symm.trans out
        cases is.symm.trans (seat_state ((L.whole.part n mem).hosts _ seat))
        exact eq ▸ stands
    switches := all_there sizes.2 fun i a is => by
      obtain ⟨n, mem, role, rfl⟩ := slot_node L.switches (List.getElem?_eq_some_iff.mp is).1
      obtain ⟨lp, _, _, _, s, _, out, _, stands, _⟩ := at' mem
      cases s with
      | Host h => obtain ⟨kind, _⟩ := out; rw [kind] at role; cases role
      | Switch w =>
        obtain ⟨kind, out⟩ := out
        cases is.symm.trans ((L.whole.part n mem).switches w out)
        exact stands
    summary := counts_injective fun f count => by
      rw [adds.counts count, show f (counts blank.summary) = 0 from (congrArg f B.summary).trans count.zero, Nat.zero_add]
      refine .trans ?_ (sums f count.zero count.add).symm
      rw [← (L.nodes.map fun n => f (Trace.summary (QueueRecord.totalsOf (z n).state.summary))).sum_eq, List.map_map]
      exact congrArg _ (List.map_congr_left fun lp mem => by simp only [Function.comp, (L.lps lp mem).1])
    events := by
      rw [adds.events, B.events, List.nil_append, List.map_flatMap]
      refine .trans ?_ L.due
      refine .trans ?_ (L.nodes.flatMap_right fun n => (z n).events)
      rw [List.flatMap_map]
      refine List.Perm.flatMap_left _ fun lp mem => ?_
      obtain ⟨_, _, es, _, _, drain, _⟩ := each lp mem
      rw [drained_is drain]
      exact L.drains mem drain
    departures := by
      rw [adds.list (f := (·.departures.val)) (out := fun lp => lp.transitions.departures.val) fun one => one.departures, B.departures, List.nil_append]
      exact (L.deals fun _ x => x.departures.val).trans departures
    arrivals := by
      rw [adds.list (f := (·.arrivals.val)) (out := fun lp => lp.transitions.arrivals.val) fun one => one.arrivals, B.arrivals, List.nil_append]
      exact (L.deals fun _ x => x.arrivals.val).trans arrivals
    observed := fun mode => by
      obtain ⟨serial, own⟩ := silent mode
      rw [adds.observed fun lp mem => (L.lps lp mem).1 ▸ own _ (L.node mem)]
      funext i; simp only [retainedIn, serial.1, B.observed]
    silent := fun mode => (silent mode).1
    residents := by
      constructor
      · intro q x here
        obtain ⟨n, mem, y, has, eq, use⟩ := L.holder firsts here
        obtain ⟨lp, inside, rfl, is, s, es, out, drain, _, gives⟩ := at' mem
        have id := RoundProof.Part.named (L.whole.part _ mem) has
        obtain ⟨r, stored, rfl⟩ := Option.map_eq_some_iff.mp has
        rw [eq]
        refine gives _ ⟨r, by rw [id, ← viewed]; exact stored, rfl⟩ ?_
        rcases use with pinned | ⟨e, due, eq⟩ | line
        · exact .inl (((L.lps lp inside).2.2 _).mp (id ▸ pinned))
        · obtain ⟨a, drained, rfl⟩ := List.mem_map.mp ((L.drains inside drain).mem_iff.mpr due)
          exact .inr (.inl ⟨a, drained, UScalar.eq_of_val_eq (Eq.trans eq id.symm)⟩)
        · refine .inr (.inr ?_)
          have port : ∃ p ∈ ports s, p.val = q := by
            cases s with
            | Host h =>
              obtain ⟨kind, out⟩ := out
              rcases line with line | line
              · unfold waiting at line
                cases seat : seats (z lp.node).state.hosts 0 with
                | none => rw [seat] at line; cases line
                | some a =>
                  have eq : a.1 = h := by
                    have := seat_state seat
                    cases store : (z lp.node).state.hosts <;> rw [store] at this out <;> simp [scalar.HostStore.into_local_state, HostArm.states] at this out <;> exact this.symm.trans out
                  rw [seat, Option.elim_some, eq] at line
                  obtain ⟨p, mem, eq⟩ := List.mem_map.mp line
                  exact ⟨p, List.mem_append_left _ mem, eq⟩
              · have role := (L.whole.part _ mem).role
                simp only [Role, kind] at role
                rw [queued, role.1] at line; cases line
            | Switch w =>
              obtain ⟨kind, out⟩ := out
              rcases line with line | line
              · have role := (L.whole.part _ mem).role
                simp only [Role, kind] at role
                rw [waiting, role] at line; cases line
              · rw [queued, out] at line
                obtain ⟨u, inside, line⟩ := List.mem_flatMap.mp line
                obtain ⟨p, mem, eq⟩ := List.mem_map.mp line
                refine ⟨p, List.mem_flatMap.mpr ⟨u, inside, ?_⟩, eq⟩
                rcases List.mem_append.mp mem with high | ordinary
                · exact List.mem_append_right _ high
                · exact List.mem_append_left _ (List.mem_append_left _ ordinary)
          obtain ⟨p, mem, eq⟩ := port
          rwa [← show p = (StoreProof.entryOf r).descriptor.id from UScalar.eq_of_val_eq (eq.trans id.symm)]
      · intro d mem
        rcases adds.known (fun lp mem => (L.lps lp mem).1 ▸ (L.whole.part _ (L.node mem)).lstore) mem with mem | ⟨lp, inside, r, stored, rfl⟩
        · rw [B.residents] at mem; cases mem
        rw [← (L.lps lp inside).1] at stored
        obtain ⟨x, here, copy⟩ := ((L.whole.part _ (L.node inside)).held _).copy (StoreProof.entryOf r) (by unfold packets specOf; rw [viewed, stored]; rfl)
        exact ⟨x, here, copy.near (L.lengths _)⟩
    segments := by
      rw [adds.list (f := (·.tcp_segment_ledger.val)) (out := fun lp => segments lp.transitions.tcp_sent_segments.entries) fun one => one.segments, B.segments, List.nil_append]
      refine (L.deals fun _ x => segments x.tcp_sent_segments.entries).trans ?_
      have deal := dealt (p := fun (n : Node) (e : event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global) => owns g.image n e.1)
        L.once (l := g.tcp_sent_segments.entries.filter fun e => !e.2.entries.isEmpty) fun e mem => by
        obtain ⟨n, mn, own⟩ := L.sources e (List.mem_filter.mp mem).1 (by simpa using (List.mem_filter.mp mem).2)
        refine ⟨n, mn, own, fun k mk own' => ?_⟩
        simp only [owns, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at own own'
        obtain ⟨_, f, at₁, is₁⟩ := own
        obtain ⟨_, f', at₂, is₂⟩ := own'
        cases at₁.symm.trans at₂
        exact L.same mk mn (congrArg UScalar.val (is₂.symm.trans is₁))
      let row (e : event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global) : List image.PacketDescriptor := e.2.entries.reverse.map (·.2)
      -- a flow without a segment has no row
      have rows (l : List (event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global)) :
          l.flatMap row = (l.filter fun e => !e.2.entries.isEmpty).flatMap row := by
        induction l with
        | nil => rfl
        | cons e l ih =>
          cases none' : e.2.entries with
          | nil => rw [List.filter_cons_of_neg (by simp [none']), List.flatMap_cons, ih]; simp [row, none']
          | cons => rw [List.filter_cons_of_pos (by simp [none']), List.flatMap_cons, List.flatMap_cons, ih]
      have turned : (g.image.nodes.val.flatMap fun n => segments (z n).state.tcp_sent_segments.entries).Perm
          (g.image.nodes.val.flatMap fun n => ((g.tcp_sent_segments.entries.filter fun e => !e.2.entries.isEmpty).filter fun e => owns g.image n e.1).flatMap row) :=
        List.Perm.flatMap_left _ fun n mem => by
          rw [(L.whole.part n mem).segments]
          refine ((List.reverse_perm _).flatMap_right row).trans (.of_eq ?_)
          rw [rows]; simp only [TcpLedger.slice, List.filter_filter]
          exact congrArg _ (List.filter_congr fun e _ => Bool.and_comm _ _)
      refine turned.trans ?_
      rw [← List.flatMap_assoc]
      refine (deal.flatMap_right row).trans ?_
      rw [← rows]
      exact (List.reverse_perm _).symm.flatMap_right row
    spray := by
      have sprays := adds.sprays
      rw [show (alloc.vec.Vec.new scalar.SprayRuntime).val = [] from rfl, List.nil_append] at sprays
      have mine {n : Node} (mem : n ∈ g.image.nodes.val) {y} (is : (z n).state.spray = some y) : y ∈ ys.val := by
        obtain ⟨lp, inside, _, eq, _⟩ := at' mem
        rw [sprays]
        exact List.mem_flatMap.mpr ⟨lp, inside, by rw [← eq, is]; simp⟩
      refine ⟨fun off => ?_, fun r on p e => ⟨fun has => ?_, ?_⟩, fun r on n mem f own => ?_, fun y mem => ?_⟩
      · rw [sprays]
        refine List.flatMap_eq_nil_iff.mpr fun lp mem => ?_
        have := (L.whole.part _ (L.node mem)).sprays.both
        rw [off, (L.lps lp mem).1] at this
        cases is : lp.transitions.spray with
        | none => rfl
        | some y => rw [is] at this; cases this
      · have picks : picked g.spray p = some e := by rw [on]; exact has
        obtain ⟨n, mem, x, here⟩ : ∃ n ∈ g.image.nodes.val, ∃ y, packets (z n).state p = some y := by
          cases there : packets g p with
          | none => cases picks.symm.trans (L.lack p there)
          | some x => obtain ⟨n, mem, y, has, _⟩ := L.holder firsts there; exact ⟨n, mem, y, has⟩
        have same := (L.whole.part n mem).sprays.current (by simp [here]) (L.current n mem p)
        rw [picks] at same
        obtain ⟨y, is, has⟩ := Option.bind_eq_some_iff.mp same
        exact ⟨y, mine mem is, has⟩
      · rintro ⟨y, mem, has⟩
        rw [sprays] at mem
        obtain ⟨lp, inside, mem⟩ := List.mem_flatMap.mp mem
        have is := Option.mem_toList.mp mem
        rw [← (L.lps lp inside).1] at is
        have hit : picked (z lp.node).state.spray p = some e := by rw [is]; exact has
        have same : picked (z lp.node).state.spray p = picked g.spray p :=
          Classical.byContradiction fun ne => L.current _ (L.node inside) p ⟨by simp [hit], ne⟩
        rw [on, hit] at same
        exact same.symm
      · have flows := (L.whole.part n mem).sprays.flows f own
        rw [on] at flows
        cases is : (z n).state.spray with
        | none => rw [is] at flows; cases flows
        | some y => rw [is] at flows; exact ⟨y, mine mem is, Option.some.inj flows⟩
      · rw [sprays] at mem
        obtain ⟨lp, inside, mem⟩ := List.mem_flatMap.mp mem
        have is := Option.mem_toList.mp mem
        rw [← (L.lps lp inside).1] at is
        exact (L.whole.part _ (L.node inside)).sprays.lstore y is }

end EndCode
