import Proof.Accept.AdaptiveChecks
import Proof.Accept.AdaptiveRuntime
import Proof.Dispatch.OnSpec.SprayMemory
import Proof.Dispatch.OnSpec.SprayStart
import Proof.Round.End.Memory
import Proof.Round.End.Result
import Proof.Round.End.Ends
import Proof.Dispatch.Sorted
import Proof.Dispatch.Pins

/-! # Both engines return the same result

`same_result` joins `accepted_last`, `gathers` and the sorts. The serial engine builds its `RunResult` in `TransitionState::finish`, the multicore engine in
`cpu::end::assemble_result`. Both call `run_result`, with the same parts. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly RoundProof
open Opening (Handed seated)
open LocalProof (Node owns picked fits)
open SetupProof (together Numbered Given Complete dealing)
open StoreProof (StoreInv storeMap payloadOf)

variable {HeapT M A Y T U : Type} {c : Containers HeapT M A} {p : cpu.StaticPlacement} {im : Image}

/-! ## One field after the other -/

/-- Two lists of events with the same projections, both sorted by their keys. -/
theorem same_events {m : Mark} {pending : List DaysExecutor.Event} (canonical : CanonicalPending pending) {l k : List Raw} (pl : (l.map (project m)).Perm pending)
    (pk : (k.map (project m)).Perm pending) (sl : l.Pairwise fun a b => key a.key ≤ key b.key) (sk : k.Pairwise fun a b => key a.key ≤ key b.key) : l = k := by
  have perm : l.Perm k := (List.map_perm_map_iff fun _ _ eq => project_injective eq).mp (pl.trans pk.symm)
  have distinct : (l.map fun a => key a.key).Nodup := by
    have := (pl.map DaysExecutor.Event.key).nodup_iff.mpr (keys_nodup canonical)
    rwa [List.map_map] at this
  exact List.Perm.eq_of_pairwise (fun a b ma mb ab ba => List.inj_on_of_nodup_map distinct ma (perm.mem_iff.mpr mb) (EventKey.le_antisymm ab ba)) sl sk perm

/-- **The packets of both results are the same.** `rs` is the list of the serial engine, `ps` and `ss` are the sorted packets and segments of the multicore engine. -/
theorem same_packets {g : Start.State} {rs ps ss ts : alloc.vec.Vec image.PacketDescriptor} (inv : StoreInv payloadOf g.packets)
    (run : scalar.resumable_packets scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket g.packets g.tcp_sent_segments () = ok rs)
    (orderP : (ps.val.map (·.id.val)).Pairwise (· < ·)) (orderS : (ss.val.map (·.id.val)).Pairwise (· < ·))
    (all : ∀ q x, SwitchArm.packets g q = some x → x.descriptor ∈ ps.val) (known : ∀ d ∈ ps.val, ∃ x, SwitchArm.packets g d.id.val = some x ∧ LocalProof.Near x.descriptor d)
    (sent : ∀ d, d ∈ ss.val ↔ d ∈ Resumed.segments g.tcp_sent_segments.entries)
    (merge : cpu.end.with_segments ps (alloc.vec.Vec.deref ss) = ok ts) : rs = ts := by
  have orders : StoreProof.Orders payloadOf scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket () :=
    fun v out run => by_payload (fun _ => rfl) run
  obtain ⟨order, members⟩ := Resumed.resumable inv orders run
  have ascP : Ascending ps.val := List.pairwise_map.mp orderP
  have ascS : Ascending ss.val := List.pairwise_map.mp orderS
  have merged := with_segments_is ascP (S := alloc.vec.Vec.deref ss) (by simpa [alloc.vec.Vec.deref] using ascS) merge
  have single {l : List image.PacketDescriptor} (asc : Ascending l) {a b} (ma : a ∈ l) (mb : b ∈ l) (id : a.id.val = b.id.val) : a = b :=
    List.inj_on_of_nodup_map (f := fun d : image.PacketDescriptor => d.id.val) (List.pairwise_map.mpr (asc.imp Nat.ne_of_lt)) ma mb id
  -- the entry of a packet
  have view (q : Nat) (r) : SwitchArm.packets g q = some r ↔ ∃ e, storeMap payloadOf g.packets q = some e ∧ StoreProof.entryOf e = r := by
    change (StoreProof.storeView g.packets q).map _ = _ ↔ _
    rw [viewed, Option.map_eq_some_iff]
  have named' {q r} (has : SwitchArm.packets g q = some r) : r.descriptor.id.val = q := SwitchArm.stored_id inv has
  have held (d : image.PacketDescriptor) : d ∈ ps.val ↔ (storeMap payloadOf g.packets d.id.val).map (·.descriptor) = some d := by
    rw [Option.map_eq_some_iff]
    constructor
    · intro mem
      obtain ⟨x, has, _⟩ := known d mem
      obtain ⟨e, stored, is⟩ := (view _ _).mp has
      have : x.descriptor = d := single ascP (all _ x has) mem (named' has)
      exact ⟨e, stored, by rw [← this, ← is]; rfl⟩
    · rintro ⟨e, stored, is⟩
      have := all _ _ ((view _ _).mpr ⟨e, stored, rfl⟩)
      rwa [show (StoreProof.entryOf e).descriptor = d from is] at this
  have find (d : image.PacketDescriptor) : Resumed.named (Resumed.segments g.tcp_sent_segments.entries) d.id.val = some d ↔ d ∈ ss.val := by
    rw [sent]
    constructor
    · exact List.mem_of_find?_eq_some
    · intro mem
      cases is : Resumed.named (Resumed.segments g.tcp_sent_segments.entries) d.id.val with
      | none => exact absurd (List.find?_eq_none.mp is d mem) (by simp)
      | some b => rw [single ascS ((sent b).mpr (List.mem_of_find?_eq_some is)) ((sent d).mpr mem) (by simpa using List.find?_some is)]
  refine vec_eq (one_list (key := fun d => d.id.val) order (List.pairwise_map.mpr merged.order) fun d => ?_)
  rw [members, merged.all, held]
  cases stored : storeMap payloadOf g.packets d.id.val with
  | some e => 
    have : e.descriptor ∈ ps.val ∧ e.descriptor.id.val = d.id.val := ⟨all _ _ ((view _ _).mpr ⟨e, stored, rfl⟩), named' ((view _ _).mpr ⟨e, stored, rfl⟩)⟩
    simp only [Option.map_some, Option.some_or]
    exact ⟨.inl, fun h => h.elim id fun h => absurd this.2 (h.2 _ this.1)⟩
  | none =>
    simp only [Option.map_none, Option.none_or, reduceCtorEq, false_or]
    rw [find]
    refine ⟨fun mem => ⟨by simpa [alloc.vec.Vec.deref] using mem, fun p mp eq => ?_⟩, fun h => by simpa [alloc.vec.Vec.deref] using h.1⟩
    obtain ⟨x, has, _⟩ := known p mp
    obtain ⟨e, some', _⟩ := (view _ _).mp has
    rw [eq, stored] at some'; cases some'

/-- **The sprayer of both results is the same**, but for the choices of the packets that have left. -/
theorem same_sprays {g : Start.State} {plan : spray.SprayImage} {y : scalar.SprayRuntime} {ys : alloc.vec.Vec scalar.SprayRuntime} {ids : alloc.vec.Vec event.FlowId} {s t : result.SprayParts}
    (choosing : Choosing g) (is : g.image.spray = some plan) (on : g.spray = some y) (sized : plan.flows.val.length = g.image.flows.val.length)
    (dense : ∀ (i : Nat) f, g.image.flows.val[i]? = some f → f.id.val = i) (starts : ∀ f ∈ g.image.flows.val, ∃ n ∈ g.image.nodes.val, n.id = f.source ∧ n.kind = .Host)
    (all : Sprayed g.image g.spray ys.val) (finish : scalar.SprayRuntime.finish y = ok (ids, s))
    (join : cpu.end.join_sprayed (alloc.vec.Vec.len g.image.flows) ys = ok (.Ok t)) : (s.flows, s.packets) = (t.flows, t.packets) := by
  obtain ⟨table, chooses⟩ := finish_is finish
  obtain ⟨order, members⟩ := chooses (choosing.table y on)
  obtain ⟨long, flows, order', members'⟩ := join_sprayed_is all.stores join
  obtain ⟨fl, caches, store, even, aims, _⟩ := choosing.steered plan y is on
  rw [store] at table
  obtain ⟨_, table⟩ := table
  have size : fl.val.length = g.image.flows.val.length := by
    have := congrArg List.length aims
    rw [List.length_map, List.length_map] at this
    exact this.trans sized
  refine Prod.ext (vec_eq ?_) (vec_eq ?_)
  · dsimp only
    rw [table]
    refine List.ext_getElem? fun i => ?_
    by_cases low : i < fl.val.length
    swap
    · rw [List.getElem?_eq_none (Nat.not_lt.mp low), List.getElem?_eq_none (by rw [long]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega)]
    have at' : g.image.flows.val[i]? = some (g.image.flows.val[i]'(size ▸ low)) := List.getElem?_eq_getElem _
    generalize g.image.flows.val[i]'(size ▸ low) = f at at'
    have id := dense i f at'
    have cast : (UScalar.cast .Usize f.id : Usize).val = i := by
      rw [← id]
      have : f.id.val < Usize.max + 1 := by have := g.image.flows.property; omega
      simp only [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨n, mem, source, kind⟩ := starts f (List.mem_of_getElem? at')
    have own : owns g.image n f.id = true := by
      rw [owns, LocalProof.hosts, kind, LocalProof.fits, cast, id, decide_eq_true rfl, slice_val, at']
      simp [source]
    obtain ⟨y', my, eq⟩ := all.flows y on n mem f.id own
    have here : LocalProof.sprayed y.flows f.id = ok (some (fl.val[i], caches.val[i]'(even ▸ low))) := by
      rw [store, RoundProof.Opening.sprayed_dense]
      simp [LocalProof.index, cast, List.getElem?_eq_getElem low, List.getElem?_eq_getElem (even ▸ low : i < caches.val.length)]
    have := flows y' my f.id _ _ (eq.trans here)
    rw [show (LocalProof.index f.id).val = i from cast] at this
    rw [this, List.getElem?_eq_getElem low]
  · refine one_list (key := (·.payload.val)) order order' fun c => ?_
    rw [members, members']
    constructor
    · rintro ⟨e, has, eq⟩
      obtain ⟨y', my, has⟩ := (all.choices y on _ e).mp has
      exact ⟨y', my, e, has, eq⟩
    · rintro ⟨y', my, e, has, eq⟩
      exact ⟨e, (all.choices y on _ e).mpr ⟨y', my, has⟩, eq⟩

/-- Without switch memory the gather has no row to update. -/
private theorem AddsAll.no_memory {P : fel.PendingHeap HeapT} {F : fel.TimerMap M}
    {lps a b u v} (adds : AddsAll P F lps a b u v) (empty : a.switches.val = []) : b.switches.val = [] := by
  induction adds with
  | nil => exact empty
  | cons one _ ih =>
    apply ih
    rw [one.memory, addMemory, empty]
    split <;> rfl

/-- Finishing a sprayer transfers the full vector, including empty memories. -/
theorem finish_memory {r : scalar.SprayRuntime} {ids s}
    (run : scalar.SprayRuntime.finish r = ok (ids, s)) : s.switches = r.switches := by
  unfold scalar.SprayRuntime.finish at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Start.bound run
  obtain ⟨_, _, run⟩ := Start.bound run
  obtain ⟨_, _, run⟩ := Start.bound run
  cases Start.same run; rfl

/-! ## The whole result -/

variable [Ord M] {HPCC SPRAY SWIFT TRIM : Bool} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT M Start.State)} {last' : Notes}

/-- `same_result`, with the list of the calls of the serial engine. -/
theorem same_of_calls (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    -- the serial engine
    (new : scalar.TransitionState.new im .Summary = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the start of the workers
    {n : Usize} {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} {toks : SetupProof.Tokens} (made : Complete c.store.heap c.store.map im .Summary toks (together parts))
    (owner : ∀ w (s : Usize) lp, (parts w).val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (number w, s)))
    -- the threads
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k)
    -- the serial engine sorts the events that are left, and builds its result
    {E : Type} {sort : Live.Sorter E} {env : E} (sorts : Live.Sorts sort env) {pending : alloc.vec.Vec Raw}
    (drained : fel.ScalarFutureEvents.into_sorted_with c.store.heap c.store.map c.storage sort last env = ok (.Ok pending))
    {r r' : scalar.RunResult} (serial : scalar.TransitionState.finish final pending = ok r)
    -- the multicore engine builds its result
    (multicore : cpu.end.assemble_result c.store.heap c.store.map im coordinator.lps .Summary = ok (.Ok r')) :
    r = r' := by
  obtain ⟨net, mode, _, after, z, P, L⟩ := last_of_calls a new o tables ops startup calls memory made owner full least ends fits pushes hears leads runs leading
    delivered
  obtain ⟨hs, rs, sp, hosts, resume, sprays, serial⟩ := finish_parts mode serial
  obtain ⟨g, hs', ws', rs', gathered, hosts', switches', merge, multicore⟩ := assemble_is multicore
  obtain ⟨blank, all, ys, B, gather, e₁, e₂, e₃, e₄, e₅, e₆, ⟨orderP, packets'⟩, ⟨orderS, segments'⟩, events', sprays'⟩ := gather_lps_is gathered
  have G := gathers L (net ▸ B) gather
  have still := still_of P.sync
  -- the pending events
  obtain ⟨⟨_, _, _, _, stop', rep⟩, _, sync, _⟩ := id P
  cases stop' with | done guard =>
  have events : pending = g.pending_events := by
    obtain ⟨out, sorted, G'⟩ := into_sorted sorts rep.model rep.size
    cases (DispatchProof.Start.same (drained.symm.trans sorted))
    obtain ⟨out', sorted', perm, order⟩ := FelProof.Live.sorted events_sorts all.pending_events (by
      have := (G.events.map DaysExecutor.Event.key).nodup_iff.mpr (keys_nodup L.settled.order)
      rwa [List.map_map] at this)
    cases (DispatchProof.Start.same ((show fel.sorted _ _ _ = _ from events').symm.trans sorted'))
    obtain ⟨_, view, valid⟩ := rep.model
    exact vec_eq (same_events L.settled.order (G'.perm.trans ((drained_perm view).trans valid.perm)) ((perm.map _).trans G.events) G'.sorted order)
  -- the states
  have hosts : hs = hs' := vec_eq (by
    refine List.map_injective_iff.mpr (Option.some_injective _) ?_
    rw [← hosts', e₁, G.hosts, hosts])
  have switches : final.switch_states = ws' := vec_eq (by
    refine List.map_injective_iff.mpr (Option.some_injective _) ?_
    rw [← switches', e₂, G.switches])
  -- the records
  obtain ⟨none', none₁, none₂⟩ := G.silent mode
  have observed : final.observed_packets = g.observed_packets := by
    have : all.observed_packets.entries = [] := nothing_retained fun i => by rw [G.observed mode]; simp [retainedIn, none']
    rw [e₄]
    cases h : all.observed_packets; cases h' : final.observed_packets
    rw [h] at this; rw [h'] at none'
    cases this; cases none'; rfl
  have departures : final.departures = g.departures := vec_eq (by rw [e₅, none₁]; exact (List.nil_perm.mp (none₁ ▸ G.departures.symm)).symm)
  have arrivals : final.arrivals = g.arrivals := vec_eq (by rw [e₆, none₂]; exact (List.nil_perm.mp (none₂ ▸ G.arrivals.symm)).symm)
  -- the packets
  have residents : rs = rs' := same_packets sync.valid.2.2.1.store resume orderP orderS (fun q x has => (packets' _).mpr (G.residents.1 q x has))
    (fun d mem => G.residents.2 d ((packets' d).mp mem)) (fun d => (segments' d).trans G.segments.mem_iff) merge
  refine DispatchProof.Start.same (serial.symm.trans ((run_alike rfl ?_ ?_).trans multicore))
  · rw [hosts, switches, residents, observed, departures, arrivals, events, e₃, G.summary]
  -- the sprayer
  · have both := still.sprays
    cases is : im.spray with
    | none =>
      rw [is] at sprays'
      have off : final.spray = none := Option.isSome_eq_false_iff.mp (both.trans (by change im.spray.isSome = _; rw [is]; rfl)) |> Option.isNone_iff_eq_none.mp
      rw [off] at sprays
      rw [sprays, sprays']
    | some plan =>
      rw [is] at sprays'
      obtain ⟨t', eq, join⟩ := sprays'
      cases on : final.spray with
      | none => rw [on, show (Start.first HPCC SPRAY TRIM c d sides im x log).setting.net.spray = some plan from is] at both; cases both
      | some y =>
        rw [on] at sprays
        obtain ⟨ids, s, eq', finish⟩ := sprays
        obtain ⟨_, _, _, _, _, starts⟩ := a.flows
        rw [eq, eq', Option.map_some, Option.map_some]
        have rows : s.switches = all.switches := by
          rw [finish_memory finish]
          apply vec_eq
          by_cases active : plan.config.mode = .Adaptive
          · have checked : AdaptiveProof.Initial.Passed im plan :=
              ⟨is, active, (a.planned plan is).1, (a.planned plan is).2⟩
            exact (L.memories (gather_adds gather) (net ▸ checked) still.choosing.memory on
              (by rw [B.memory, is]; rfl)).symm
          · have empty := AdaptiveProof.Initial.other_empty (a.planned plan is).2 active
            have none' := (gather_adds gather).no_memory (by rw [B.memory, is]; exact empty)
            obtain ⟨image, runtime, made', has⟩ := OnSpec.new_runtime is new
            have stays := OnSpec.calls_memory ops calls (by
              intro other row
              rw [image, is] at row
              cases row; exact active)
            unfold OnSpec.memories at stays
            rw [has, on, Option.map_some, Option.map_some, AdaptiveProof.Initial.load_rows.1 made'] at stays
            rw [Option.some.inj stays, empty, none']
        refine congrArg some (Prod.ext (same_sprays (t := t') still.choosing (net ▸ is) on (net ▸ (plan_checked (a.planned plan is).1).2.2.2.2.2.2) (fun i w at' => ?_) (net ▸ flows_start starts) G.spray finish (net ▸ join)) rows)
        rw [net] at at'
        obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
        simpa [slice_val, eq] using flow_ids_dense a.flowIds i (by simpa [slice_val] using inside)

/-- **The two engines return the same result**: all fields of `RunResult`, for an image that the validator accepts, in `Summary` mode. The premises up to
    `delivered` are those of `accepted_threads`. `last` and `final` are what the serial engine has at the end of its loop, and `coordinator` is the coordinator of the
    multicore engine at the end of its loop. -/
theorem same_result (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    -- the serial engine
    {hot : Bool} {copy : core.marker.Copy A} {callback : core.ops.function.FnMut Y (ObservationArgs Start.State) Unit} {horizon : Option U64} {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (new : scalar.TransitionState.new im .Summary = ok (.Ok x))
    (load : fel.ScalarFutureEvents.load c.store.heap c.store.map copy c.alloc im.initial_events.deref c.env = ok (.Ok q))
    (loop : scalar.drive hot c.store.heap c.store.map c.search.ops (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) c.storage callback copy c.alloc q im.nodes.deref
      im.stop_time_ns horizon x y₀ c.env = ok (.Ok (), last, final))
    (memory : LiveStorage c (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) q x y₀ last final)
    -- the tables of links and channels that the validator made; they do not depend on the log, so `[]` stands for any log (`same_tables`)
    {t : Tables (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) (Start.first HPCC SPRAY TRIM c (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) sides im x []).setting.image}
    (tables : Tables' last' t) (tabled : Wiring.Tabled _ _ im t)
    -- the coordinator collects the shares and deals the slots of all LPs
    {B : Type} {OP : core.ops.function.Fn B Usize Bool} {owned : B} (every : ∀ k, OP.call owned k = ok true) {shares : alloc.vec.Vec (cpu.start.Share HeapT M)} {count : U64}
    (share : cpu.start.share_all c.store.heap c.store.map OP im owned = ok (.Ok (shares, count))) {slots : alloc.vec.Vec (Usize × event.NodeId)} (all : Numbered im slots.val)
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (Usize × event.NodeId))} (deals : cpu.start.deal dealing slots loads n = ok lists)
    {many : Usize} {foreign : Bool} (locates : cpu.start.locate dealing (alloc.vec.Vec.deref lists) many foreign = ok (.Ok p))
    -- each worker gets the shares of its slots and opens its LPs
    {mine : Fin n.val → alloc.vec.Vec (Usize × event.NodeId)} (starts : ∀ w, lists.val[w.val]? = some (mine w))
    {got : Fin n.val → alloc.vec.Vec (Usize × cpu.start.Share HeapT M)} (gives : ∀ w, Given shares.val (mine w).val (got w).val)
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (opens : ∀ w, cpu.start.build_owned_lps c.store.heap c.store.map im .Summary (got w) = ok (.Ok (parts w)))
    -- the threads
    (full : ∀ t ∈ horizon.map (·.val), im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k)
    -- the serial engine sorts the events that are left, and builds its result
    {E : Type} {sort : Live.Sorter E} {env : E} (sorts : Live.Sorts sort env) {pending : alloc.vec.Vec Raw}
    (drained : fel.ScalarFutureEvents.into_sorted_with c.store.heap c.store.map c.storage sort last env = ok (.Ok pending))
    {r r' : scalar.RunResult} (serial : scalar.TransitionState.finish final pending = ok r)
    -- the multicore engine builds its result
    (multicore : cpu.end.assemble_result c.store.heap c.store.map im coordinator.lps .Summary = ok (.Ok r')) :
    r = r' := by
  obtain ⟨log, t', o, tables', ⟨startup⟩, calls, memory'⟩ := looped (sides := sides) a (new_starts new) load loop memory tables tabled
  obtain ⟨⟨_, made⟩, owner⟩ := RoundProof.begun a every share all deals locates starts gives opens
  exact same_of_calls a new o tables' rfl startup calls memory' made owner full least ends fits pushes hears leads runs leading delivered sorts drained serial multicore

end EndCode
