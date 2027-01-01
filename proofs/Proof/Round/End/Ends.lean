import Proof.Round.Engine
import Proof.Round.Setup.Spare
import Proof.Round.End.Totals

/-! # The end of the threads, on an accepted image

`accepted_last` has the premises of `accepted_threads` and gives `Last`: what the coordinator hands to `gather`. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly RoundProof
open Opening (Handed seated)
open LocalProof (Node owns picked fits)
open SetupProof (pinOf together Numbered Given Complete dealing)

variable {HeapT M A Y T U : Type} {c : Containers HeapT M A} {p : cpu.StaticPlacement} {im : Image}

theorem unrecorded {x : Start.State} (unused : Unused x) : Unrecorded x := ⟨unused.summary, unused.observed, unused.departures, unused.arrivals⟩

section
variable {r : Setting HeapT M A Y} {t : Tables r.d r.image} {last : Queue HeapT M} {final x : Start.State} {before after : MachineState Rows} {log : List (Visit HeapT M Start.State)} {SWIFT : Bool}

/-- **The sprayer has no choice for a packet that the engine does not have.** An LP shows this. An image without an LP has no event, so the run ends where it starts, and there each choice belongs to a
    packet of the image. -/
theorem no_choice (E : Shipped r t SWIFT) (P₀ : Point r last final r.x₀ before r.log) (P : Point r last final final after []) (whole : ∀ n ∈ final.image.nodes.val, ∃ l, LocalProof.Part n final l) {q : Nat}
    (gone : SwitchArm.packets final q = none) : picked final.spray q = none := by
  by_contra some'
  obtain ⟨e, is⟩ := Option.ne_none_iff_exists'.mp some'
  obtain ⟨sp, on, has⟩ := Option.bind_eq_some_iff.mp is
  have key : e.payload.val = q := by
    have inv := (still_of P.sync).choosing.table sp on
    cases kept : sp.packets with
    | Small l => rw [kept] at has; exact (StoreProof.lookup_some has).2
    | Large s => rw [kept] at has inv; exact StoreProof.slabMap_key choiceOf inv has
  subst key
  by_cases any : ∃ n, n ∈ final.image.nodes.val
  · obtain ⟨n, mem⟩ := any
    obtain ⟨l, part⟩ := whole n mem
    exact some' (part.sprays.lack _ gone)
  · obtain ⟨⟨_, _, _, _, _, rep⟩, _, sync, _⟩ := id P₀
    have S := E.settled sync rep.machine
    obtain ⟨empty, same⟩ := P₀.over E fun b mem => by
      obtain ⟨n, inside, _⟩ := S.known b mem
      exact absurd ⟨n, by rwa [(still_of P.sync).image, ← (still_of sync).image]⟩ any
    obtain ⟨u, known, _⟩ := (during_of P.sync).steered _ (noted_of some')
    have known := (identified_iff.mp known).1
    rw [empty] at known
    simp only [DispatchProof.first, List.map_nil, List.findSome?_cons, List.findSome?_nil] at known
    have none' : r.facts.identity r.x₀ e.payload.val = none := by
      change (SwitchArm.packets r.x₀ _).map _ = none
      rw [same, gone]; rfl
    rw [none'] at known; cases known

end

variable [Ord M] {HPCC SPRAY SWIFT TRIM : Bool} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- `accepted_last`, with the list of the calls of the serial engine. -/
theorem last_of_calls (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the start of the workers
    {n : Usize} {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} {toks : SetupProof.Tokens} (made : Complete c.store.heap c.store.map im mode toks (together parts))
    (owner : ∀ w (s : Usize) lp, (parts w).val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (number w, s)))
    -- the threads
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    final.image = im ∧ final.observation_mode = mode ∧
      ∃ o after z, Point r last final final after [] ∧ Last c (RoundProof.Left r) (pinOf (together parts)) o final after.pending z coordinator.lps.val := by
  intro r
  obtain ⟨_, V⟩ := a.passed
  have start : Start.Starts im mode x := new_starts new
  have stays : ∀ p ∈ imported im, (RoundProof.Left r p.id.val ↔ Loose im p) := fun p mem => V.spare_iff (l := Start.first HPCC SPRAY TRIM c d sides im x log) start Start.first_whole mem
  obtain ⟨y, reads, after, z, P, W, holds, dealt', nodes⟩ := threads_of_calls a new o tables ops startup calls memory made owner full least ends fits pushes hears leads
    runs leading delivered
  obtain ⟨before, init, P₀, E⟩ := accepted_shipped a start o tables ops startup calls memory
  obtain ⟨⟨it, resident, segments, locals, _⟩, _⟩ := SetupProof.started a stays made reads
  have still := still_of P.sync
  have net : final.image = im := still.image
  obtain ⟨⟨q, _, _, _, stop', rep⟩, _, sync, _⟩ := id P
  have ended : Ended r final after := by
    cases stop' with
    | done guard => exact ⟨rep.machine, sync.arena, sync.valid.2.2, stopped r.c rep.model rep.size (by rw [← E.machine.stop]; exact guard)⟩
  have exact' := V.exact
  have sized : im.host_states.val.length = (HostArm.states final.hosts).length := by have : List.length _ = List.length _ := congrArg List.length still.fixed; rw [List.length_map, List.length_map, HostArm.senders, List.length_map] at this; exact this.symm
  have sized' : im.switch_states.val.length = final.switch_states.val.length := by have : List.length _ = List.length _ := congrArg List.length still.switches; rw [HostArm.wires, HostArm.wires, List.length_map, List.length_map] at this; exact this.symm
  refine ⟨net, ?_, (x, y), after, z, P, ?_⟩
  · obtain ⟨_, _, serial, _⟩ := W.books
    have full := (changes_leave serial).full
    rw [← start.mode]
    cases now : final.observation_mode <;> cases was : x.observation_mode <;> simp [ledger, now, was] at full ⊢
  exact
  { whole := W
    settled := E.settled sync rep.machine
    room := rep.size
    ids := by rw [net]; exact SetupProof.node_ids a
    nodes := by rw [net]; exact nodes
    lps := fun lp mem => by
      obtain ⟨w, _, inside⟩ := List.mem_flatMap.mp (dealt'.mem_iff.mp mem)
      obtain ⟨s, at'⟩ := List.mem_iff_getElem?.mp inside
      have less := (List.getElem?_eq_some_iff.mp at').1
      have small := (workers w).lps.property
      obtain ⟨_, state, lists, pins, _⟩ := (holds w).lps (Usize.ofNatCore s (by scalar_tac)) lp (by simpa using at')
      exact ⟨state, lists, pins⟩
    hosts := by rw [net, ← sized]; exact exact'.1
    switches := by rw [net, ← sized']; exact exact'.2
    sizes := by rw [net]; exact ⟨sized, sized'⟩
    start := ⟨unrecorded start.unused, fun n mem => by
      rw [net] at mem
      have L := new_local_starts (locals n mem).1 (locals n mem).2
      have role := L.role
      cases kind : n.kind with
      | Host => simp only [kind] at role; obtain ⟨_, _, _, _, loaded⟩ := role; exact unrecorded loaded.unused
      | Switch => simp only [kind] at role; obtain ⟨_, _, _, _, loaded⟩ := role; exact unrecorded loaded.unused⟩
    live := fun q x here => by
      obtain ⟨x', here', alive⟩ := live_iff.mp (by rw [Ended.live (l := Start.first HPCC SPRAY TRIM c d sides im _ log) ended V start Start.first_whole here]; nofun)
      cases here.symm.trans here'
      exact alive
    spare := fun q left _ => by
      rw [net]
      obtain ⟨e, stored⟩ : ∃ e, Start.packets x q = some e := by
        have := left.1
        obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp this
        obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets x q).bind _ = some u from now)
        exact ⟨e, stored⟩
      rw [start.table, initial, Option.map_eq_some_iff] at stored
      obtain ⟨d, found, _⟩ := stored
      have mem := List.mem_of_find?_eq_some found
      have id : d.id.val = q := by simpa using List.find?_some found
      exact id ▸ SetupProof.spare_pinned a made mem ((stays d mem).mp (id ▸ left))
    lengths := ended_lengths ended
    current := fun n mem q old => by
      obtain ⟨b, pending, _, _, _, within, _⟩ := W.earlier n mem q old
      rw [net] at within
      apply ended.quiet b pending
      refine ⟨within, ?_⟩
      change (match d.cut with
        | none => True
        | some t => belowBound (fun _ => t) b)
      cases cut : d.cut with
      | none => trivial
      | some t =>
        exact (EventKey.lt_timeBoundary_iff ..).mpr (Nat.lt_of_le_of_lt within (full t (by rw [cut]; rfl)))
    lack := fun q gone => no_choice E P₀ P (fun n mem => ⟨_, W.part n mem⟩) gone
    sources := fun e mem some' => by
      obtain ⟨h, mh, g, mg, flow⟩ := still.sent.sender e mem some'
      obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mh
      obtain ⟨n, mn, is⟩ := List.mem_filterMap.mp ((exact'.1.2 i).mpr (List.getElem?_eq_some_iff.mp at').1)
      split at is
      · next kind =>
        cases is
        have kind : n.kind = .Host := by cases k : n.kind <;> simp_all [role]
        obtain ⟨m, at''⟩ := List.mem_iff_getElem?.mp mg
        obtain ⟨f, source, label, place, _⟩ := Senders.placed_at V.sends mn kind at' at''
        have same : (UScalar.cast .Usize g.flow : Usize).val = g.flow.val := by
          have dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i := fun i w at' => by
            obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
            simpa [slice_val, eq] using flow_ids_dense V.flowIds i (by simpa [slice_val] using inside)
          exact (dense _ f place).symm.trans (congrArg UScalar.val label)
        refine ⟨n, net ▸ mn, ?_⟩
        rw [net, ← flow, owns, LocalProof.hosts, kind, LocalProof.fits, same, decide_eq_true rfl, slice_val, ← same, place]
        simp [source]
      · cases is }

/-- **At the end of the threads the coordinator has the last state of the serial engine** (`Last`), under the premises of `accepted_threads`. -/
theorem accepted_last (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    -- the serial engine
    {hot : Bool} {copy : core.marker.Copy A} {callback : core.ops.function.FnMut Y (ObservationArgs Start.State) Unit} {horizon : Option U64} {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (new : scalar.TransitionState.new im mode = ok (.Ok x))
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
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (opens : ∀ w, cpu.start.build_owned_lps c.store.heap c.store.map im mode (got w) = ok (.Ok (parts w)))
    -- the threads
    (full : ∀ t ∈ horizon.map (·.val), im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    final.image = im ∧ final.observation_mode = mode ∧ ∃ log, let c' := c.marked (marksOf SPRAY im x log)
      let r := (Start.first HPCC SPRAY TRIM c' (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) sides im x log).setting
      DispatchProof.Calls c' (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final ∧
      ∃ o after z, Point r last final final after [] ∧ Last c' (RoundProof.Left r) (pinOf (together parts)) o final after.pending z coordinator.lps.val := by
  obtain ⟨log, t', o, tables', ⟨startup⟩, calls, memory'⟩ := looped (sides := sides) a (new_starts new) load loop memory tables tabled
  obtain ⟨⟨_, made⟩, owner⟩ := begun a every share all deals locates starts gives opens
  obtain ⟨net, mode', rest⟩ := last_of_calls a new o tables' rfl startup calls memory' made owner full least ends fits pushes hears leads runs leading delivered
  exact ⟨net, mode', log, calls, rest⟩

end EndCode
