import Proof.Round.Threads.Serial
import Proof.Round.Setup.Workers
import Proof.Round.Setup.Dealing
import Proof.Round.Placing
import Proof.Round.Loop

/-! # The threads of the multicore engine on an accepted image

The loader builds the LPs (`SetupProof.started`), `deal` and `locate` give them to the workers (`dealt_of`), and each worker runs a thread. `dealt_placed` says that each thread starts with
what the theorem about the threads asks for (`Placed`), and `accepted_threads` goes from the accepted image to the last state of the threads. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly
open Opening (Handed seated)
open LocalProof (Node)
open SetupProof (Filled pinOf)
open RoundCode (Holding inserts lists_iff)

variable {HeapT M A Y T U : Type} {c : Containers HeapT M A} {p : cpu.StaticPlacement} {im : Image} {y : Node → Start.State}

/-! ## The event lists -/

/-- An empty list of events, as `with_capacity` returns it. -/
theorem empty_holding {n : Usize} {s : fel.FutureEvents HeapT M} (new : fel.FutureEvents.with_capacity c.store.heap c.store.map n = ok s) : Holding (c.store.small c.marks s) [] := by
  obtain ⟨h, heap, none'⟩ := c.store.room n
  obtain ⟨t, map, none''⟩ := c.store.fresh
  simp only [fel.FutureEvents.with_capacity, heap, map, bind_ok, ok.injEq] at new
  subst new
  have : c.store.small c.marks ⟨h, t⟩ = { heap := [], timers := [] } := by simp [Store.small, none', none'']
  rw [this]
  exact ⟨by constructor <;> first | exact List.Pairwise.nil | simp, List.Pairwise.nil, by simp, by simp [Layout.contents]⟩

/-- **The calls of `insert` put all events into the list.** Its order is that of the keys. -/
theorem filled_holding (pushes : Pushes c) {es : List Raw} {s t : fel.FutureEvents HeapT M} (filled : Filled c.store.heap c.store.map es s t) :
    ∀ {have' : List Event}, Holding (c.store.small c.marks s) have' → ∃ all, Holding (c.store.small c.marks t) all ∧ all.Perm (es.map (project c.marks) ++ have') := by
  induction filled with
  | nil => exact fun K => ⟨_, K, .refl _⟩
  | cons one _ ih =>
    intro have' K
    obtain ⟨all, K', perm⟩ := ih (inserts pushes K one)
    refine ⟨all, K', perm.trans ?_⟩
    exact ((insertEvent_perm_cons ..).append_left _).trans List.perm_middle

/-! ## The workers -/

/-- **How the LPs are dealt to the workers**: each LP of the loader goes to one worker, in some order, and the placement names the worker of the LP and its slot there. -/
structure Dealt (p : cpu.StaticPlacement) {n : Usize} (lps : List (cpu.CpuLp HeapT M)) (parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)) : Prop where
  all : lps.Perm ((List.finRange n.val).flatMap fun w => (parts w).val)
  owner : ∀ w (s : Usize) lp, (parts w).val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (number w, s))

/-- What `deal` and `locate` read of an LP: its slot and the number of its node. -/
abbrev dealing (c : Containers HeapT M A) : cpu.start.Placed (cpu.CpuLp HeapT M) := cpu.CpuLp.Insts.Days_executorCpuStartPlaced c.store.heap c.store.map

/-- **The code deals the LPs in this way.** The loader returns one LP for each node, in the order of the image (`order`), and the slot of an LP is its place in this list (`slots`). The nodes of the image
    are numbered in the same order (`dense`). `deal` returned one list for each worker, and `locate` made the placement from these lists. -/
theorem dealt_of {lps : alloc.vec.Vec (cpu.CpuLp HeapT M)} (order : lps.val.map (·.node) = im.nodes.val) (slots : ∀ (k : Nat) lp, lps.val[k]? = some lp → lp.lp_slot.val = k)
    (dense : ∀ (i : Nat) (d : Node), im.nodes.val[i]? = some d → d.id.val = i) {loads : Option (Slice U128)} {n : Usize} {lists : alloc.vec.Vec (alloc.vec.Vec (cpu.CpuLp HeapT M))}
    (deals : cpu.start.deal (dealing c) lps loads n = ok lists) {many : Usize} {foreign : Bool}
    (locates : cpu.start.locate (dealing c) (alloc.vec.Vec.deref lists) many foreign = ok (.Ok p))
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (starts : ∀ w, lists.val[w.val]? = some (parts w)) : Dealt p lps.val parts := by
  have once : (lps.val.map fun lp => lp.lp_slot.val).Nodup := by
    have : lps.val.map (fun lp => lp.lp_slot.val) = List.range lps.val.length := by
      refine List.ext_getElem (by simp) fun k low _ => ?_
      rw [List.getElem_map, List.getElem_range]
      exact slots k _ (List.getElem?_eq_getElem (by simpa using low))
    rw [this]; exact List.nodup_range
  have own : ∀ lp ∈ lps.val, lp.lp_slot.val = lp.node.id.val := fun lp mem => by
    obtain ⟨k, at'⟩ := List.getElem?_of_mem mem
    rw [slots k lp at', dense k lp.node (by rw [← order, List.getElem?_map, at']; rfl)]
  obtain ⟨long, perm, places⟩ := SetupProof.dealt_run (slot := (·.lp_slot)) (id := (·.node.id)) (fun _ => rfl) once own deals locates
  have shares : lists.val = (List.finRange n.val).map parts := by
    refine List.ext_getElem (by simp [long]) fun k low _ => ?_
    have := starts ⟨k, long ▸ low⟩
    rw [List.getElem?_eq_getElem low] at this
    simpa using this
  refine ⟨?_, fun w s lp here => places (number w) s (parts w) lp (starts w) here⟩
  rw [shares] at perm
  simpa [SetupProof.flat, List.flatMap_map] using perm.symm

/-- **Each worker starts with what `Placed` asks for**: the states that the loader made, the events of the image for its LPs in the order of their keys, and the packets that the loader pinned.
    `pending` are the events that the serial engine starts with. -/
theorem dealt_placed (pushes : Pushes c) {pending : List Event} (valid : CanonicalPending pending) (same : pending.Perm (im.initial_events.val.map (project c.marks)))
    {lps : List (cpu.CpuLp HeapT M)} (once : (lps.map (·.node)).Nodup) (reads : ∀ lp ∈ lps, y lp.node = lp.transitions)
    (futures : ∀ lp ∈ lps, ∃ e, fel.FutureEvents.with_capacity c.store.heap c.store.map 0#usize = ok e ∧
      Filled c.store.heap c.store.map (im.initial_events.val.filter fun e => decide (lp.node.id = e.target)) e lp.futures)
    {n : Usize} {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (dealt : Dealt p lps parts) (w : Fin n.val) :
    Placed c p (number w) (parts w) (seated c.marks pending y) (pinOf lps) := by
  intro s lp at'
  have mem : lp ∈ lps := dealt.all.symm.subset (List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_of_getElem? at'⟩)
  refine ⟨dealt.owner w s lp at', reads lp mem, ?_, fun q => ⟨?_, fun inside => ⟨lp, mem, rfl, q, inside, rfl⟩⟩⟩
  · obtain ⟨e, new, filled⟩ := futures lp mem
    obtain ⟨es, K, perm⟩ := filled_holding pushes filled (empty_holding new)
    have mine : es.Perm ((im.initial_events.val.map (project c.marks)).filter fun e => e.target = lp.node.id.val) := by
      rw [List.append_nil] at perm
      refine perm.trans (.of_eq ?_)
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun e _ => ?_)
      simp only [Function.comp]
      exact decide_eq_decide.mpr ⟨fun eq => congrArg UScalar.val eq.symm, fun eq => (UScalar.eq_of_val_eq eq).symm⟩
    rw [← Opening.seated_events valid same K.order mine y]
    exact lists_iff.mpr K
  · rintro ⟨lp', mem', node, id, inside, eq⟩
    cases List.inj_on_of_nodup_map once mem' mem node
    exact UScalar.eq_of_val_eq eq ▸ inside

/-! ## The run -/

section
variable [Ord M] {HPCC SPRAY SWIFT : Bool} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- `accepted_threads`, with the list of the calls of the serial engine. -/
theorem threads_of_calls (a : Accepted HPCC SPRAY SWIFT im last')
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the loader
    {B : Type} {OP : core.ops.function.Fn B Usize Bool} {owned : B} (every : ∀ k, OP.call owned k = ok true) {lps : alloc.vec.Vec (cpu.CpuLp HeapT M)} {count : U64}
    (run : cpu.start.build_owned_lps c.store.heap c.store.map OP im mode owned = ok (.Ok (lps, count)))
    -- the threads
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (cpu.CpuLp HeapT M))} (deals : cpu.start.deal (dealing c) lps loads n = ok lists)
    {many : Usize} {foreign : Bool} (locates : cpu.start.locate (dealing c) (alloc.vec.Vec.deref lists) many foreign = ok (.Ok p))
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (starts : ∀ w, lists.val[w.val]? = some (parts w))
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    let r := (Start.first HPCC SPRAY c d sides im x log).setting
    ∃ y : Node → Start.State, (∀ lp ∈ lps.val, y lp.node = lp.transitions) ∧
      ∃ after z, Point r last final final after [] ∧ Whole c.marks (Left r) (pinOf lps.val) (x, y) final after.pending [] z ∧ (∀ w, Holds c p (workers w) z (pinOf lps.val)) ∧
        coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) ∧ (coordinator.lps.val.map (·.node)).Perm im.nodes.val := by
  intro r
  obtain ⟨_, V⟩ := SetupProof.passed_of a
  have start : Start.Starts im mode x := new_starts new
  have stays : ∀ p ∈ imported im, (Left r p.id.val ↔ Loose im p) := fun p mem => V.spare_iff (l := Start.first HPCC SPRAY c d sides im x log) start mem
  obtain ⟨_, once⟩ := SetupProof.node_order a every run
  -- the state of each LP
  obtain ⟨y, reads⟩ : ∃ y : Node → Start.State, ∀ lp ∈ lps.val, y lp.node = lp.transitions := by
    classical
    refine ⟨fun n => ((lps.val.find? fun lp => decide (lp.node = n)).map (·.transitions)).getD x, fun lp mem => ?_⟩
    cases found : lps.val.find? fun lp' => decide (lp'.node = lp.node) with
    | none => exact absurd (List.find?_eq_none.mp found lp mem) (by simp)
    | some lp' =>
      cases List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some found) mem (by simpa using List.find?_some found)
      simp only [found, Option.map_some, Option.getD_some]
  obtain ⟨order, slots, ⟨it, resident, segments, locals, handed⟩, futures⟩ := SetupProof.started a stays every run reads
  have dealt := dealt_of order slots V.nodes deals locates starts
  obtain ⟨before, init, P, E⟩ := accepted_shipped a start o tables ops startup calls memory
  obtain ⟨W, form, pinned⟩ := Opening.opens a new locals handed P init E
  have same : before.pending = canonicalizeEvents (im.initial_events.val.map (project c.marks)) := by
    rw [init.1, show c.marks = _ from E.machine.marks]
    exact congrArg canonicalizeEvents (List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)).symm
  obtain ⟨⟨_, _, _, _, _, rep⟩, _, sync⟩ := id P
  have S := E.settled sync rep.machine
  refine ⟨y, reads, ?_⟩
  refine E.threads (fun _ => ⟨_, accepted_ahead a start⟩) full pinned (least.trans least_delay.symm) ends P W form pushes hears leads fits
    (fun w => dealt_placed pushes S.order (by rw [same]; simpa [canonicalizeEvents] using insertEvents_perm_append (im.initial_events.val.map (project c.marks)) []) once reads futures dealt w) ?_ runs leading delivered fun _ => a.swift_ends
  change im.nodes.val.Perm _
  rw [← order]
  refine (dealt.all.map _).trans (.of_eq ?_)
  rw [List.map_flatMap]

/-- **The threads of the multicore engine end in the state of the serial engine**, for an image that the validator accepted.

    The serial engine starts with the state `x` that `new` returns and the queue `q` that `load` returns, and `drive` returns with the queue `last` and the state `final`. The loader of the multicore engine
    returns the LPs `lps`. `deal` gives them to `n` workers, and `locate` makes the placement. Each worker runs a thread with its list, the coordinator runs another, and each of them returns `Ok`. Then the LPs of
    all workers together have the last state of the serial engine, and the coordinator has these LPs, one for each node of the image. `log` is the list of the calls of `drive`. -/
theorem accepted_threads (a : Accepted HPCC SPRAY SWIFT im last')
    -- the serial engine
    {hot : Bool} {copy : core.marker.Copy A} {callback : core.ops.function.FnMut Y (ObservationArgs Start.State) Unit} {horizon : Option U64} {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (new : scalar.TransitionState.new im mode = ok (.Ok x))
    (load : fel.ScalarFutureEvents.load c.store.heap c.store.map copy c.alloc im.initial_events.deref c.env = ok (.Ok q))
    (loop : scalar.drive hot c.store.heap c.store.map c.search.ops (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT) c.storage callback copy c.alloc q im.nodes.deref
      im.stop_time_ns horizon x y₀ c.env = ok (.Ok (), last, final))
    (memory : LiveStorage c (scalarDriver HPCC SPRAY SWIFT hot copy callback im horizon) q x y₀ last final)
    -- the tables of links and channels that the validator made; they do not depend on the log, so `[]` stands for any log (`same_tables`)
    {t : Tables (scalarDriver HPCC SPRAY SWIFT hot copy callback im horizon) (Start.first HPCC SPRAY c (scalarDriver HPCC SPRAY SWIFT hot copy callback im horizon) sides im x []).setting.image}
    (tables : Tables' last' t) (tabled : Wiring.Tabled _ _ im t)
    -- the loader
    {B : Type} {OP : core.ops.function.Fn B Usize Bool} {owned : B} (every : ∀ k, OP.call owned k = ok true) {lps : alloc.vec.Vec (cpu.CpuLp HeapT M)} {count : U64}
    (run : cpu.start.build_owned_lps c.store.heap c.store.map OP im mode owned = ok (.Ok (lps, count)))
    -- the threads
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (cpu.CpuLp HeapT M))} (deals : cpu.start.deal (dealing c) lps loads n = ok lists)
    {many : Usize} {foreign : Bool} (locates : cpu.start.locate (dealing c) (alloc.vec.Vec.deref lists) many foreign = ok (.Ok p))
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (starts : ∀ w, lists.val[w.val]? = some (parts w))
    (full : ∀ t ∈ horizon.map (·.val), im.stop_time_ns.val < t) {delay : Option U64} {stop : U128}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1) (fits : stop.val ≤ U64.max)
    {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}
    {C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp HeapT M)} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply (cpu.CpuLp HeapT M))}
    {h : Fin n.val → Worker.History HeapT M} {k : Coordinator.History HeapT M} {workers : Fin n.val → cpu.rounds.Worker HeapT M} {coordinator : cpu.rounds.Coordinator (cpu.CpuLp HeapT M)}
    (pushes : Pushes c) (hears : Hears L out said heard) (leads : Leads C told took)
    (runs : ∀ w, Worker.Thread c p HPCC SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    ∃ log, let c' := c.marked (marksOf SPRAY im x log)
      let r := (Start.first HPCC SPRAY c' (scalarDriver HPCC SPRAY SWIFT hot copy callback im horizon) sides im x log).setting
      DispatchProof.Calls c' (scalarDriver HPCC SPRAY SWIFT hot copy callback im horizon) q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final ∧
      ∃ y : Node → Start.State, (∀ lp ∈ lps.val, y lp.node = lp.transitions) ∧
        ∃ after z, Point r last final final after [] ∧ Whole c'.marks (Left r) (pinOf lps.val) (x, y) final after.pending [] z ∧ (∀ w, Holds c' p (workers w) z (pinOf lps.val)) ∧
          coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) ∧ (coordinator.lps.val.map (·.node)).Perm im.nodes.val := by
  obtain ⟨log, t', o, tables', ⟨startup⟩, calls, memory'⟩ := looped (sides := sides) a (new_starts new) load loop memory tables tabled
  exact ⟨log, calls, threads_of_calls a new o tables' rfl startup calls memory' every run deals locates starts full least ends fits pushes hears leads runs leading delivered⟩

end

end RoundProof
