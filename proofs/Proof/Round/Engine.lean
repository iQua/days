import Proof.Round.Threads.Serial
import Proof.Round.Setup.Workers
import Proof.Round.Placing
import Proof.Round.Loop

/-! # The threads of the multicore engine on an accepted image

`share_all` collects a share for each LP, `deal` and `locate` give the slots of the LPs to the workers, and each worker opens its LPs with `build_owned_lps` and runs a thread. `begun` says what the workers
have then, `dealt_placed` says that each thread starts with what the theorem about the threads asks for (`Placed`), and `accepted_threads` goes from the accepted image to the last state of the threads. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly
open Opening (Handed seated)
open LocalProof (Node)
open SetupProof (Filled pinOf together Numbered Given Complete dealing)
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

/-- **The start of the engine.** The coordinator calls `share_all` for all LPs of an accepted image, deals the slots with `deal`, and makes the placement with `locate`. Worker `w` gets the shares of the
    slots `mine w` and opens the LPs `parts w`. Then the workers together have one LP for each node of the image, and the placement names the worker of each LP and its place there. -/
theorem begun {HPCC SPRAY SWIFT TRIM : Bool} {last' : Notes} (a : Accepted HPCC SPRAY SWIFT TRIM im last') {mode : scalar.ObservationMode}
    {B : Type} {OP : core.ops.function.Fn B Usize Bool} {owned : B} (every : ∀ k, OP.call owned k = ok true) {shares : alloc.vec.Vec (cpu.start.Share HeapT M)} {count : U64}
    (share : cpu.start.share_all c.store.heap c.store.map OP im owned = ok (.Ok (shares, count))) {slots : alloc.vec.Vec (Usize × event.NodeId)} (all : Numbered im slots.val)
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (Usize × event.NodeId))} (deals : cpu.start.deal dealing slots loads n = ok lists)
    {many : Usize} {foreign : Bool} (locates : cpu.start.locate dealing (alloc.vec.Vec.deref lists) many foreign = ok (.Ok p))
    {mine : Fin n.val → alloc.vec.Vec (Usize × event.NodeId)} (starts : ∀ w, lists.val[w.val]? = some (mine w))
    {got : Fin n.val → alloc.vec.Vec (Usize × cpu.start.Share HeapT M)} (gives : ∀ w, Given shares.val (mine w).val (got w).val)
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (opens : ∀ w, cpu.start.build_owned_lps c.store.heap c.store.map im mode (got w) = ok (.Ok (parts w))) :
    (∃ toks, Complete c.store.heap c.store.map im mode toks (together parts)) ∧
      ∀ w (s : Usize) lp, (parts w).val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (number w, s)) := by
  obtain ⟨_, V⟩ := a.passed
  refine ⟨SetupProof.built (SetupProof.node_ids a) every share all deals starts gives opens, fun w s lp here => ?_⟩
  obtain ⟨_, _, places⟩ := SetupProof.dealt_run (I := dealing) (slot := Prod.fst) (id := Prod.snd) (fun _ => rfl) (by rw [all.slots]; exact List.nodup_range)
    (fun e mem => by obtain ⟨n, at', id⟩ := all.node mem; rw [← id, V.nodes _ _ at']) deals locates
  have run := SetupProof.opens_run (gives w) (opens w)
  obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp here
  have low' : s.val < (mine w).val.length := run.length_eq ▸ low
  obtain ⟨_, _, B⟩ := (List.forall₂_iff_get.mp run).2 s.val low' low
  simp only [List.get_eq_getElem, is] at B
  have mem : (mine w).val[s.val] ∈ slots.val := (SetupProof.deal_run deals).2.subset (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? (starts w), List.getElem_mem low'⟩)
  obtain ⟨n, at', id⟩ := all.node mem
  cases B.node.symm.trans at'
  rw [id]
  exact places (number w) s (mine w) _ (starts w) (List.getElem?_eq_getElem low')

/-- **Each worker starts with what `Placed` asks for**: its states, the events of the image for its LPs in the order of their keys, and the packets that the loader pinned.
    `pending` are the events that the serial engine starts with. -/
theorem dealt_placed (pushes : Pushes c) {pending : List Event} (valid : CanonicalPending pending) (same : pending.Perm (im.initial_events.val.map (project c.marks)))
    {n : Usize} {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp HeapT M)} (once : ((together parts).map (·.node)).Nodup) (reads : ∀ lp ∈ together parts, y lp.node = lp.transitions)
    (futures : ∀ lp ∈ together parts, ∃ e, fel.FutureEvents.with_capacity c.store.heap c.store.map 0#usize = ok e ∧
      Filled c.store.heap c.store.map (im.initial_events.val.filter fun e => decide (lp.node.id = e.target)) e lp.futures)
    (owner : ∀ w (s : Usize) lp, (parts w).val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (number w, s))) (w : Fin n.val) :
    Placed c p (number w) (parts w) (seated c.marks pending y) (pinOf (together parts)) := by
  intro s lp at'
  have mem : lp ∈ together parts := List.mem_flatMap.mpr ⟨w, List.mem_finRange w, List.mem_of_getElem? at'⟩
  refine ⟨owner w s lp at', reads lp mem, ?_, fun q => ⟨?_, fun inside => ⟨lp, mem, rfl, q, inside, rfl⟩⟩⟩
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
variable [Ord M] {HPCC SPRAY SWIFT TRIM : Bool} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- `accepted_threads`, with the list of the calls of the serial engine. `ordered` is a fact about the type of a table of SACK blocks (`SackOrdered`). -/
theorem threads_of_calls (a : Accepted HPCC SPRAY SWIFT TRIM im last') (ordered : SackOrdered im)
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
    ∃ y : Node → Start.State, (∀ lp ∈ together parts, y lp.node = lp.transitions) ∧
      ∃ after z, Point r last final final after [] ∧ Whole c.marks (Left r) (pinOf (together parts)) (x, y) final after.pending [] z ∧ (∀ w, Holds c p (workers w) z (pinOf (together parts))) ∧
        coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) ∧ (coordinator.lps.val.map (·.node)).Perm im.nodes.val := by
  intro r
  obtain ⟨_, V⟩ := a.passed
  have start : Start.Starts im mode x := new_starts new
  have stays : ∀ p ∈ imported im, (Left r p.id.val ↔ Loose im p) := fun p mem => V.spare_iff (l := Start.first HPCC SPRAY TRIM c d sides im x log) start Start.first_whole mem
  obtain ⟨order, once⟩ := SetupProof.node_order a made
  -- the state of each LP
  obtain ⟨y, reads⟩ : ∃ y : Node → Start.State, ∀ lp ∈ together parts, y lp.node = lp.transitions := by
    classical
    refine ⟨fun n => (((together parts).find? fun lp => decide (lp.node = n)).map (·.transitions)).getD x, fun lp mem => ?_⟩
    cases found : (together parts).find? fun lp' => decide (lp'.node = lp.node) with
    | none => exact absurd (List.find?_eq_none.mp found lp mem) (by simp)
    | some lp' =>
      cases List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some found) mem (by simpa using List.find?_some found)
      simp only [found, Option.map_some, Option.getD_some]
  obtain ⟨⟨it, resident, segments, locals, handed⟩, futures⟩ := SetupProof.started a stays made reads
  obtain ⟨before, init, P, E⟩ := accepted_shipped a start o tables ops startup calls memory
  obtain ⟨W, form, pinned⟩ := Opening.opens a new locals handed P init E
  have same : before.pending = canonicalizeEvents (im.initial_events.val.map (project c.marks)) := by
    rw [init.1, show c.marks = _ from E.machine.marks]
    exact congrArg canonicalizeEvents (List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)).symm
  obtain ⟨⟨_, _, _, _, _, rep⟩, _, sync, _⟩ := id P
  have S := E.settled sync rep.machine
  refine ⟨y, reads, ?_⟩
  refine E.threads (accepted_clear a start ordered) full pinned (least.trans least_delay.symm) ends P (E.initial_prior P init) W form pushes hears leads fits
    (fun w => dealt_placed pushes S.order (by rw [same]; simpa [canonicalizeEvents] using insertEvents_perm_append (im.initial_events.val.map (project c.marks)) []) once reads futures owner w) ?_ runs leading delivered fun _ => swift_pairs a start
  rw [List.map_flatMap] at order
  exact order.symm

/-- **The threads of the multicore engine end in the state of the serial engine**, for an image that the validator accepted.

    The serial engine starts with the state `x` that `new` returns and the queue `q` that `load` returns, and `drive` returns with the queue `last` and the state `final`. The coordinator of the
    multicore engine calls `share_all`, `deal` gives the slots of the LPs to `n` workers, and `locate` makes the placement. Worker `w` gets the slots `mine w` with their shares and opens the LPs `parts w`.
    Each worker runs a thread with its LPs, the coordinator runs another, and each of them returns `Ok`. Then the LPs of
    all workers together have the last state of the serial engine, and the coordinator has these LPs, one for each node of the image. `log` is the list of the calls of `drive`. `ordered` is a fact about the type of a table of SACK blocks (`SackOrdered`). -/
theorem accepted_threads (a : Accepted HPCC SPRAY SWIFT TRIM im last') (ordered : SackOrdered im)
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
    ∃ log, let c' := c.marked (marksOf SPRAY im x log)
      let r := (Start.first HPCC SPRAY TRIM c' (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) sides im x log).setting
      DispatchProof.Calls c' (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final ∧
      ∃ y : Node → Start.State, (∀ lp ∈ together parts, y lp.node = lp.transitions) ∧
        ∃ after z, Point r last final final after [] ∧ Whole c'.marks (Left r) (pinOf (together parts)) (x, y) final after.pending [] z ∧ (∀ w, Holds c' p (workers w) z (pinOf (together parts))) ∧
          coordinator.lps.val.Perm ((List.finRange n.val).flatMap fun w => (workers w).lps.val) ∧ (coordinator.lps.val.map (·.node)).Perm im.nodes.val := by
  obtain ⟨log, t', o, tables', ⟨startup⟩, calls, memory'⟩ := looped (sides := sides) a (new_starts new) load loop memory tables tabled
  obtain ⟨⟨_, made⟩, owner⟩ := begun a every share all deals locates starts gives opens
  exact ⟨log, calls, threads_of_calls a ordered new o tables' rfl startup calls memory' made owner full least ends fits pushes hears leads runs leading delivered⟩

end

end RoundProof
