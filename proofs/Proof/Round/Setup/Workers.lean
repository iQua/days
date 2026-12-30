import Proof.Round.Setup.Handed
import Proof.Round.Multicore

/-! # The run of the multicore engine from its loader on

`started` states what the workers have when each of them has called `build_owned_lps`: together they have one LP for each node of the image, with the state that `new_local` made, with the packets that
`Handed` asks for, and with an event list that got the events for this LP. `loaded_multicore` is `accepted_multicore` with the loader in the place of its premises about the start of the workers. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof RoundProof RoundProof.Opening DaysExecutor DispatchSpec EventProof
open DispatchProof.Start hiding State Packet Table packets
open FelProof FelProof.Live

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {HPCC SPRAY SWIFT TRIM : Bool} {im : image.SimulationImage} {last' : DispatchProof.Accept.Notes} {n : Node}

/-- The packets that the worker of LP `n` pins: `pinned_packets` of its LP. -/
def pinOf (lps : List (cpu.CpuLp H M)) (n : Node) (q : Nat) : Prop := ∃ lp ∈ lps, lp.node = n ∧ ∃ id ∈ lp.pinned_packets.entries, id.val = q

theorem node_ids (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last') : (im.nodes.val.map (·.id)).Nodup := by
  obtain ⟨_, V⟩ := a.passed
  have := V.ids
  rw [show (fun d : Node => d.id.val) = UScalar.val ∘ (·.id) from rfl, ← List.map_map] at this
  exact this.of_map _

/-- **There is one LP for each node of the image.** -/
theorem node_order (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last') {mode : scalar.ObservationMode} {toks : Tokens} {lps : List (cpu.CpuLp H M)} (L : Complete P F im mode toks lps) :
    (lps.map (·.node)).Perm im.nodes.val ∧ (lps.map (·.node)).Nodup := by
  have order : (lps.map (·.node)).Perm im.nodes.val := by
    refine (List.map_perm_map_iff (Option.some_injective _)).mp ?_
    have here : (lps.map (·.node)).map some = (lps.map (·.lp_slot.val)).map (im.nodes.val[·]?) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun lp mem => by obtain ⟨_, _, B⟩ := L.each lp mem; exact B.node.symm
    have all : (List.range im.nodes.val.length).map (im.nodes.val[·]?) = im.nodes.val.map some := List.ext_getElem (by simp) fun k _ _ => by simp
    rw [here, ← all]
    exact L.slots.map _
  exact ⟨order, order.nodup_iff.mpr ((node_ids a).of_map _)⟩

/-- **What the workers have when they have opened their LPs.** `y` reads the state of each LP. `left` are the packets that go nowhere in the serial engine. -/
theorem started (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last') {left : Nat → Prop} (stays : ∀ d ∈ imported im, (left d.id.val ↔ Loose im d))
    {mode : scalar.ObservationMode} {toks : Tokens} {lps : List (cpu.CpuLp H M)} (L : Complete P F im mode toks lps) {y : Node → scalar.TransitionState} (reads : ∀ lp ∈ lps, y lp.node = lp.transitions) :
    (∃ (it : Node → alloc.collections.btree.map.IntoValues PacketId Packet alloc.alloc.Global) (resident : Node → List Packet) (segments : Node → Slice Packet),
      (∀ n ∈ im.nodes.val, TcpProof.Bank.Reads (reader H M) (it n) (resident n) ∧
        scalar.TransitionState.new_local (reader H M) im n (it n) (segments n) mode = ok (.Ok (y n))) ∧
      Handed im left resident (pinOf lps) segments) ∧
    ∀ lp ∈ lps, ∃ e, fel.FutureEvents.with_capacity P F 0#usize = ok e ∧ Filled P F (im.initial_events.val.filter fun e => decide (lp.node.id = e.target)) e lp.futures := by
  obtain ⟨_, names, listed⟩ := tokens_run L.tokens
  obtain ⟨order, once⟩ := node_order a L
  -- the packets and the segments of a node
  have find : ∀ n, ∃ (es : List (PacketId × Packet)) (segs : Slice Packet), n ∈ im.nodes.val → ∃ (s : cpu.start.Share H M), ∃ lp ∈ lps,
      lp.node = n ∧ Share P F im toks lp.lp_slot.val s ∧ Built im mode lp.lp_slot.val s lp ∧ es = s.packets.entries ∧ segs = alloc.vec.Vec.deref s.tcp_segments := by
    intro n
    by_cases mem : n ∈ im.nodes.val
    · obtain ⟨lp, inside, own⟩ := List.mem_map.mp (order.mem_iff.mpr mem)
      obtain ⟨s, S, B⟩ := L.each lp inside
      exact ⟨_, _, fun _ => ⟨s, lp, inside, own, S, B, rfl, rfl⟩⟩
    · exact ⟨[], alloc.vec.Vec.deref (alloc.vec.Vec.new _), fun h => absurd h mem⟩
  choose es segs at' using find
  refine ⟨⟨fun n => ⟨es n⟩, fun n => (es n).map (·.2), segs, fun n mem => ?_, ?_⟩, fun lp mem => ?_⟩
  · obtain ⟨s, lp, inside, own, S, B, eq, eq'⟩ := at' n mem
    refine ⟨reads_all _, ?_⟩
    have := B.state
    rw [own, ← reads lp inside, own] at this
    dsimp only
    rw [eq, eq']; exact this
  · refine handed_of (toks := toks) (P := P) (F := F) a stays names listed fun n mem => ?_
    obtain ⟨s, lp, inside, own, S, B, eq, eq'⟩ := at' n mem
    refine ⟨_, s, own ▸ B.node, S, by rw [eq], fun q => ⟨?_, fun ⟨id, pinned, is⟩ => ⟨lp, inside, own, id, B.pinned ▸ pinned, is⟩⟩, by rw [eq']; simp [alloc.vec.Vec.deref, Slice.from_val]⟩
    rintro ⟨lp', inside', own', id, pinned, is⟩
    cases List.inj_on_of_nodup_map once inside' inside (own'.trans own.symm)
    exact ⟨id, B.pinned ▸ pinned, is⟩
  · obtain ⟨s, S, B⟩ := L.each lp mem
    obtain ⟨e, new, filled⟩ := S.futures
    refine ⟨e, new, B.futures ▸ ?_⟩
    have : targets im lp.lp_slot.val = fun e => decide (lp.node.id = e.target) := funext fun e => by simp [targets, B.node]
    exact this ▸ filled

section
variable {HeapT A Y D : Type} [Ord D] {c : Containers HeapT D A} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT D Start.State)} {mode : scalar.ObservationMode}

/-- **The multicore engine from its loader to its end gives the state of the serial engine**, for an image that the validator accepted. The coordinator calls `share_all`
    and deals the slots to `n` workers. Worker `w` gets the shares of the slots `mine w` and opens the LPs `parts w`. `y` reads the state of each LP. The rounds start from these states, and the LPs pin the packets that the loader pinned. The other premises are those of `accepted_multicore`. `ordered` is a fact about the type of a table of SACK blocks (`SackOrdered`). -/
theorem loaded_multicore (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last') (ordered : SackOrdered im)
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Accept.Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT D} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the loader
    {T : Type} {OP : core.ops.function.Fn T Usize Bool} {owned : T} (every : ∀ k, OP.call owned k = ok true) {shares : alloc.vec.Vec (cpu.start.Share H M)} {count : U64}
    (share : cpu.start.share_all P F OP im owned = ok (.Ok (shares, count))) {slots : alloc.vec.Vec (Usize × event.NodeId)} (all : Numbered im slots.val)
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (Usize × event.NodeId))} (deals : cpu.start.deal dealing slots loads n = ok lists)
    {mine : Fin n.val → alloc.vec.Vec (Usize × event.NodeId)} (starts : ∀ w, lists.val[w.val]? = some (mine w))
    {got : Fin n.val → alloc.vec.Vec (Usize × cpu.start.Share H M)} (gives : ∀ w, Given shares.val (mine w).val (got w).val)
    {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp H M)} (opens : ∀ w, cpu.start.build_owned_lps P F im mode (got w) = ok (.Ok (parts w)))
    {y : Node → Start.State} (reads : ∀ lp ∈ together parts, y lp.node = lp.transitions)
    -- the rounds
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128} {w : Node → Seat}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1)
    (rounds : Rounds c.marks HPCC SPRAY im.nodes.val (pinOf (together parts)) delay stop (seated c.marks (canonicalizeEvents (im.initial_events.val.map (project c.marks))) y) w) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    ∃ after, Point r last final final after [] ∧ Whole c.marks (Left r) (pinOf (together parts)) (x, y) final after.pending [] w := by
  obtain ⟨_, V⟩ := a.passed
  have start : Start.Starts im mode x := Start.new_starts new
  have stays : ∀ p ∈ imported im, (Left (Start.first HPCC SPRAY TRIM c d sides im x log).setting p.id.val ↔ Loose im p) := fun p mem =>
    V.spare_iff (l := Start.first HPCC SPRAY TRIM c d sides im x log) start Start.first_whole mem
  obtain ⟨_, L⟩ := built (node_ids a) every share all deals starts gives opens
  obtain ⟨⟨it, resident, segments, locals, handed⟩, _⟩ := started a stays L reads
  exact accepted_multicore a ordered new o tables ops startup calls memory locals handed full least ends rounds

end

end SetupProof
