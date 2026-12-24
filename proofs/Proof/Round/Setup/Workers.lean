import Proof.Round.Setup.Handed
import Proof.Round.Multicore

/-! # The run of the multicore engine from its loader on

`started` states what the workers have when `build_owned_lps` returns: one LP for each node of the image, in the order of the image, with the state that `new_local` made, with the packets that `Handed`
asks for, and with an event list that got the events for this LP. `loaded_multicore` is `accepted_multicore` with the loader in the place of its premises about the start of the workers. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof RoundProof RoundProof.Opening DaysExecutor DispatchSpec EventProof
open DispatchProof.Start hiding State Packet Table packets
open FelProof FelProof.Live

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {HPCC SPRAY SWIFT : Bool} {im : image.SimulationImage} {last' : DispatchProof.Accept.Notes} {n : Node}

/-- The packets that the worker of LP `n` pins: `pinned_packets` of its LP. -/
def pinOf (lps : List (cpu.CpuLp H M)) (n : Node) (q : Nat) : Prop := ∃ lp ∈ lps, lp.node = n ∧ ∃ id ∈ lp.pinned_packets.entries, id.val = q

theorem node_ids (a : Accept.Accepted HPCC SPRAY SWIFT im last') : (im.nodes.val.map (·.id)).Nodup := by
  obtain ⟨_, V⟩ := passed_of a
  have := V.ids
  rw [show (fun d : Node => d.id.val) = UScalar.val ∘ (·.id) from rfl, ← List.map_map] at this
  exact this.of_map _

/-- **The loader makes one LP for each node**, in the order of the image. -/
theorem node_order {T : Type} {OP : core.ops.function.Fn T Usize Bool} {owned : T} (a : Accept.Accepted HPCC SPRAY SWIFT im last') (every : ∀ k, OP.call owned k = ok true)
    {mode : scalar.ObservationMode} {lps : alloc.vec.Vec (cpu.CpuLp H M)} {count : U64} (run : cpu.start.build_owned_lps P F OP im mode owned = ok (.Ok (lps, count))) :
    lps.val.map (·.node) = im.nodes.val ∧ (lps.val.map (·.node)).Nodup := by
  obtain ⟨_, _, _, long, _, all⟩ := built (node_ids a) every run
  have order : lps.val.map (·.node) = im.nodes.val := by
    refine List.ext_getElem (by simp [long]) fun k low low' => ?_
    obtain ⟨s, _, _, B⟩ := all k _ (List.getElem?_eq_getElem (by simpa using low))
    have := B.node
    rw [List.getElem?_eq_getElem low'] at this
    simpa using (Option.some.inj this).symm
  exact ⟨order, order ▸ (node_ids a).of_map _⟩

/-- **What the workers have when the loader returns.** `y` reads the state of each LP. `left` are the packets that go nowhere in the serial engine. -/
theorem started {T : Type} {OP : core.ops.function.Fn T Usize Bool} {owned : T} (a : Accept.Accepted HPCC SPRAY SWIFT im last') (O : Owned im) (arriving : im.spray.isSome = true → Arriving im)
    (packets : im.initial_packets.val.length ≤ 2 ^ 30) {left : Nat → Prop} (stays : ∀ d ∈ imported im, (left d.id.val ↔ Loose im d)) (every : ∀ k, OP.call owned k = ok true)
    {mode : scalar.ObservationMode} {lps : alloc.vec.Vec (cpu.CpuLp H M)} {count : U64} (run : cpu.start.build_owned_lps P F OP im mode owned = ok (.Ok (lps, count)))
    {y : Node → scalar.TransitionState} (reads : ∀ lp ∈ lps.val, y lp.node = lp.transitions) :
    lps.val.map (·.node) = im.nodes.val ∧ (∀ (k : Nat) lp, lps.val[k]? = some lp → lp.lp_slot.val = k) ∧
    (∃ (it : Node → alloc.collections.btree.map.IntoValues PacketId Packet alloc.alloc.Global) (resident : Node → List Packet) (segments : Node → Slice Packet),
      (∀ n ∈ im.nodes.val, TcpProof.Bank.Reads (reader H M) (it n) (resident n) ∧ (resident n).length ≤ 2 ^ 30 ∧
        scalar.TransitionState.new_local (reader H M) im n (it n) (segments n) mode = ok (.Ok (y n))) ∧
      Handed im left resident (pinOf lps.val) segments) ∧
    ∀ lp ∈ lps.val, ∃ e, fel.FutureEvents.with_capacity P F 0#usize = ok e ∧ Filled P F (im.initial_events.val.filter fun e => decide (lp.node.id = e.target)) e lp.futures := by
  have ids := node_ids a
  obtain ⟨toks, shares, tokens, long, long', all⟩ := built ids every run
  obtain ⟨_, names, listed⟩ := tokens_run tokens
  obtain ⟨order, _⟩ := node_order a every run
  have nodes : im.nodes.val.Nodup := ids.of_map _
  -- the packets and the segments of a node
  have find : ∀ n, ∃ (es : List (PacketId × Packet)) (segs : Slice Packet), n ∈ im.nodes.val → ∃ (k : Nat) (s : cpu.start.Share H M) (lp : cpu.CpuLp H M),
      im.nodes.val[k]? = some n ∧ lps.val[k]? = some lp ∧ lp.node = n ∧ Share P F im toks k s ∧ Built im mode k s lp ∧ es = s.packets.entries ∧ segs = alloc.vec.Vec.deref s.tcp_segments := by
    intro n
    by_cases mem : n ∈ im.nodes.val
    · obtain ⟨k, here⟩ := List.getElem?_of_mem mem
      have low : k < lps.val.length := long ▸ (List.getElem?_eq_some_iff.mp here).1
      obtain ⟨s, _, S, B⟩ := all k _ (List.getElem?_eq_getElem low)
      exact ⟨_, _, fun _ => ⟨k, s, _, here, List.getElem?_eq_getElem low, Option.some.inj (B.node.symm.trans here), S, B, rfl, rfl⟩⟩
    · exact ⟨[], alloc.vec.Vec.deref (alloc.vec.Vec.new _), fun h => absurd h mem⟩
  choose es segs at' using find
  refine ⟨order, fun k lp here => ?_, ⟨fun n => ⟨es n⟩, fun n => (es n).map (·.2), segs, fun n mem => ?_, ?_⟩, fun lp mem => ?_⟩
  · obtain ⟨s, _, _, B⟩ := all k lp here; exact B.slot
  · obtain ⟨k, s, lp, here, there, own, S, B, eq, eq'⟩ := at' n mem
    refine ⟨reads_all _, ?_, ?_⟩
    · -- different ids, all of the image
      dsimp only
      rw [eq]
      have sub : (s.packets.entries.map (·.2)).Subperm im.initial_packets.val := by
        refine List.subperm_of_subset ?_ fun d mem => ?_
        · have : (s.packets.entries.map (·.2)).map (·.id) = s.packets.entries.map (·.1) := by
            rw [List.map_map]; exact List.map_congr_left fun e me => (S.sound.real e me).2
          exact List.Nodup.of_map (·.id) (this ▸ S.sound.keyed)
        · obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem; exact (S.sound.real e me).1
      exact sub.length_le.trans packets
    · have := B.state
      rw [own, ← reads lp (List.mem_of_getElem? there), own] at this
      dsimp only
      rw [eq, eq']; exact this
  · refine handed_of (toks := toks) (P := P) (F := F) a O arriving stays names listed fun n mem => ?_
    obtain ⟨k, s, lp, here, there, own, S, B, eq, eq'⟩ := at' n mem
    refine ⟨k, s, here, S, by rw [eq], fun q => ⟨?_, fun ⟨id, pinned, is⟩ => ⟨lp, List.mem_of_getElem? there, own, id, B.pinned ▸ pinned, is⟩⟩, by rw [eq']; simp [alloc.vec.Vec.deref, Slice.from_val]⟩
    rintro ⟨lp', mem', own', id, pinned, is⟩
    obtain ⟨j, there'⟩ := List.getElem?_of_mem mem'
    obtain ⟨_, _, _, B'⟩ := all j lp' there'
    have low := (List.getElem?_eq_some_iff.mp here).1
    have : k = j := (List.Nodup.getElem?_inj low nodes).mp (here.trans (own' ▸ B'.node).symm)
    subst this
    cases Option.some.inj (there.symm.trans there')
    exact ⟨id, B.pinned ▸ pinned, is⟩
  · obtain ⟨k, here⟩ := List.getElem?_of_mem mem
    obtain ⟨s, _, S, B⟩ := all k lp here
    obtain ⟨e, new, filled⟩ := S.futures
    refine ⟨e, new, B.futures ▸ ?_⟩
    have : targets im k = fun e => decide (lp.node.id = e.target) := funext fun e => by simp [targets, B.node]
    exact this ▸ filled

section
variable {HeapT A Y D : Type} [Ord D] {c : Containers HeapT D A} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT D Start.State)} {mode : scalar.ObservationMode}

/-- **The multicore engine from its loader to its end gives the state of the serial engine**, for an image that the validator accepted. `run` is the call of the loader that builds the LPs of all nodes,
    and `y` reads the state of each LP. The rounds start from these states, and the LPs pin the packets that the loader pinned. The other premises are those of `accepted_multicore`. -/
theorem loaded_multicore (a : Accept.Accepted false SPRAY SWIFT im last') (O : Owned im) (packets : im.initial_packets.val.length ≤ 2 ^ 30) (wire : (placed im).length ≤ 2 ^ 30)
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first false SPRAY c d sides im x log).setting.image}
    (o : Start.Driven (Start.first false SPRAY c d sides im x log).setting t) (tables : Accept.Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false SPRAY SWIFT)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT D} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first false SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the loader
    {T : Type} {OP : core.ops.function.Fn T Usize Bool} {owned : T} (every : ∀ k, OP.call owned k = ok true) {lps : alloc.vec.Vec (cpu.CpuLp H M)} {count : U64}
    (run : cpu.start.build_owned_lps P F OP im mode owned = ok (.Ok (lps, count))) {y : Node → Start.State} (reads : ∀ lp ∈ lps.val, y lp.node = lp.transitions)
    (arriving : im.spray.isSome = true → Arriving im)
    -- the rounds
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128} {w : Node → Seat}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1)
    (rounds : Rounds c.marks SPRAY im.nodes.val (pinOf lps.val) delay stop (seated c.marks (canonicalizeEvents (im.initial_events.val.map (project c.marks))) y) w)
    -- both ends of a flow of Swift have a state of Swift
    (ended : SWIFT = true → HostArm.SwiftEnds im := by nofun) :
    let r := (Start.first false SPRAY c d sides im x log).setting
    ∃ after, Point r last final final after [] ∧ Whole c.marks (Left r) (pinOf lps.val) (x, y) final after.pending [] w := by
  obtain ⟨_, V⟩ := passed_of a
  have start : Start.Starts im mode x := Start.new_starts packets wire new
  have stays : ∀ p ∈ imported im, (Left (Start.first false SPRAY c d sides im x log).setting p.id.val ↔ Loose im p) := fun p mem =>
    V.spare_iff (l := Start.first false SPRAY c d sides im x log) start mem
  obtain ⟨_, _, ⟨it, resident, segments, locals, handed⟩, _⟩ := started a O arriving packets stays every run reads
  exact accepted_multicore a packets wire new o tables ops fallback startup calls memory locals handed arriving full least ends rounds ended

end

end SetupProof
