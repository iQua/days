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
open SetupProof (pinOf)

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
  · obtain ⟨⟨_, _, _, _, _, rep⟩, _, sync⟩ := id P₀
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

variable [Ord M] {SPRAY SWIFT : Bool} {d : Driver A Start.State Y} {sides : Sides} {x : Start.State} {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **At the end of the threads the coordinator has the last state of the serial engine** (`Last`), under the premises of `accepted_threads`. -/
theorem accepted_last (a : Accepted false SPRAY SWIFT im last') (packets : im.initial_packets.val.length ≤ 2 ^ 30) (wire : (placed im).length ≤ 2 ^ 30)
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first false SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first false SPRAY c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false SPRAY SWIFT)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first false SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the loader
    {B : Type} {OP : core.ops.function.Fn B Usize Bool} {owned : B} (every : ∀ k, OP.call owned k = ok true) {lps : alloc.vec.Vec (cpu.CpuLp HeapT M)} {count : U64}
    (run : cpu.start.build_owned_lps c.store.heap c.store.map OP im mode owned = ok (.Ok (lps, count))) (arriving : im.spray.isSome = true → Opening.Arriving im)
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
    (runs : ∀ w, Worker.Thread c p false SPRAY L out said heard n (number w) (parts w) (h w) (workers w))
    (leading : Coordinator.Thread C told took n delay stop k coordinator) (delivered : Delivered n h k) :
    let r := (Start.first false SPRAY c d sides im x log).setting
    final.image = im ∧ final.observation_mode = mode ∧
      ∃ o after z, Point r last final final after [] ∧ Last c (RoundProof.Left r) (pinOf lps.val) o final after.pending z coordinator.lps.val := by
  intro r
  obtain ⟨_, V⟩ := SetupProof.passed_of a
  have start : Start.Starts im mode x := new_starts packets wire new
  have stays : ∀ p ∈ imported im, (RoundProof.Left r p.id.val ↔ Loose im p) := fun p mem => V.spare_iff (l := Start.first false SPRAY c d sides im x log) start mem
  obtain ⟨order, _⟩ := SetupProof.node_order a every run
  obtain ⟨y, reads, after, z, P, W, holds, dealt', nodes⟩ := accepted_threads a packets wire new o tables ops fallback startup calls memory every run arriving deals locates starts full least ends fits pushes hears leads
    runs leading delivered
  obtain ⟨before, init, P₀, E⟩ := accepted_shipped a start o tables ops fallback startup calls memory
  obtain ⟨_, _, ⟨it, resident, segments, locals, _⟩, _⟩ := SetupProof.started a arriving packets stays every run reads
  have still := still_of P.sync
  have net : final.image = im := still.image
  obtain ⟨⟨q, _, _, _, stop', rep⟩, _, sync⟩ := id P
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
      have L := new_local_starts (locals n mem).1 (locals n mem).2.1 (locals n mem).2.2
      have role := L.role
      cases kind : n.kind with
      | Host => simp only [kind] at role; obtain ⟨_, _, _, _, loaded⟩ := role; exact unrecorded loaded.unused
      | Switch => simp only [kind] at role; obtain ⟨_, _, _, _, loaded⟩ := role; exact unrecorded loaded.unused⟩
    live := fun q x here => by
      obtain ⟨x', here', alive⟩ := live_iff.mp (by rw [Ended.live (l := Start.first false SPRAY c d sides im _ log) ended V start here]; nofun)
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
      exact id ▸ SetupProof.spare_pinned a every run mem ((stays d mem).mp (id ▸ left))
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

end EndCode
