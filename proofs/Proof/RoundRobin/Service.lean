import Proof.RoundRobin.Drain
import Proof.RoundRobin.Offer
import Proof.RoundRobin.Records
import Proof.Queue.Role

/-! One service opportunity on an admitted switch. A ready event is
only a wake token. No hypothesis relates its payload to the winner.
The queue identifier is zero because a switch LP owns one queue. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.event RustTime.scalar RustTime.image RustTime.model
open PfcControl PortQueue SwitchRole

variable {K Q T C P F : Type} {ops : pfc.host.Queue Q}
  {ctrl : pfc.reception.Controllers C} {sets : Option (Reception.Sets C)}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {store : P} {image : F}
  {classes : Switch.KindRead F} {ids : Q → List PayloadId} {queue : Q}
  {lanes : pfc.order.Lane K} {contents : K → List U64} {find : Lookup T} {ctx : T}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask}
  {xs : Packets} {hop : Switch.Hop} {input : pfc.order.Eligible}
  {kind : RoundSpec.Kind} {q d : Vec U64} {u : U64} {e : Event}

abbrev ServiceRun (Fair K Q : Type) :=
  Result (core.result.Result (Option round_robin.Service) ExecutionError ×
    SchedulerKind Fair × pfc.egress.Buffer K × Q × Option PayloadId)

/-- The arm's two calls: the scheduler chooses among the eligible packets,
and `serve` commits the choice. `link` reads the incoming link of the packet
at the chosen rank, between the two calls. -/
def served {Fair : Type} (lanes : pfc.order.Lane K) (ops : pfc.host.Queue Q) (find : Lookup T)
    (link : PacketDescriptor → Option LinkId)
    (e : Event) (id : U64) (kind : SchedulerKind Fair) (input : pfc.order.Eligible)
    (b : pfc.egress.Buffer K) (queue : Q) (ctx : T) (full : Bool) : ServiceRun Fair K Q := do
  let (choice, kind) ← round_robin.choose kind input.packets.deref e.target full
  match choice with
  | .Err fault => ok (.Err fault, kind, b, queue, none)
  | .Ok none => ok (.Ok none, kind, b, queue, none)
  | .Ok (some choice) => do
    let d ← Vec.index (core.slice.index.SliceIndexUsizeSlice PacketDescriptor) input.packets choice.rank
    let (r, rest) ← round_robin.serve lanes ops find e id kind input choice (link d) b queue none ctx
    ok (match r with
      | .Ok s => .Ok (some s)
      | .Err fault => .Err fault, rest)

/-- All mutable outputs of the extracted step. In particular the
post-service PFC buffer and the debit of the physical queue belong
to the same selected packet as both scheduler snapshots. -/
def ServiceView {Fair : Type} (lanes : pfc.order.Lane K) (contents : K → List U64)
    (b : pfc.egress.Buffer K) (cursor : U64) (ids : Q → List PayloadId) (queue : Q)
    (waiting : List Traffic) (mask : Pfc.PauseMask) (e : Event) (full : Bool)
    (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64) (run : ServiceRun Fair K Q) : Prop :=
  let initial := profile kind q d u
  let contenders := RoundSpec.offered mask waiting
  (contenders = [] ∧ RoundSpec.ready initial mask waiting = .ok none ∧
    run = ok (.Ok none, wrap Fair kind q d u, b, queue, none)) ∨
  ∃ result rank, ∃ (s : PfcSelection) (bound : s.priority.val < 8), ∃ d' u' b' rest update row,
    RoundSpec.ready initial mask waiting = .ok (some result) ∧
    RoundSpec.Removal mask waiting result rank s.position.val (Switch.winner s).1
      ((ids rest).map UScalar.val) ∧
    profile kind q d' u' = result.after ∧
    run = ok (.Ok (some ⟨s.packet.id, s.packet, update, row⟩),
      wrap Fair kind q d' u', b', rest, some s.packet.id) ∧
    ids rest = (ids queue).eraseIdx s.position.val ∧
    Switch.StartView lanes contents b b' (some s.packet.id) waiting mask e cursor s
      bound (.Ok ()) (.Ok (s.packet.id, update)) ∧
    Reports row (RoundSpec.observation full (EventProof.key e.key) e.target.val 0
      initial contenders result)

private abbrev noOp (Fair : Type) (lanes : pfc.order.Lane K) (ops : pfc.host.Queue Q)
    (find : Lookup T) :=
  round_robin.serve.closure.Insts.CoreOpsFunctionFnOncePairShared5QPayloadIdResultTupleExecutionError
    Fair lanes ops find

private theorem start (Fair : Type) (find : Lookup T) {s : PfcSelection}
    (sel : Switch.Selected b.order.isSome m hop xs s)
    (pre : Switch.BufferView contents b (xs.map (Switch.traffic hop)) cursor)
    (deque : Deque ops ids queue) (ds : Descriptors read flows store image (ids queue) xs)
    (rings : Switch.Storage.Rings lanes contents) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val) :
    ∃ b' rest update,
      pfc.egress.start lanes ops (noOp Fair lanes ops find) e 0#u64 s b queue none () =
        ok (.Ok (s.packet.id, update), b', rest, some s.packet.id) ∧
      ids rest = (ids queue).eraseIdx s.position.val ∧
      Switch.StartView lanes contents b b' (some s.packet.id) (xs.map (Switch.traffic hop))
        m e cursor s sel.class_bound (.Ok ()) (.Ok (s.packet.id, update)) := by
  obtain ⟨out, b', rest, busy, answer, run, call, erase, view⟩ :=
    sel.start (work := noOp Fair lanes ops find) (ctx := ()) pre deque ds rings e phase positive
      (fun _ _ => ⟨.Ok (), rfl⟩)
  change ok (.Ok () : Switch.Status) = ok answer at call
  rw [ok.injEq] at call
  subst answer
  obtain ⟨update, rfl, rfl, service, pressure, depth, order, next⟩ := view
  exact ⟨_, _, _, run, erase, _, rfl, rfl, service, pressure, depth, order, next⟩

theorem serve_refines (Fair : Type) (full : Bool)
    (pre : Switch.BufferView contents b (xs.map (Switch.traffic hop)) cursor)
    (deque : ∀ r, Deque ops ids r) (ds : Descriptors read flows store image (ids queue) xs)
    (rings : Switch.Storage.Rings lanes contents) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val)
    (unique : ((ids queue).map UScalar.val).Nodup)
    (lookup : Reads find ctx ((xs.map (Switch.traffic hop)).map RoundSpec.packet))
    (aligned : Offers b.order.isSome m hop xs input)
    {link : PacketDescriptor → Option LinkId} (links : ∀ v ∈ xs, link v.2 = hop v.1 v.2.kind)
    (wf : Shape q d u) (bounds : Frames kind q xs) :
    ServiceView lanes contents b cursor ids queue (xs.map (Switch.traffic hop)) m e full kind q d u
      (served lanes ops find link e 0#u64 (wrap Fair kind q d u) input b queue ctx full) := by
  let waiting := xs.map (Switch.traffic hop)
  let physical := waiting.map RoundSpec.packet
  let eligible := input.packets.deref
  have offers : eligible.val.map packet = RoundSpec.offered m waiting := aligned.packets
  by_cases empty : eligible.val = []
  · have idle : RoundSpec.offered m waiting = [] := by rw [← offers, empty, List.map_nil]
    left
    refine ⟨idle, ?_, ?_⟩
    · change RoundSpec.ready _ m waiting = _
      rw [RoundSpec.ready, idle]
      rfl
    · simp only [served, round_robin.choose, snapshot_refines,
        select_idle (wrap Fair kind q d u) input.packets.deref e.target empty,
        bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨rank, steps, x, paid, u', choose, pos, live, model⟩ :=
    scheduler_select_position_refines Fair kind q d u e.target eligible empty wf
      (aligned.capacity bounds d u)
  obtain ⟨v, inside, named, make⟩ := aligned.winner pos
  subst named
  obtain ⟨s, win, rankEq, sel, fields⟩ := make (link v.2) (links v inside)
  have pos' : input.packets.val[rank.val]? = some v.2 := by simpa [eligible, Vec.deref] using pos
  obtain ⟨d0, dget, dval⟩ := Protocols.success (Vec.index_usize_spec input.packets rank
    (List.getElem?_eq_some_iff.mp pos').choose)
  have same : d0 = v.2 := dval.trans (List.getElem?_eq_some_iff.mp pos').choose_spec
  subst same
  obtain ⟨b', rest, update, started, erase, view⟩ :=
    start Fair find sel pre (deque queue) ds rings phase positive
  have actual : (ids queue).map UScalar.val = waiting.map Traffic.payload := by
    simp [ds.ids_match, waiting, Switch.traffic, Function.comp_def]
  have allIds : (ids queue).map UScalar.val = physical.map Packet.id := by
    rw [actual]
    simp only [physical, List.map_map, Function.comp_def, RoundSpec.packet]
  have saved : (ids rest).map UScalar.val =
      (waiting.map Traffic.payload).eraseIdx s.position.val := by
    rw [erase, ← List.eraseIdx_map, actual]
  have found : physical[s.position.val]? = some (packet s.packet) := by
    rw [show physical = waiting.map RoundSpec.packet from rfl, List.getElem?_map, sel.pick.payload.1]
    rfl
  obtain ⟨d', drain, after⟩ := drain_refines Fair kind q paid u' live lookup
    (by rwa [← allIds]) found (deque rest) (by rw [erase, ← List.eraseIdx_map, allIds, List.eraseIdx_map])
  obtain ⟨row, record, reports⟩ := record_refines Fair kind full e 0#u64 q d d' u u'
    eligible s.packet steps
  let result : RoundSpec.Service := ⟨packet s.packet, profile kind q d' u', steps.val⟩
  right
  refine ⟨result, rank.val, s, sel.class_bound, d', u', b', rest, update, row, ?_,
    ⟨rankEq, sel.pick.payload.1, rfl, saved⟩, rfl, ?_, erase, view, ?_⟩
  · change RoundSpec.ready _ m waiting = .ok (some result)
    rw [RoundSpec.ready, ← offers]
    have exactChoice := model physical
    rw [← fields, ← after] at exactChoice
    exact exactChoice
  · unfold noOp at started
    simp only [served, round_robin.choose, round_robin.serve, snapshot_refines, show input.packets.deref = eligible from rfl,
      choose, Vec.index_slice_index, dget, win, started, drain, record, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, bind_ok, uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  · rw [offers] at reports
    exact reports


/-- The eligible branch of switch_tx_ready in program order. A busy
port consumes the reservation and rejects the event before selection.
Otherwise even a delayed wake uses the current candidates and mask. -/
theorem switch_tx_ready_refines (Fair : Type) (full : Bool)
    (pre : Switch.BufferView contents b (xs.map (Switch.traffic hop)) cursor)
    (deque : ∀ r, Deque ops ids r) (ds : Descriptors read flows store image (ids queue) xs)
    (labels : Switch.Classified classes image xs)
    (counts : Gates ctrl sets m) (active : Switch.Active false b.order.isSome m)
    {link : PacketDescriptor → Option LinkId} (links : ∀ v ∈ xs, link v.2 = hop v.1 v.2.kind)
    (rings : Switch.Storage.Rings lanes contents) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val)
    (unique : ((ids queue).map UScalar.val).Nodup)
    (lookup : Reads find ctx ((xs.map (Switch.traffic hop)).map RoundSpec.packet))
    (wf : Shape q d u) (bounds : Frames kind q xs)
    (egress : LinkId) (busy : Option PayloadId) (pending : Bool) :
    ∃ eligible, pfc.order.candidates ops ctrl read classes queue sets store image =
        ok (.Ok eligible) ∧
      eligible.packets.deref.val.map packet = RoundSpec.offered m (xs.map (Switch.traffic hop)) ∧
      (match busy with
       | some _ => pfc.egress.claim e egress busy pending =
           ok (.Err (.SwitchAlreadyTransmitting e.target egress), false)
       | none => pfc.egress.claim e egress busy pending = ok (.Ok (), false) ∧
           ServiceView lanes contents b cursor ids queue (xs.map (Switch.traffic hop)) m e full kind q d u
             (served lanes ops find link e 0#u64 (wrap Fair kind q d u) eligible b queue ctx full)) := by
  obtain ⟨eligible, run, aligned⟩ := candidates_refines hop (deque queue) ds labels counts active
  refine ⟨_, run, aligned.packets, ?_⟩
  have claim := (Switch.claim_refines e egress busy pending m (xs.map (Switch.traffic hop)) cursor).1
  cases busy with
  | some _ => exact claim
  | none =>
    exact ⟨claim, serve_refines Fair full pre deque ds rings phase positive unique lookup aligned links wf bounds⟩

/-- The link formula uses the size of the physical selection. The
possibly stale wake token plays no part in serialization. -/
theorem service_times {result : RoundSpec.Service} {s : PfcSelection} {waiting : List Traffic}
    {rank : Nat} {rest : List Nat}
    (hit : RoundSpec.Removal m waiting result rank s.position.val (Switch.winner s).1 rest)
    (now rate prop : Nat) (positive : 0 < rate) :
    QueueSpec.serviceTimes now s.packet.size_bytes.val rate prop =
      (now + DaysExecutor.serializationTimeNs result.selected.sizeBytes rate,
        now + DaysExecutor.serializationTimeNs result.selected.sizeBytes rate + prop) := by
  rw [QueueRole.service_times _ _ _ _ positive, ← hit.2.2.1]
  rfl

end RoundProof
