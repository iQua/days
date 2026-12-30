import Proof.Queue.Arrival
import Proof.Queue.Observation

/-! # The records of one packet event

`scalar::record` keeps the run's totals in every mode and, under full
observation, the retained descriptor, the arrival or departure row and the
switch queue's scheduler row. A marked switch arrival first writes the CE
bit of the resident packet. The sink exposes only raw operations; the
contract `SinkOps` states what each does to a view of the sink, and the
theorems below give every result of the shipped functions in that view. -/

namespace QueueRecord

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

abbrev Status := core.result.Result Unit ExecutionError

/-- A table write at one payload. -/
def put {V : Type} (f : PayloadId → Option V) (id : PayloadId) (v : V) : PayloadId → Option V :=
  fun q => if q.val = id.val then some v else f q

/-- The scheduler row the sink writes at an admitted arrival or at a
completion. Its content is the queue's (FIFO rows: `fifo_spec`). -/
inductive Moment
  | enqueue (node : NodeId) (key : EventKey) (packet : PacketDescriptor)
  | complete (node : NodeId) (key : EventKey) (packet : PacketDescriptor)

/-- What the records read and write. `rest` is everything else. -/
structure Records (B : Type) where
  full : Bool
  totals : RunSummary
  residents : PayloadId → Option ResidentPacket
  retained : PayloadId → Option PacketDescriptor
  arrivals : List (EventKey × PacketArrivalObservation)
  departures : List (EventKey × PacketDeparture)
  scheduled : List Moment
  rest : B

/-- A scheduler row is kept when the sink reports success. -/
def Records.schedule {B : Type} (r : Records B) (st : Status) (m : Moment) : Records B :=
  match st with
  | .Ok () => { r with scheduled := r.scheduled ++ [m] }
  | .Err _ => r

/-- The resident lookup at one state and payload: it reads the view's packet,
and its write-back stores a packet that keeps the payload of the one present,
or, for an absent payload, changes nothing. A store keyed by the packet's own
payload meets this; `record::marked` writes back only such a packet. -/
def ResidentAt {T B : Type} (ops : scalar.record.Sink T) (view : T → Records B) (t : T)
    (id : PayloadId) : Prop :=
  ∃ back, ops.resident t id = ok ((view t).residents id, back) ∧
    (∀ r, r.descriptor.id = id → (view t).residents id ≠ none →
      view (back (some r)) = { view t with residents := put (view t).residents id r }) ∧
    ((view t).residents id = none → view (back none) = view t)

/-- The sink's raw operations: reads, table writes, pushes and the
scheduler rows, whose status `sched` is the queue's. Nothing else in the
view changes. -/
structure SinkOps {T B : Type} (ops : scalar.record.Sink T) (view : T → Records B)
    (sched : Moment → Records B → Status) : Prop where
  full : ∀ t, ops.full t = ok (view t).full
  totals : ∀ t, ∃ back, ops.totals t = ok ((view t).totals, back) ∧
    ∀ s, view (back s) = { view t with totals := s }
  resident : ∀ t id, ResidentAt ops view t id
  retained : ∀ t id, ∃ back, ops.retained t id = ok ((view t).retained id, back) ∧
    (∀ d, view (back (some d)) = { view t with retained := put (view t).retained id d }) ∧
    ((view t).retained id = none → view (back none) = view t)
  retain : ∀ t d, ∃ u, ops.retain t d = ok u ∧
    view u = { view t with retained := put (view t).retained d.id d }
  arrived : ∀ t k r, ∃ u, ops.arrived t k r = ok u ∧
    view u = { view t with arrivals := (view t).arrivals ++ [(k, r)] }
  departed : ∀ t k r, ∃ u, ops.departed t k r = ok u ∧
    view u = { view t with departures := (view t).departures ++ [(k, r)] }
  enqueued : ∀ t n k p, ∃ u,
    ops.enqueued t n k p = ok (sched (.enqueue n k p) (view t), u) ∧
    view u = (view t).schedule (sched (.enqueue n k p) (view t)) (.enqueue n k p)
  completed : ∀ t n k p, ∃ u,
    ops.completed t n k p = ok (sched (.complete n k p) (view t), u) ∧
    view u = (view t).schedule (sched (.complete n k p) (view t)) (.complete n k p)

/-! ## Totals -/

def pair (p b : U128) : Nat × Nat := (p.val, b.val)

def totalsOf (s : RunSummary) : QueueSpec.Totals :=
  ⟨pair s.sourced_packets s.sourced_bytes, pair s.departed_packets s.departed_bytes,
    pair s.admitted_packets s.admitted_bytes, pair s.dropped_packets s.dropped_bytes,
    pair s.received_packets s.received_bytes, pair s.feedback_packets s.feedback_bytes⟩

def toDisposition : QueueSpec.Disposition → ArrivalDisposition
  | .admitted => .Admitted
  | .dropped => .Dropped
  | .delivered => .Delivered
  | .feedback => .Feedback

theorem max_eq : U128.max = QueueSpec.counterMax := by
  simp [U128.max, QueueSpec.counterMax, U128.numBits]

theorem add_spec (total : U128) (value : U64) (node : NodeId) :
    (total.val + value.val ≤ QueueSpec.counterMax →
      ∃ s : U128, s.val = total.val + value.val ∧
        scalar.record.add total value node = ok (.Ok (), s)) ∧
    (QueueSpec.counterMax < total.val + value.val →
      scalar.record.add total value node = ok (.Err (.CounterOverflow node), total)) := by
  have spec := U128.checked_add_bv_spec total (core.convert.num.FromU128U64.from value)
  rw [core.convert.num.FromU128U64.from_val_eq, max_eq] at spec
  constructor
  · intro fit
    cases h : U128.checked_add total (core.convert.num.FromU128U64.from value) with
    | none => rw [h] at spec; simp at spec; omega
    | some z =>
      rw [h] at spec
      refine ⟨z, spec.2.1, ?_⟩
      simp [scalar.record.add, lift, h, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch]
  · intro over
    cases h : U128.checked_add total (core.convert.num.FromU128U64.from value) with
    | some z => rw [h] at spec; simp at spec; omega
    | none =>
      simp [scalar.record.add, lift, h, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- One more packet: the shipped count is the specification's, and an
overflow of either total is the node's counter error. -/
theorem count_spec (p b : U128) (size : U64) (node : NodeId) :
    match QueueSpec.count (p.val, b.val) size.val with
    | some c => ∃ p' b' : U128, pair p' b' = c ∧
        scalar.record.count p b size node = ok (.Ok (), p', b')
    | none => ∃ p' b' : U128,
        scalar.record.count p b size node = ok (.Err (.CounterOverflow node), p', b') := by
  obtain ⟨fit1, over1⟩ := add_spec p 1#u64 node
  obtain ⟨fit2, over2⟩ := add_spec b size node
  simp only [QueueSpec.count]
  by_cases o1 : QueueSpec.counterMax < p.val + 1
  · simp only [o1, true_or, ite_true]
    refine ⟨p, b, ?_⟩
    simp [scalar.record.count, over1 (by simpa using o1),
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨p', hp, add1⟩ := fit1 (by simp; omega)
    by_cases o2 : QueueSpec.counterMax < b.val + size.val
    · simp only [o1, o2, or_true, ite_true]
      refine ⟨p', b, ?_⟩
      simp [scalar.record.count, add1, over2 o2, core.result.Result.Insts.CoreOpsTry.branch]
    · obtain ⟨b', hb, add2⟩ := fit2 (by omega)
      simp only [o1, o2, or_self, ite_false]
      refine ⟨p', b', ?_, ?_⟩
      · simp [pair, QueueSpec.add, hp, hb]
      · simp [scalar.record.count, add1, add2, core.result.Result.Insts.CoreOpsTry.branch]


/-! ## The retained descriptor -/

/-- For a well-formed sequence of observations, including an upstream
data packet seen after a downstream cut, prefer the untrimmed descriptor. -/
def merge (m : PayloadId → Option PacketDescriptor) (p : PacketDescriptor) :
    PayloadId → Option PacketDescriptor :=
  put m p.id (match m p.id with
    | some o => join o p
    | none => p)

def Records.observe {B : Type} (r : Records B) (p : PacketDescriptor) : Records B :=
  { r with retained := merge r.retained p }

variable {T B : Type} {ops : scalar.record.Sink T} {view : T → Records B}
  {sched : Moment → Records B → Status}

def Compatible {B : Type} (r : Records B) (p : PacketDescriptor) : Prop :=
  ∀ o, r.retained p.id = some o → Copies o p

theorem observe_spec (lib : SinkOps ops view sched) (t : T) (p : PacketDescriptor)
    (valid : Compatible (view t) p) :
    ∃ u, scalar.record.observe ops t p = ok (.Ok (), u) ∧ view u = (view t).observe p := by
  obtain ⟨back, call, written, absent⟩ := lib.retained t p.id
  cases h : (view t).retained p.id with
  | none =>
    obtain ⟨u, add, eq⟩ := lib.retain (back none) p
    refine ⟨u, by simp [scalar.record.observe, call, h, add], ?_⟩
    rw [eq, absent h]
    simp [Records.observe, merge, h]
  | some o =>
    refine ⟨back (some (join o p)),
      by simp [scalar.record.observe, call, h, merge_observed (valid o h)], ?_⟩
    rw [written]
    simp [Records.observe, merge, h]

/-- A rejected duplicate leaves the sink unchanged. -/
theorem observe_conflict (lib : SinkOps ops view sched) (t : T) (p : PacketDescriptor)
    (invalid : ¬ Compatible (view t) p) :
    ∃ u, scalar.record.observe ops t p = ok (.Err (.DuplicatePayload p.id), u) ∧
      view u = view t := by
  obtain ⟨back, call, written, _⟩ := lib.retained t p.id
  cases h : (view t).retained p.id with
  | none => exact (invalid fun _ present => by simp [h] at present).elim
  | some o =>
    have conflict : ¬ Copies o p := fun same => invalid (by simpa [Compatible, h] using same)
    refine ⟨back (some o), by simp [scalar.record.observe, call, h, merge_conflict conflict], ?_⟩
    have kept : put (view t).retained p.id o = (view t).retained := by
      funext id
      unfold put
      split
      · rename_i eq
        rw [UScalar.eq_of_val_eq eq, h]
      · rfl
    rw [written, kept]

/-- In the specification's terms, retention is `QueueSpec.retain`: the
original packet (when available), with the CE bit of every copy added. -/
theorem merge_spec (m : PayloadId → Option PacketDescriptor) (p : PacketDescriptor)
    (q : PayloadId) :
    (merge m p q).map QueueRole.packetOf =
      if q.val = p.id.val then
        some (QueueSpec.retain ((m p.id).map fun o => QueueRole.packetOf (original o p)) (QueueRole.packetOf p))
      else (m q).map QueueRole.packetOf := by
  unfold merge put
  split
  · have mark (o) : (original o p).ecn_marked = o.ecn_marked := by
      unfold original; split <;> first | rfl | (split <;> rfl)
    cases m p.id <;> simp [QueueSpec.retain, QueueRole.packetOf, join, mark]
  · rfl

private theorem retain_step (lib : SinkOps ops view sched) (t : T) (p : PacketDescriptor)
    (valid : (view t).full → Compatible (view t) p) :
    ∃ u, ((view t).full → scalar.record.observe ops t p = ok (.Ok (), u)) ∧
      ((view t).full = false → t = u) ∧
      view u = if (view t).full then (view t).observe p else view t := by
  cases h : (view t).full
  · exact ⟨t, by simp, by simp, by simp⟩
  · obtain ⟨u, call, eq⟩ := observe_spec lib t p (valid h)
    exact ⟨u, by simp [call], by simp, by simp [eq]⟩

/-! ## Counted events -/

/-- The records after the totals become `s`: under full observation the
descriptor is retained first. -/
def Records.counted {B : Type} (r : Records B) (p : PacketDescriptor) (s : RunSummary) :
    Records B :=
  { (if r.full then r.observe p else r) with totals := s }

def Records.arrived {B : Type} (r : Records B) (p : PacketDescriptor) (k : EventKey)
    (d : ArrivalDisposition) : Records B :=
  { r with arrivals := r.arrivals ++ [(k, ⟨p.id, k.time_ns, d⟩)] }

def Records.departed {B : Type} (r : Records B) (p : PacketDescriptor) (k : EventKey) :
    Records B :=
  { r with departures := r.departures ++ [(k, ⟨p.id, k.time_ns⟩)] }

/-- A host injection: the specification's sourced totals, with the
descriptor retained under full observation. -/
theorem sourced_refines (lib : SinkOps ops view sched) (t : T) (n : NodeId)
    (p : PacketDescriptor) (valid : (view t).full → Compatible (view t) p) :
    match (totalsOf (view t).totals).source (QueueRole.packetOf p) with
    | none => ∃ out, scalar.record.sourced ops t n p = ok (.Err (.CounterOverflow n), out)
    | some c => ∃ s out, totalsOf s = c ∧
        scalar.record.sourced ops t n p = ok (.Ok (), out) ∧ view out = (view t).counted p s := by
  obtain ⟨t1, obs, bare, v1⟩ := retain_step lib t p valid
  obtain ⟨back, tot, wb⟩ := lib.totals t1
  have same : (view t1).totals = (view t).totals := by rw [v1]; split <;> rfl
  have initial (hf : (view t).full = false) : ops.totals t = ok ((view t).totals, back) := by
    rw [bare hf, tot]
  have hc := count_spec (view t).totals.sourced_packets (view t).totals.sourced_bytes
    p.size_bytes n
  simp only [QueueSpec.Totals.source, totalsOf, pair, QueueRole.packetOf]
  rcases hcount : QueueSpec.count ((view t).totals.sourced_packets.val,
    (view t).totals.sourced_bytes.val) p.size_bytes.val with _ | c
  · rw [hcount] at hc
    obtain ⟨p', b', call⟩ := hc
    exact ⟨back { (view t1).totals with sourced_packets := p', sourced_bytes := b' }, by
      cases hf : (view t).full <;>
        simp [scalar.record.sourced, lib.full, hf, obs, initial, tot, same, call,
          core.result.Result.Insts.CoreOpsTry.branch]⟩
  · rw [hcount] at hc
    obtain ⟨p', b', rfl, call⟩ := hc
    refine ⟨{ (view t).totals with sourced_packets := p', sourced_bytes := b' },
      back { (view t1).totals with sourced_packets := p', sourced_bytes := b' }, ?_,
      by cases hf : (view t).full <;>
        simp [scalar.record.sourced, lib.full, hf, obs, initial, tot, same, call,
          core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    · simp [pair]
    · rw [wb, same, v1]
      rfl

/-- A completed transmission: the departed totals, then under full
observation the departure row and the queue's completion row, whose
status is the run's. -/
theorem departure_refines (lib : SinkOps ops view sched) (t : T) (n : NodeId)
    (p : PacketDescriptor) (k : EventKey) (valid : (view t).full → Compatible (view t) p) :
    match (totalsOf (view t).totals).depart (QueueRole.packetOf p) with
    | none => ∃ out, scalar.record.departure ops t n p k = ok (.Err (.CounterOverflow n), out)
    | some c => ∃ s out st, totalsOf s = c ∧
        scalar.record.departure ops t n p k = ok (st, out) ∧
        if (view t).full then
          st = sched (.complete n k p) (((view t).counted p s).departed p k) ∧
            view out = (((view t).counted p s).departed p k).schedule st (.complete n k p)
        else st = .Ok () ∧ view out = (view t).counted p s := by
  obtain ⟨t1, obs, bare, v1⟩ := retain_step lib t p valid
  obtain ⟨back, tot, wb⟩ := lib.totals t1
  have same : (view t1).totals = (view t).totals := by rw [v1]; split <;> rfl
  have initial (hf : (view t).full = false) : ops.totals t = ok ((view t).totals, back) := by
    rw [bare hf, tot]
  have hc := count_spec (view t).totals.departed_packets (view t).totals.departed_bytes
    p.size_bytes n
  simp only [QueueSpec.Totals.depart, totalsOf, pair, QueueRole.packetOf]
  rcases hcount : QueueSpec.count ((view t).totals.departed_packets.val,
    (view t).totals.departed_bytes.val) p.size_bytes.val with _ | c
  · rw [hcount] at hc
    obtain ⟨p', b', call⟩ := hc
    exact ⟨back { (view t1).totals with departed_packets := p', departed_bytes := b' }, by
      cases hf : (view t).full <;> simp [scalar.record.departure, lib.full, hf, obs, initial, tot, same, call,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · rw [hcount] at hc
    obtain ⟨p', b', rfl, call⟩ := hc
    let s := { (view t).totals with departed_packets := p', departed_bytes := b' }
    have vs : view (back { (view t1).totals with departed_packets := p', departed_bytes := b' }) =
        (view t).counted p s := by
      rw [wb, same, v1]
      rfl
    cases hf : (view t).full
    · refine ⟨s, back { (view t1).totals with departed_packets := p', departed_bytes := b' },
        .Ok (), by simp [pair, s], ?_, ?_⟩
      · simp [scalar.record.departure, lib.full, initial hf, same, call, hf, core.result.Result.Insts.CoreOpsTry.branch]
      · simp only [Bool.false_eq_true, ite_false, true_and]
        exact vs
    · obtain ⟨u, push, vu⟩ := lib.departed
        (back { (view t1).totals with departed_packets := p', departed_bytes := b' }) k
        ⟨p.id, k.time_ns⟩
      obtain ⟨w, row, vw⟩ := lib.completed u n k p
      rw [vu, vs] at row vw
      change ops.completed u n k p =
        ok (sched (.complete n k p) (((view t).counted p s).departed p k), w) at row
      change view w = (((view t).counted p s).departed p k).schedule
        (sched (.complete n k p) (((view t).counted p s).departed p k)) (.complete n k p) at vw
      simp only [same] at push
      refine ⟨s, w, sched (.complete n k p) (((view t).counted p s).departed p k),
        by simp [pair, s], ?_, ?_⟩
      · simp only [scalar.record.departure, lib.full, hf, obs hf, uncurry, tot, same, call,
          core.result.Result.Insts.CoreOpsTry.branch, ite_true, bind_ok,
          scalar.record.departed, push, row]
        cases sched (.complete n k p) _ <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · simp only [ite_true, true_and]
        exact vw

/-! ## Arrivals -/

/-- The pair of totals an arrival counts under, and its update. -/
def sel (s : RunSummary) : QueueSpec.Disposition → U128 × U128
  | .admitted => (s.admitted_packets, s.admitted_bytes)
  | .dropped => (s.dropped_packets, s.dropped_bytes)
  | .delivered => (s.received_packets, s.received_bytes)
  | .feedback => (s.feedback_packets, s.feedback_bytes)

def upd (s : RunSummary) (a b : U128) : QueueSpec.Disposition → RunSummary
  | .admitted => { s with admitted_packets := a, admitted_bytes := b }
  | .dropped => { s with dropped_packets := a, dropped_bytes := b }
  | .delivered => { s with received_packets := a, received_bytes := b }
  | .feedback => { s with feedback_packets := a, feedback_bytes := b }

theorem receive_none (s : RunSummary) (d : QueueSpec.Disposition) (bytes : Nat)
    (h : QueueSpec.count ((sel s d).1.val, (sel s d).2.val) bytes = none) :
    (totalsOf s).receive d bytes = none := by
  cases d <;> simp_all [QueueSpec.Totals.receive, totalsOf, pair, sel]

theorem receive_some (s : RunSummary) (d : QueueSpec.Disposition) (bytes : Nat) (a b : U128)
    (h : QueueSpec.count ((sel s d).1.val, (sel s d).2.val) bytes = some (pair a b)) :
    (totalsOf s).receive d bytes = some (totalsOf (upd s a b d)) := by
  cases d <;> simp_all [QueueSpec.Totals.receive, totalsOf, pair, sel, upd]

/-- The full-observation rows of an arrival: its row, then an admitted
packet's scheduler row. -/
theorem arrived_spec (lib : SinkOps ops view sched) (t : T) (n : NodeId) (p : PacketDescriptor)
    (k : EventKey) (d : ArrivalDisposition) :
    ∃ out, scalar.record.arrived ops t n p k d =
      ok ((match d with
        | .Admitted => sched (.enqueue n k p) ((view t).arrived p k d)
        | _ => .Ok ()), out) ∧
      view out = match d with
        | .Admitted => ((view t).arrived p k d).schedule
            (sched (.enqueue n k p) ((view t).arrived p k d)) (.enqueue n k p)
        | _ => (view t).arrived p k d := by
  obtain ⟨u, push, vu⟩ := lib.arrived t k ⟨p.id, k.time_ns, d⟩
  change view u = (view t).arrived p k d at vu
  cases d with
  | Admitted =>
    obtain ⟨w, row, vw⟩ := lib.enqueued u n k p
    rw [vu] at row vw
    refine ⟨w, ?_, vw⟩
    simp only [scalar.record.arrived, push, row, bind_ok]
    cases sched (.enqueue n k p) _ <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Dropped => exact ⟨u, by simp [scalar.record.arrived, push], vu⟩
  | Delivered => exact ⟨u, by simp [scalar.record.arrived, push], vu⟩
  | Feedback | Trimmed => exact ⟨u, by simp [scalar.record.arrived, push], vu⟩

/-- The shipped arrival on its four dispositions, in one form. -/
theorem arrival_eq (t : T) (n : NodeId) (p : PacketDescriptor) (k : EventKey)
    (d : QueueSpec.Disposition) (full : Bool) (u : T)
    (mode : ops.full t = ok full)
    (obs : full → scalar.record.observe ops t p = ok (.Ok (), u))
    (bare : full = false → t = u) :
    scalar.record.arrival ops t n p k (toDisposition d) = (do
      let (totals, back) ← ops.totals u
      let (r, i, i1) ← scalar.record.count (sel totals d).1 (sel totals d).2 p.size_bytes n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if full then
          let (r1, sink3) ← scalar.record.arrived ops (back (upd totals i i1 d)) n p k (toDisposition d)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), sink3)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame ExecutionError) residual
            ok (r2, sink3)
        else ok (core.result.Result.Ok (), back (upd totals i i1 d))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame ExecutionError) residual
        ok (r1, back (upd totals i i1 d))) := by
  cases full with
  | false =>
    have eq := bare rfl
    subst u
    cases d <;> simp only [scalar.record.arrival, mode, bind_ok, Bool.false_eq_true, ite_false, toDisposition] <;> rfl
  | true =>
    have good : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : Status) =
        ok (.Continue ()) := rfl
    cases d <;> simp only [scalar.record.arrival, mode, bind_ok, ite_true, obs rfl,
      good, uncurry, toDisposition] <;> rfl

/-- A processed arrival: the specification's totals under its
disposition, then under full observation its row and, for an admitted
packet, the queue's scheduler row, whose status is the run's. -/
theorem arrival_refines (lib : SinkOps ops view sched) (t : T) (n : NodeId)
    (p : PacketDescriptor) (k : EventKey) (d : QueueSpec.Disposition)
    (valid : (view t).full → Compatible (view t) p) :
    match (totalsOf (view t).totals).receive d p.size_bytes.val with
    | none => ∃ out,
        scalar.record.arrival ops t n p k (toDisposition d) = ok (.Err (.CounterOverflow n), out)
    | some c => ∃ s out st, totalsOf s = c ∧
        scalar.record.arrival ops t n p k (toDisposition d) = ok (st, out) ∧
        if (view t).full then
          match d with
          | .admitted =>
            st = sched (.enqueue n k p) (((view t).counted p s).arrived p k (toDisposition d)) ∧
              view out = (((view t).counted p s).arrived p k (toDisposition d)).schedule st (.enqueue n k p)
          | _ => st = .Ok () ∧ view out = ((view t).counted p s).arrived p k (toDisposition d)
        else st = .Ok () ∧ view out = (view t).counted p s := by
  obtain ⟨t1, obs, bare, v1⟩ := retain_step lib t p valid
  obtain ⟨back, tot, wb⟩ := lib.totals t1
  have same : (view t1).totals = (view t).totals := by rw [v1]; split <;> rfl
  have hc := count_spec (sel (view t).totals d).1 (sel (view t).totals d).2 p.size_bytes n
  rw [arrival_eq t n p k d _ t1 (lib.full t) obs bare]
  rcases hcount : QueueSpec.count ((sel (view t).totals d).1.val,
    (sel (view t).totals d).2.val) p.size_bytes.val with _ | c
  · rw [hcount] at hc
    obtain ⟨a, b, call⟩ := hc
    rw [receive_none _ _ _ hcount]
    exact ⟨back (upd (view t1).totals a b d), by
      simp [tot, same, call,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · rw [hcount] at hc
    obtain ⟨a, b, rfl, call⟩ := hc
    rw [receive_some _ _ _ _ _ hcount]
    have vs : view (back (upd (view t1).totals a b d)) =
        (view t).counted p (upd (view t).totals a b d) := by
      rw [wb, same, v1]
      rfl
    cases hf : (view t).full
    · refine ⟨upd (view t).totals a b d, back (upd (view t1).totals a b d), .Ok (), rfl, ?_, ?_⟩
      · simp [tot, same, call]
        simp [core.result.Result.Insts.CoreOpsTry.branch]
      · simp only [Bool.false_eq_true, ite_false, true_and]
        exact vs
    · obtain ⟨w, row, vw⟩ := arrived_spec lib (back (upd (view t1).totals a b d)) n p k (toDisposition d)
      rw [vs] at row vw
      rw [same] at row
      have run : ∀ st : Status, scalar.record.arrived ops (back (upd (view t).totals a b d)) n p k (toDisposition d) =
          ok (st, w) → (do
            let (totals, back) ← ops.totals t1
            let (r, i, i1) ← scalar.record.count (sel totals d).1 (sel totals d).2 p.size_bytes n
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              if (view t).full then
                let (r1, sink3) ← scalar.record.arrived ops (back (upd totals i i1 d)) n p k (toDisposition d)
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (), sink3)
                | core.ops.control_flow.ControlFlow.Break residual => do
                  let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame ExecutionError) residual
                  ok (r2, sink3)
              else ok (core.result.Result.Ok (), back (upd totals i i1 d))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame ExecutionError) residual
              ok (r1, back (upd totals i i1 d))) = ok (st, w) := by
        intro st h
        simp [tot, same, call]
        simp only [hf, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, h]
        cases st <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      rw [hf] at run
      cases d <;> exact ⟨_, w, _, rfl, run _ row, by simp only [ite_true]; exact ⟨rfl, vw⟩⟩

/-! ## A switch arrival after its decision -/

def dispOfKept (kept : Bool) : ArrivalDisposition := if kept then .Admitted else .Dropped

/-- The CE write: the resident packet's descriptor carries the mark. -/
def marked (x : ResidentPacket) : ResidentPacket :=
  { x with descriptor := { x.descriptor with ecn_marked := true } }

def Records.mark {B : Type} (r : Records B) (id : PayloadId) (x : ResidentPacket) : Records B :=
  { r with residents := put r.residents id (marked x) }

theorem decided_unmarked (t : T) (n : NodeId) (e : Event) (p : PacketDescriptor) (kept : Bool) :
    scalar.record.decided ops t n e p kept false =
      scalar.record.arrival ops t n p e.key (dispOfKept kept) := by
  cases kept <;> simp [scalar.record.decided, dispOfKept]

/-- A mark of a packet that is not resident is the unknown-packet error,
and nothing is recorded. It needs the resident lookup at `t` only. -/
theorem decided_missing_at (t : T) (e : Event) (res : ResidentAt ops view t e.payload)
    (n : NodeId)
    (p : PacketDescriptor) (kept : Bool) (h : (view t).residents e.payload = none) :
    ∃ out, scalar.record.decided ops t n e p kept true =
      ok (.Err (.UnknownPacket e.payload), out) ∧ view out = view t := by
  obtain ⟨back, call, _, absent⟩ := res
  refine ⟨back none, ?_, absent h⟩
  simp [scalar.record.decided, scalar.record.marked, call, h,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem decided_missing (lib : SinkOps ops view sched) (t : T) (n : NodeId) (e : Event)
    (p : PacketDescriptor) (kept : Bool) (h : (view t).residents e.payload = none) :
    ∃ out, scalar.record.decided ops t n e p kept true =
      ok (.Err (.UnknownPacket e.payload), out) ∧ view out = view t :=
  decided_missing_at t e (lib.resident t e.payload) n p kept h

/-- A mark first sets the CE bit of the resident packet, which carries its
payload; the arrival is then recorded with the marked descriptor. It needs the
resident lookup at `t` only. -/
theorem decided_marked_at (t : T) (e : Event) (res : ResidentAt ops view t e.payload)
    (n : NodeId)
    (p : PacketDescriptor) (kept : Bool) (x : ResidentPacket)
    (h : (view t).residents e.payload = some x) (hx : x.descriptor.id = e.payload) :
    ∃ t', view t' = (view t).mark e.payload x ∧
      scalar.record.decided ops t n e p kept true =
        scalar.record.arrival ops t' n { p with ecn_marked := true } e.key (dispOfKept kept) := by
  obtain ⟨back, call, written, _⟩ := res
  refine ⟨back (some { x with descriptor := { x.descriptor with ecn_marked := true } }),
    by rw [written { x with descriptor := { x.descriptor with ecn_marked := true } } hx (by simp [h])]; rfl, ?_⟩
  cases kept <;>
    simp [scalar.record.decided, scalar.record.marked, call, h, dispOfKept,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem decided_marked (lib : SinkOps ops view sched) (t : T) (n : NodeId) (e : Event)
    (p : PacketDescriptor) (kept : Bool) (x : ResidentPacket)
    (h : (view t).residents e.payload = some x) (hx : x.descriptor.id = e.payload) :
    ∃ t', view t' = (view t).mark e.payload x ∧
      scalar.record.decided ops t n e p kept true =
        scalar.record.arrival ops t' n { p with ecn_marked := true } e.key (dispOfKept kept) :=
  decided_marked_at t e (lib.resident t e.payload) n p kept x h hx

/-- With the specification's decision `a` (the egress step's `kept` and
`mark`, `QueueRole.arrived_agrees`): the recorded descriptor is
`Packet.after`, the disposition is the specification's, and the arrival
counts as `Totals.arrive`. A CE write leaves the totals alone. -/
theorem decided_spec (a : QueueSpec.Action) (p : PacketDescriptor) (s : RunSummary) :
    let p' := if decide (a = .mark) then { p with ecn_marked := true } else p
    QueueRole.packetOf p' = QueueSpec.recorded (QueueRole.packetOf p) a ∧
      dispOfKept (QueueSpec.kept a) = toDisposition (QueueSpec.Disposition.ofAction a) ∧
      (totalsOf s).receive (QueueSpec.Disposition.ofAction a) p'.size_bytes.val =
        (totalsOf s).arrive (QueueRole.packetOf p) a := by
  cases a <;>
    simp [QueueRole.packetOf, QueueSpec.recorded, QueueSpec.Packet.after, toDisposition, dispOfKept,
      QueueSpec.kept, QueueSpec.Disposition.ofAction, QueueSpec.Totals.arrive]

/-- The scheduler row `arrived_spec` writes is the specification's
`Disposition.fifo`: an admitted packet enqueues, the others write none. -/
theorem fifo_moment (d : QueueSpec.Disposition) :
    d.fifo = some .enqueue ↔ toDisposition d = .Admitted := by
  cases d <;> simp [toDisposition, QueueSpec.Disposition.fifo]

theorem mark_totals {B : Type} (r : Records B) (id : PayloadId) (x : ResidentPacket) :
    (r.mark id x).totals = r.totals ∧ (r.mark id x).full = r.full := ⟨rfl, rfl⟩

/-! ## FIFO rows -/

def kindOf : mechanism_trace.FifoTransitionKind → QueueSpec.FifoKind
  | .Enqueue | .EnqueueHigh _ => .enqueue
  | .Schedule d => .schedule d.val
  | .Depart => .depart

def rowOf (r : mechanism_trace.FifoTransitionRecord) : QueueSpec.FifoRow :=
  ⟨kindOf r.kind, r.queue_id.val, r.packet.payload.val, r.packet.flow.val,
    r.packet.size_bytes.val, r.pfc_priority.val, r.paused_priorities.val.map UScalar.val⟩

/-- The monitor's view the caller passes: the priority and the pause mask
(M10's `mask`: a class is paused when its controller set is nonempty). -/
def monitorOf : Option (U8 × Aeneas.Std.Array Bool 8#usize) → Option QueueSpec.Monitor
  | none => none
  | some (priority, bits) => some ⟨priority.val, fun i => bits.val.getD i false⟩

private theorem paused_loop (bits : Aeneas.Std.Array Bool 8#usize) (listed : alloc.vec.Vec U8)
    (i : Usize) (hi : i.val ≤ 8) (room : listed.val.length ≤ i.val) :
    ∃ out, scalar.record.fifo_loop bits listed i = ok out ∧
      out.val.map UScalar.val = listed.val.map UScalar.val ++
        (List.range' i.val (8 - i.val)).filter fun j => bits.val.getD j false := by
  rw [scalar.record.fifo_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse h =>
    exact ⟨listed, rfl, by simp [show 8 - i.val = 0 by omega]⟩
  case isTrue h =>
    have len : bits.val.length = 8 := bits.property
    have slot : bits.val[i.val]? = some (bits.val.getD i.val false) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    obtain ⟨next, add, eq⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at eq
    have range : List.range' i.val (8 - i.val) = i.val :: List.range' (i.val + 1) (8 - (i.val + 1)) := by
      rw [show 8 - i.val = (8 - (i.val + 1)) + 1 by omega, List.range'_succ]
    cases b : bits.val.getD i.val false
    · obtain ⟨out, run, val⟩ := paused_loop bits listed next (by omega) (by omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [Array.index_usize, Array.getElem?_Usize_eq, slot, b, bind_ok, add]
        simpa using run
      · rw [val, eq, range, List.filter_cons, b]
        simp
    · have cast : (UScalar.cast .U8 i).val = i.val := by
        rw [UScalar.cast_val_eq]; simp; omega
      obtain ⟨pushed, push, vp⟩ := Protocols.success (alloc.vec.Vec.push_spec listed
        (UScalar.cast .U8 i) (by scalar_tac))
      obtain ⟨out, run, val⟩ := paused_loop bits pushed next (by omega) (by
        rw [vp, List.length_append]; simp; omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [Array.index_usize, Array.getElem?_Usize_eq, slot, b, bind_ok, add, lift,
          ite_true, push]
        simpa using run
      · rw [val, vp, eq, range, List.filter_cons, b]
        simp [cast]
termination_by 8 - i.val
decreasing_by all_goals omega

/-- A queue slot always fits the row's 64-bit queue identifier. -/
theorem usize_fits (x : Usize) : x.val ≤ U64.max := by
  have h := x.hmax
  have := System.Platform.numBits_eq
  simp only [U64.max, U64.numBits, UScalarTy.numBits] at *
  rcases this with h1 | h1 <;> simp_all <;> omega

/-- The shipped FIFO row is the specification's: the queue slot, the
packet's payload, flow and size, and under a monitor the packet's
priority and the paused priorities in ascending order; without one,
priority zero and none paused. -/
theorem fifo_spec (kind : mechanism_trace.FifoTransitionKind) (key : EventKey) (node : NodeId)
    (slot : Usize) (monitor : Option (U8 × Aeneas.Std.Array Bool 8#usize)) (p : PacketDescriptor) :
    ∃ r : mechanism_trace.FifoTransitionRecord,
      scalar.record.fifo kind key node slot monitor p = ok (.Fifo r) ∧
      r.key = key ∧ r.node = node ∧ r.kind = kind ∧
      rowOf r = QueueSpec.fifoRow (kindOf kind) slot.val p.flow.val (QueueRole.packetOf p)
        (monitorOf monitor) := by
  have fits := usize_fits slot
  have cast : (UScalar.cast .U64 slot).val = slot.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    simp only [U64.max, U64.numBits, UScalarTy.numBits] at fits ⊢
    omega
  cases monitor with
  | none =>
    refine ⟨_, by simp [scalar.record.fifo, lift, scalar.scheduler_packet]; rfl, rfl, rfl, rfl, ?_⟩
    simp [rowOf, QueueSpec.fifoRow, monitorOf, QueueRole.packetOf, cast]
  | some m =>
    obtain ⟨priority, bits⟩ := m
    obtain ⟨out, run, val⟩ := paused_loop bits (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp)
    refine ⟨_, by simp [scalar.record.fifo, lift, scalar.scheduler_packet, run]; rfl,
      rfl, rfl, rfl, ?_⟩
    simp [rowOf, QueueSpec.fifoRow, monitorOf, QueueRole.packetOf, cast, val, List.range_eq_range']

end QueueRecord
