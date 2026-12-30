import Proof.Dispatch.Spec
import Proof.Queue.TrimRecord
import DaysExecutor.ReplayAlgebra
import Proof.Time.Key

/-! # Full Scalar recording and normalized observations

Relate the sink's payload table and append-only keyed logs to the
executor's sorted outputs. A packet-kind projection is an explicit
parameter. It distinguishes a cut header from its intact data and classifies both stamps of an NSCC ACK as feedback.
Successful recording checks every repeated observation before combining
the CE bits. No lane for credit returns is specified here.
-/

namespace DispatchProof.Trace

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec QueueRecord

abbrev Classify := image.PacketKind → PacketKind

def descriptor (classify : Classify) (p : image.PacketDescriptor) : PacketDescriptor :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val, p.ecn_marked, classify p.kind⟩

def lookup (k : Nat) : List PacketDescriptor → Option PacketDescriptor
  | [] => none
  | x :: xs => if k = x.id then some x else lookup k xs

private theorem missing {k : Nat} {xs : List PacketDescriptor} (all : ∀ x ∈ xs, k < x.id) :
    lookup k xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, ite_eq_right (Nat.ne_of_lt (all x (by simp)))]
    exact ih fun y mem => all y (List.mem_cons_of_mem x mem)

def retain (p : PacketDescriptor) : Option PacketDescriptor → PacketDescriptor
  | none => p
  | some q => joinedObservation q p

theorem install {xs : List PacketDescriptor}
    (sorted : xs.Pairwise fun x y => x.id < y.id) (p : PacketDescriptor) (k : Nat) :
    lookup k (installDescriptor p xs) =
      if k = p.id then some (retain p (lookup k xs)) else lookup k xs := by
  induction xs with
  | nil => simp [installDescriptor, lookup, retain]
  | cons x xs ih =>
    obtain ⟨bound, order⟩ := List.pairwise_cons.mp sorted
    rw [installDescriptor]
    by_cases same : p.id = x.id
    · by_cases hit : k = x.id <;> simp [lookup, same, hit, retain, joinedObservation_id x p same]
    rw [ite_eq_right same]
    by_cases first : descriptorLE p x
    · have none : lookup p.id (x :: xs) = Option.none := by
        have strict : p.id < x.id := Nat.lt_of_le_of_ne first same
        apply missing
        intro y mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact strict
        · exact Nat.lt_trans strict (bound _ mem)
      rw [ite_eq_left first, lookup]
      by_cases hit : k = p.id
      · subst k; rw [none]; simp [retain]
      · simp [hit]
    · rw [ite_eq_right first, lookup, ih order, lookup]
      by_cases hit : k = p.id
      · subst k; simp [same]
      · simp [hit]

/-- This is a property of the projection alone. No condition on a run. -/
def Distinguishes (classify : Classify) : Prop :=
  (∀ h, classify (.RoceTrimmed h) = .roceTrimmed) ∧
  (∀ d, classify (.RoceData d) ≠ .roceTrimmed) ∧
    ∀ h, classify (.RoceNsccAck h) = .feedback

theorem descriptor_join {classify : Classify} (forms : Distinguishes classify)
    {q p : image.PacketDescriptor} (copies : QueueRecord.Copies q p) :
    joinedObservation (descriptor classify q) (descriptor classify p) =
      descriptor classify (QueueRecord.join q p) := by
  cases copies with
  | same q ce =>
    have eq : original q {q with ecn_marked := ce} = q := by
      unfold original
      cases q.kind <;> simp
    simp [QueueRecord.join, eq, joinedObservation, descriptor]
  | later | earlier =>
    simp [QueueRecord.join, original, joinedObservation, descriptor, forms.1, forms.2.1]
  | departs _ _ _ _ _ _ _ d | waits _ _ _ _ _ _ _ d =>
    simp [QueueRecord.join, original, d.before, d.after, joinedObservation, descriptor, forms.2.2]

/-- The recorder checks compatibility on every repeated ID. The intact
copy wins in either order, and CE is joined in both orders. -/
theorem retention {classify : Classify} {xs : List PacketDescriptor}
    {m : event.PayloadId → Option image.PacketDescriptor}
    (sorted : xs.Pairwise fun x y => x.id < y.id)
    (old : ∀ i : event.PayloadId, lookup i.val xs = (m i).map (descriptor classify))
    (p : image.PacketDescriptor) (forms : Distinguishes classify)
    (valid : ∀ q, m p.id = some q → QueueRecord.Copies q p) (i : event.PayloadId) :
    lookup i.val (installDescriptor (descriptor classify p) xs) =
      (merge m p i).map (descriptor classify) := by
  rw [install sorted, old i]
  by_cases eq : i.val = p.id.val
  · have same : i = p.id := UScalar.eq_of_val_eq eq
    subst i
    cases h : m p.id with
    | none => simp [merge, put, descriptor, h, retain]
    | some q =>
      simp only [merge, put, show (descriptor classify p).id = p.id.val from rfl,
        h, Option.map_some, ↓reduceIte, retain, descriptor_join forms (valid q h)]
  · simp [merge, put, descriptor, eq]

def summary (s : QueueSpec.Totals) : RunSummary :=
  ⟨s.sourced.1, s.sourced.2, s.departed.1, s.departed.2, s.admitted.1, s.admitted.2,
    s.delivered.1, s.delivered.2, s.dropped.1, s.dropped.2, s.feedback.1, s.feedback.2⟩

def departRow (r : event.EventKey × scalar.PacketDeparture) : RecordedDeparture :=
  ⟨EventProof.key r.1, r.2.payload.val, r.2.time_ns.val⟩

def disposition : scalar.ArrivalDisposition → ArrivalDisposition
  | .Admitted => .admitted
  | .Dropped => .dropped
  | .Delivered => .delivered
  | .Feedback => .feedback
  | .Trimmed => .trimmed

def arrivalRow (r : event.EventKey × scalar.PacketArrivalObservation) : RecordedArrival :=
  ⟨EventProof.key r.1, r.2.payload.val, r.2.time_ns.val, disposition r.2.disposition⟩

variable {B T : Type} {classify : Classify} {o : Observations}

structure Mirrors (classify : Classify) (s : Records B) (o : Observations) : Prop where
  full : s.full = true
  counts : summary (totalsOf s.totals) = o.summary
  packets : ∀ i : event.PayloadId, lookup i.val o.packets = (s.retained i).map (descriptor classify)
  departures : s.departures.foldl (fun xs r => insertDeparture (departRow r) xs) [] = o.departures
  arrivals : s.arrivals.foldl (fun xs r => insertArrival (arrivalRow r) xs) [] = o.arrivals
  forms : Distinguishes classify

def counted (classify : Classify) (o : Observations) (p : image.PacketDescriptor)
    (delta : RunSummary) : Observations :=
  { o with
    summary := o.summary.add delta
    packets := installDescriptor (descriptor classify p) o.packets }

theorem Mirrors.count {s : Records B} (mirror : Mirrors classify s o)
    (sorted : o.packets.Pairwise fun x y => x.id < y.id)
    (p : image.PacketDescriptor) (new : scalar.RunSummary) (delta : RunSummary)
    (step : summary (totalsOf new) = o.summary.add delta) (valid : Compatible s p) :
    Mirrors classify (s.counted p new) (counted classify o p delta) := by
  simp only [Records.counted, mirror.full, ite_true]
  exact ⟨mirror.full, step, retention sorted mirror.packets p mirror.forms valid,
    mirror.departures, mirror.arrivals, mirror.forms⟩

def sourced (n : Nat) : RunSummary :=
  { RunSummary.zero with sourcedPackets := 1, sourcedBytes := n }

def departed (n : Nat) : RunSummary :=
  { RunSummary.zero with departedPackets := 1, departedBytes := n }

def received (d : scalar.ArrivalDisposition) (n : Nat) : RunSummary :=
  match d with
  | .Admitted => { RunSummary.zero with admittedPackets := 1, admittedBytes := n }
  | .Delivered => { RunSummary.zero with receivedPackets := 1, receivedBytes := n }
  | .Dropped => { RunSummary.zero with droppedPackets := 1, droppedBytes := n }
  | .Feedback => { RunSummary.zero with feedbackPackets := 1, feedbackBytes := n }
  | .Trimmed => RunSummary.zero

/-- The host observes a header without charging it. A cutting switch
charges a separate admission of the shortened size. -/
def receive (x : QueueSpec.Totals) (d : scalar.ArrivalDisposition) (size : Nat) : Option QueueSpec.Totals :=
  match d with
  | .Admitted => x.receive .admitted size
  | .Dropped => x.receive .dropped size
  | .Delivered => x.receive .delivered size
  | .Feedback => x.receive .feedback size
  | .Trimmed => some x

def depart (classify : Classify) (o : Observations) (p : image.PacketDescriptor)
    (k : event.EventKey) : Observations :=
  { counted classify o p (departed p.size_bytes.val) with
    departures := insertDeparture ⟨EventProof.key k, p.id.val, k.time_ns.val⟩ o.departures }

def arrive (classify : Classify) (o : Observations) (p : image.PacketDescriptor)
    (k : event.EventKey) (d : scalar.ArrivalDisposition) : Observations :=
  { counted classify o p (received d p.size_bytes.val) with
    arrivals := insertArrival ⟨EventProof.key k, p.id.val, k.time_ns.val, disposition d⟩ o.arrivals }

theorem receive_summary (d : scalar.ArrivalDisposition) {x y : QueueSpec.Totals}
    {size : Nat} (step : receive x d size = some y) :
    summary y = (summary x).add (received d size) := by
  cases d <;> simp only [receive, QueueSpec.Totals.receive, QueueSpec.count] at step
  case Trimmed => cases step; rfl
  all_goals
    split at step
    · contradiction
    · cases step; rfl

variable {ops : scalar.record.Sink T} {view : T → Records B} {sched : Moment → Records B → Status}
         (lib : SinkOps ops view sched) {t u : T} (mirror : Mirrors classify (view t) o)
         (sorted : o.packets.Pairwise fun x y => x.id < y.id)
         {n : event.NodeId} {p : image.PacketDescriptor} {k : event.EventKey}

include lib in
private theorem compatible_of_success
    (succeeds : ∀ v, scalar.record.observe ops t p = ok (.Err (.DuplicatePayload p.id), v) → False) :
    Compatible (view t) p := by
  by_cases h : Compatible (view t) p
  · exact h
  obtain ⟨v, bad, _⟩ := observe_conflict lib t p h
  exact (succeeds v bad).elim

include lib mirror sorted

/-- Successful source recording leaves both keyed traces unchanged. -/
theorem source (call : scalar.record.sourced ops t n p = ok (.Ok (), u)) :
    Mirrors classify (view u) (counted classify o p (sourced p.size_bytes.val)) := by
  have valid : Compatible (view t) p := by
    apply compatible_of_success lib
    intro v bad
    simp [scalar.record.sourced, lib.full, mirror.full, bad,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
  have spec := sourced_refines lib t n p (fun _ => valid)
  unfold QueueSpec.Totals.source QueueSpec.count at spec
  split at spec
  · obtain ⟨_, bad⟩ := spec
    cases ok_injective (call.symm.trans bad)
  rename_i c h
  obtain ⟨s, v, totals, run, same⟩ := spec
  cases ok_injective (call.symm.trans run)
  rw [same]
  refine Mirrors.count mirror sorted _ _ _ ?_ valid
  rw [totals, ← mirror.counts]
  split at h
  · contradiction
  · cases h; rfl

/-- Successful departure includes exactly the completion row and its
    queue scheduler update. The model retains the dispatch key. -/
theorem departure (call : scalar.record.departure ops t n p k = ok (.Ok (), u)) :
    Mirrors classify (view u) (depart classify o p k) ∧
    (view u).scheduled = (view t).scheduled ++ [.complete n k p] := by
  have valid : Compatible (view t) p := by
    apply compatible_of_success lib
    intro v bad
    simp [scalar.record.departure, lib.full, mirror.full, bad,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
  have spec := departure_refines lib t n p k (fun _ => valid)
  unfold QueueSpec.Totals.depart QueueSpec.count at spec
  split at spec
  · obtain ⟨_, bad⟩ := spec
    cases ok_injective (call.symm.trans bad)
  rename_i c h
  obtain ⟨s, v, status, totals, run, shape⟩ := spec
  cases ok_injective (call.symm.trans run)
  rw [ite_eq_left mirror.full] at shape
  have mid := Mirrors.count mirror sorted p s (departed p.size_bytes.val)
    (by
      rw [totals, ← mirror.counts]
      split at h
      · contradiction
      · cases h; rfl) valid
  rw [shape.2]
  refine ⟨⟨mid.full, mid.counts, mid.packets, ?_, mid.arrivals, mid.forms⟩, ?_⟩
  · simp only [Records.schedule, Records.departed, List.foldl_append, mid.departures]
    rfl
  · simp [Records.schedule, Records.departed, Records.counted, Records.observe, mirror.full]

/-- Arrival uses the supplied disposition, including the raw scheduler
    enqueue for admitted packets only. -/
theorem arrival {d : scalar.ArrivalDisposition}
    (call : scalar.record.arrival ops t n p k d = ok (.Ok (), u)) :
    Mirrors classify (view u) (arrive classify o p k d) ∧
    (view u).scheduled = (view t).scheduled ++
      (match d with | .Admitted => [.enqueue n k p] | _ => []) := by
  have valid : Compatible (view t) p := by
    apply compatible_of_success lib
    intro v bad
    simp [scalar.record.arrival, lib.full, mirror.full, bad,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
  have cases' : d = .Trimmed ∨ ∃ a, d = toDisposition a := by
    cases d
    all_goals first | exact .inl rfl | exact .inr ⟨.admitted, rfl⟩ |
      exact .inr ⟨.dropped, rfl⟩ | exact .inr ⟨.feedback, rfl⟩ | exact .inr ⟨.delivered, rfl⟩
  rcases cases' with rfl | ⟨a, rfl⟩
  · obtain ⟨_, run, same, totals⟩ := header_refines lib t n p k (fun _ => valid)
    cases ok_injective (call.symm.trans run)
    rw [same, Records.header, ite_eq_left mirror.full]
    refine ⟨⟨mirror.full, mirror.counts, retention sorted mirror.packets p mirror.forms valid,
      mirror.departures, ?_, mirror.forms⟩, ?_⟩
    · simp only [Records.arrived, Records.observe, List.foldl_append, mirror.arrivals]
      rfl
    · simp [Records.arrived, Records.observe]
  have spec := arrival_refines lib t n p k a (fun _ => valid)
  cases step : (totalsOf (view t).totals).receive a p.size_bytes.val with
  | none =>
    rw [step] at spec
    obtain ⟨_, bad⟩ := spec
    cases ok_injective (call.symm.trans bad)
  | some y =>
    rw [step] at spec
    obtain ⟨s, v, status, totals, run, shape⟩ := spec
    cases ok_injective (call.symm.trans run)
    rw [ite_eq_left mirror.full] at shape
    have mid := Mirrors.count mirror sorted p s (received (toDisposition a) p.size_bytes.val)
      (by
        rw [totals, ← mirror.counts]
        apply receive_summary
        cases a <;> exact step) valid
    cases a
    all_goals
      rw [shape.2]
      refine ⟨⟨mid.full, mid.counts, mid.packets, mid.departures, ?_, mid.forms⟩, ?_⟩
      · simp only [Records.schedule, Records.arrived, List.foldl_append, mid.arrivals]
        rfl
      · simp [Records.schedule, Records.arrived, Records.counted, Records.observe, mirror.full, toDisposition]

/-- A cutting switch records the whole packet under the same key as
the header, charges the short length, and enqueues once. -/
theorem trimmed {size : U64} (call : scalar.record.trimmed ops t n p k size = ok (.Ok (), u)) :
    Mirrors classify (view u)
      { counted classify o p (received .Admitted size.val) with
        arrivals := insertArrival ⟨EventProof.key k, p.id.val, k.time_ns.val, .trimmed⟩ o.arrivals } ∧
    (view u).scheduled = (view t).scheduled ++ [.enqueue n k p] := by
  have valid : Compatible (view t) p := by
    obtain ⟨back, tot, written⟩ := lib.totals t
    have hc := count_spec (view t).totals.admitted_packets (view t).totals.admitted_bytes size n
    split at hc
    · obtain ⟨a, b, _, counted⟩ := hc
      let next := back { (view t).totals with admitted_packets := a, admitted_bytes := b }
      have kept : Compatible (view next) p := by
        apply compatible_of_success lib
        intro v bad
        unfold next at bad
        simp [scalar.record.trimmed, tot, counted, scalar.record.arrival, lib.full, written,
          mirror.full, bad, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
      unfold next at kept
      rw [written] at kept
      exact kept
    · obtain ⟨a, b, counted⟩ := hc
      simp [scalar.record.trimmed, tot, counted, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
  have spec := trimmed_refines lib t n p k size (fun _ => valid)
  cases step : (totalsOf (view t).totals).receive .admitted size.val with
  | none =>
    rw [step] at spec
    obtain ⟨_, bad⟩ := spec
    cases ok_injective (call.symm.trans bad)
  | some y =>
    rw [step] at spec
    obtain ⟨s, v, status, totals, run, shape⟩ := spec
    cases ok_injective (call.symm.trans run)
    have mid := Mirrors.count mirror sorted p s (received .Admitted size.val)
      (by rw [totals, ← mirror.counts]; exact receive_summary .Admitted step) valid
    simp only [mirror.full, ite_true, Records.header] at shape
    rw [shape.2]
    refine ⟨⟨mirror.full, mid.counts, retention sorted mirror.packets p mirror.forms valid,
      mirror.departures, ?_, mirror.forms⟩, rfl⟩
    simp only [Records.schedule, Records.arrived, Records.observe, List.foldl_append, mirror.arrivals]
    rfl

end DispatchProof.Trace
