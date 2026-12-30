import Proof.Dispatch.RecordedMark

/-! # What one event records, in the engine and in the model

`Records` ([Record.lean](../Queue/Record.lean)) is what the engine has recorded: the summary
counters and, in Full observation, the retained descriptors, the arrivals and the departures.
Each recording function of `executor/src/scalar/record.rs` writes one `Entry`
([Recording.lean](Recording.lean)).

`Booked` says that the entries of a call are those that its event records in the model, and
`Booked.sees` carries this through one event of the run. The rows of the schedulers, of the ECN
queues and of the transports (`mechanism_transitions`, `aqm_transitions`, `tcp_transitions`) are
left out: the model has no such rows. -/

namespace DispatchProof.Ledger

open Aeneas Aeneas.Std Result RustTime DaysExecutor QueueRecord

/-- One record: a host injects a packet, a transmission ends, an arrival is processed, or a port that
marks at departure looks at the packet that it starts. The last one counts nothing. -/
inductive Entry
  | sourced (packet : image.PacketDescriptor)
  | departed (packet : image.PacketDescriptor) (key : event.EventKey)
  | arrived (packet : image.PacketDescriptor) (key : event.EventKey) (disposition : scalar.ArrivalDisposition)
  | cut (packet : image.PacketDescriptor) (key : event.EventKey) (bytes : U64)
  | noted (packet : image.PacketDescriptor)

/-- What one record changes. The packet counts in every mode; the rest is for Full observation. -/
inductive Entry.Writes : Entry → Records Unit → Records Unit → Prop
  | sourced {r : Records Unit} {p s}
      (count : (totalsOf r.totals).source (QueueRole.packetOf p) = some (totalsOf s))
      (valid : r.full → Compatible r p) :
      Entry.Writes (.sourced p) r (r.counted p s)
  | departed {r : Records Unit} {p k s}
      (count : (totalsOf r.totals).depart (QueueRole.packetOf p) = some (totalsOf s))
      (valid : r.full → Compatible r p) :
      Entry.Writes (.departed p k) r (if r.full then (r.counted p s).departed p k else r.counted p s)
  | arrived {r : Records Unit} {p k d s}
      (count : Trace.receive (totalsOf r.totals) d p.size_bytes.val = some (totalsOf s))
      (valid : r.full → Compatible r p) :
      Entry.Writes (.arrived p k d) r (if r.full then (r.counted p s).arrived p k d else r.counted p s)
  | cut {r : Records Unit} {p k size s}
      (count : (totalsOf r.totals).receive .admitted (size : U64).val = some (totalsOf s))
      (valid : r.full → Compatible r p) :
      Entry.Writes (.cut p k size) r
        (if r.full then (r.counted p s).arrived p k .Trimmed else r.counted p s)
  | noted {r : Records Unit} {p} (valid : r.full → Compatible r p) :
      Entry.Writes (.noted p) r (r.counted p r.totals)

/-- `s` is `r` after the records `es`. -/
inductive Entries : List Entry → Records Unit → Records Unit → Prop
  | nil (r) : Entries [] r r
  | cons {e es r s t} (one : e.Writes r s) (more : Entries es s t) : Entries (e :: es) r t

theorem Entries.one {e r s} (h : e.Writes r s) : Entries [e] r s := .cons h (.nil s)

theorem Entries.trans {es fs r s t} (a : Entries es r s) (b : Entries fs s t) : Entries (es ++ fs) r t := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

/-! ## The same records in the model -/

/-- What one event records in the model: the four fields of `TransitionResult`. -/
structure Notes where
  summary : RunSummary := .zero
  packets : List PacketDescriptor := []
  departures : List RecordedDeparture := []
  arrivals : List RecordedArrival := []

/-- One more record. -/
def Entry.note (classify : Trace.Classify) : Entry → Notes → Notes
  | .sourced p, n => { n with
      summary := (Trace.sourced p.size_bytes.val).add n.summary
      packets := Trace.descriptor classify p :: n.packets }
  | .departed p k, n => { n with
      summary := (Trace.departed p.size_bytes.val).add n.summary
      packets := Trace.descriptor classify p :: n.packets
      departures := ⟨EventProof.key k, p.id.val, k.time_ns.val⟩ :: n.departures }
  | .arrived p k d, n => { n with
      summary := (Trace.received d p.size_bytes.val).add n.summary
      packets := Trace.descriptor classify p :: n.packets
      arrivals := ⟨EventProof.key k, p.id.val, k.time_ns.val, Trace.disposition d⟩ :: n.arrivals }
  | .cut p k size, n => { n with
      summary := (Trace.received .Admitted size.val).add n.summary
      packets := Trace.descriptor classify p :: n.packets
      arrivals := ⟨EventProof.key k, p.id.val, k.time_ns.val, .trimmed⟩ :: n.arrivals }
  | .noted p, n => { n with packets := Trace.descriptor classify p :: n.packets }

/-- What the records `es` are in the model. -/
def notes (classify : Trace.Classify) (es : List Entry) : Notes := es.foldr (Entry.note classify) {}

/-- The run's records after an event that records `n`. -/
def Notes.add (n : Notes) (o : DispatchSpec.Observations) : DispatchSpec.Observations where
  summary := o.summary.add n.summary
  packets := n.packets.foldl (fun xs p => installDescriptor p xs) o.packets
  departures := n.departures.foldl (fun xs d => insertDeparture d xs) o.departures
  arrivals := n.arrivals.foldl (fun xs a => insertArrival a xs) o.arrivals

/-- **The state `x` has recorded what the model has.** The counters in every mode; the packets,
the departures and the arrivals in Full observation. -/
structure Sees (classify : Trace.Classify) (r : Records Unit) (o : DispatchSpec.Observations) : Prop where
  counts : Trace.summary (totalsOf r.totals) = o.summary
  rows : r.full = true → Trace.Mirrors classify r o

private theorem Entry.Writes.full {e : Entry} {r s : Records Unit} (one : e.Writes r s) : s.full = r.full := by
  cases one with
  | sourced | noted => simp only [Records.counted]; split <;> rfl
  | departed => split <;> simp only [Records.departed, Records.counted] <;> split <;> rfl
  | arrived | cut => split <;> simp only [Records.arrived, Records.counted] <;> split <;> rfl

private theorem plain (a b : RunSummary) : a.add (b.add .zero) = a.add b := by
  simp [RunSummary.add, RunSummary.zero]

/-- One record in both. -/
private theorem Entry.Writes.sees {classify : Trace.Classify} {e : Entry} {r s : Records Unit}
    {o : DispatchSpec.Observations} (one : e.Writes r s) (sees : Sees classify r o) (sorted : Trace.Sorted o.packets) :
    Sees classify s ((e.note classify {}).add o) := by
  cases one with
  | @sourced _ p s count valid =>
    have sum : Trace.summary (totalsOf s) = o.summary.add (Trace.sourced p.size_bytes.val) := by
      rw [← sees.counts]
      simp only [QueueSpec.Totals.source, QueueSpec.count] at count
      split at count
      · cases count
      · rw [← Option.some.inj count]; rfl
    refine ⟨?_, fun full => ?_⟩
    · simp only [Entry.note, Notes.add, plain]
      rw [← sum]; simp only [Records.counted]
    · have full : r.full = true := by simp only [Records.counted] at full; split at full <;> assumption
      have := (sees.rows full).count sorted p s _ sum (valid full)
      simpa only [Trace.counted, Entry.note, Notes.add, plain, List.foldl_cons, List.foldl_nil] using this
  | @departed _ p k s count valid =>
    have sum : Trace.summary (totalsOf s) = o.summary.add (Trace.departed p.size_bytes.val) := by
      rw [← sees.counts]
      simp only [QueueSpec.Totals.depart, QueueSpec.count] at count
      split at count
      · cases count
      · rw [← Option.some.inj count]; rfl
    refine ⟨?_, fun full => ?_⟩
    · simp only [Entry.note, Notes.add, plain]
      rw [← sum]; split <;> rfl
    · have full : r.full = true := (Entry.Writes.departed (k := k) count valid).full ▸ full
      have mid := (sees.rows full).count sorted p s _ sum (valid full)
      rw [if_pos full]
      refine ⟨mid.full, by simp only [Entry.note, Notes.add, plain]; exact mid.counts, mid.packets, ?_, mid.arrivals, mid.forms⟩
      simp only [Records.departed, List.foldl_append, mid.departures]
      rfl
  | @arrived _ p k d s count valid =>
    have sum : Trace.summary (totalsOf s) = o.summary.add (Trace.received d p.size_bytes.val) := by
      rw [← sees.counts]; exact Trace.receive_summary d count
    refine ⟨?_, fun full => ?_⟩
    · simp only [Entry.note, Notes.add, plain]
      rw [← sum]; split <;> rfl
    · have full : r.full = true := (Entry.Writes.arrived (k := k) count valid).full ▸ full
      have mid := (sees.rows full).count sorted p s _ sum (valid full)
      rw [if_pos full]
      refine ⟨mid.full, by simp only [Entry.note, Notes.add, plain]; exact mid.counts, mid.packets, mid.departures, ?_, mid.forms⟩
      simp only [Records.arrived, List.foldl_append, mid.arrivals]
      rfl

  | @cut _ p k size s count valid =>
    have sum : Trace.summary (totalsOf s) = o.summary.add (Trace.received .Admitted size.val) := by
      rw [← sees.counts]; exact Trace.receive_summary .Admitted count
    refine ⟨?_, fun full => ?_⟩
    · simp only [Entry.note, Notes.add, plain]
      rw [← sum]; split <;> rfl
    · have full : r.full = true := (Entry.Writes.cut (k := k) count valid).full ▸ full
      have mid := (sees.rows full).count sorted p s _ sum (valid full)
      rw [if_pos full]
      refine ⟨mid.full, by simp only [Entry.note, Notes.add, plain]; exact mid.counts, mid.packets, mid.departures, ?_, mid.forms⟩
      simp only [Records.arrived, List.foldl_append, mid.arrivals]
      rfl

  | @noted _ p valid =>
    have sum : Trace.summary (totalsOf r.totals) = o.summary.add .zero := by
      rw [sees.counts]; simp [RunSummary.add, RunSummary.zero]
    refine ⟨?_, fun full => ?_⟩
    · simp only [Entry.note, Notes.add]
      rw [← sum]; simp only [Records.counted]
    · have full : r.full = true := by simp only [Records.counted] at full; split at full <;> assumption
      have := (sees.rows full).count sorted p r.totals _ sum (valid full)
      simpa only [Trace.counted, Entry.note, Notes.add, List.foldl_cons, List.foldl_nil] using this

private theorem note_add {classify : Trace.Classify} (e : Entry) (n : Notes) (o : DispatchSpec.Observations) :
    (e.note classify n).add o = n.add ((e.note classify {}).add o) := by
  have none' (a : RunSummary) : a.add .zero = a := by simp [RunSummary.add, RunSummary.zero]
  cases e <;> simp only [Entry.note, Notes.add, plain, none', List.foldl_cons, List.foldl_nil, RunSummary.add_assoc]

/-- The records of a call, in both. -/
theorem Entries.sees {classify : Trace.Classify} {es : List Entry} {r s : Records Unit}
    {o : DispatchSpec.Observations} (all : Entries es r s) (sees : Sees classify r o)
    (sorted : Trace.Sorted o.packets) : Sees classify s ((notes classify es).add o) := by
  induction all generalizing o with
  | nil => simpa [notes, Notes.add, RunSummary.add, RunSummary.zero] using sees
  | @cons e es r s t one _ ih =>
    rw [notes, List.foldr_cons, note_add]
    exact ih (one.sees sees sorted) (Trace.sorted_fold _ sorted)

/-! ## One event -/

/-- What the event with the result `r` records in the model. -/
def _root_.DaysExecutor.TransitionResult.notes {S : StateFamily} {k : NodeKind} (r : TransitionResult S k) : Notes :=
  ⟨r.summaryDelta, r.observedPackets, r.departures, r.arrivals⟩

/-- **The records `es` of a call are those of its event in the model**, `n`. `old` are the packets
that the model has recorded before. The packets may come in another order, and a packet may have a
newer mark if `old` has it already. -/
structure Booked (classify : Trace.Classify) (old : List PacketDescriptor) (es : List Entry) (n : Notes) : Prop where
  summary : (notes classify es).summary = n.summary
  packets : Trace.Sorted old → (notes classify es).packets.foldl (fun xs p => installDescriptor p xs) old =
    n.packets.foldl (fun xs p => installDescriptor p xs) old
  departures : (notes classify es).departures = n.departures
  arrivals : (notes classify es).arrivals = n.arrivals

/-- Both record the same, with the same marks. -/
theorem Booked.of {classify : Trace.Classify} {old : List PacketDescriptor} {es : List Entry} {n : Notes}
    (same : notes classify es = n) : Booked classify old es n := by
  subst same
  exact ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- **One event of the run**: the engine and the model still have recorded the same. -/
theorem Booked.sees {classify : Trace.Classify} {es : List Entry} {n : Notes} {r s : Records Unit}
    {o : DispatchSpec.Observations} (booked : Booked classify o.packets es n) (wrote : Entries es r s)
    (sees : Sees classify r o) (sorted : Trace.Sorted o.packets) : Sees classify s (n.add o) := by
  have := wrote.sees sees sorted
  rwa [show (notes classify es).add o = n.add o by
    simp only [Notes.add, booked.summary, booked.departures, booked.arrivals, booked.packets sorted]] at this

/-- **What an arm proves of its records**: `sees` holds after the call. -/
theorem Booked.after {S : StateFamily} {image : SimulationImage S} {n : NodeDescriptor} {e : Event}
    {t : TransitionResult S n.kind} {before : MachineState S} {classify : Trace.Classify} {es : List Entry}
    {r s : Records Unit} (booked : Booked classify before.observedPackets es t.notes) (wrote : Entries es r s)
    (wf : MachineWellFormed image before) (sees : Sees classify r (DispatchSpec.observe before)) :
    Sees classify s (DispatchSpec.observe (materializeScalarResult image n e t before)) :=
  Booked.sees (n := t.notes) booked wrote sees ((observedListCoherent_iff ..).mp wf.2.2.2.2.2.2).1

end DispatchProof.Ledger
