import Proof.Round.Shipped
import Proof.Dispatch.Residents
import Proof.Dispatch.Slots

/-! # What the multicore engine collects at the end of a run

At the end, the coordinator has the LPs of all workers, and `gather` (`cpu/end.rs`) adds what each LP has to one `GatheredLps`. `Gathers` is the statement about it: if the
LPs together are the last state `g` of the serial engine (`Whole`), and if `gather` returns `Ok`, then `GatheredLps` has the parts of `g`. The LPs come in any order, so the
lists have the elements of `g` in any order. The code that sorts them and builds the `RunResult` comes after `gather`.

The statement leaves out the rows about TCP, AQM and mechanisms, and the path choices of the packets that have left. `gather` collects them, but `Part` says nothing about them.
The `RunResult` has them in `Full` mode only, as `diagnostics` and `observed_choices`. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (choiceOf ledger retainedIn)
open DispatchProof.Resumed (segments)

variable {H M A : Type}

/-! ## Before `gather` -/

/-- `gather_lps` starts with a free place for the state of each host and of each switch, and with nothing else. -/
structure Blank (im : image.SimulationImage) (all : cpu.end.GatheredLps) : Prop where
  hosts : all.host_states.val = List.replicate im.host_states.val.length none
  switches : all.switch_states.val = List.replicate im.switch_states.val.length none
  summary : Trace.summary (QueueRecord.totalsOf all.summary) = .zero
  residents : all.resident_packets.val = []
  segments : all.tcp_segment_ledger.val = []
  observed : all.observed_packets.entries = []
  departures : all.departures.val = []
  arrivals : all.arrivals.val = []
  events : all.pending_events.val = []
  memory : all.switches.val = (im.spray.map (·.switches.val)).getD []

/-- A state that has recorded nothing. Both constructors return one. -/
structure Unrecorded (x : State) : Prop where
  summary : Trace.summary (QueueRecord.totalsOf x.summary) = .zero
  observed : x.observed_packets.entries = []
  departures : x.departures.val = []
  arrivals : x.arrivals.val = []

/-- **What the end of the threads leaves**: the LPs `lps` of the coordinator, in any order. `o` are the states at the start of the run, `g` is the last serial state with its
    pending events, and `z n` is what the worker of LP `n` has. -/
structure Last (c : Containers H M A) (left : Nat → Prop) (pin : Node → Nat → Prop) (o : State × (Node → State)) (g : State) (pending : List Event) (z : Node → Seat)
    (lps : List (cpu.CpuLp H M)) : Prop where
  whole : Whole c.marks left pin o g pending [] z
  settled : Settled left g pending
  /-- The events of the serial engine fit into one list. -/
  room : pending.length ≤ Usize.max
  ids : (g.image.nodes.val.map (·.id)).Nodup
  /-- The coordinator has one LP for each node of the image. -/
  nodes : (lps.map (·.node)).Perm g.image.nodes.val
  lps : ∀ lp ∈ lps, (z lp.node).state = lp.transitions ∧ Lists c lp.futures (z lp.node).events ∧ ∀ q : event.PayloadId, pin lp.node q.val ↔ q ∈ lp.pinned_packets.entries
  /-- Each state of the image belongs to one node. -/
  hosts : Slots.Exact .Host g.image.nodes.val (HostArm.states g.hosts).length
  switches : Slots.Exact .Switch g.image.nodes.val g.switch_states.val.length
  sizes : g.image.host_states.val.length = (HostArm.states g.hosts).length ∧ g.image.switch_states.val.length = g.switch_states.val.length
  /-- Both engines started with empty records. -/
  start : Unrecorded o.1 ∧ ∀ n ∈ g.image.nodes.val, Unrecorded (o.2 n)
  /-- At the end of a run, the serial engine has no packet any more that has ended. -/
  live : ∀ q x, packets g q = some x → x.resident.terminal = false
  /-- The upstream completion of every cut has run by the end of the run. -/
  lengths : ∀ q, SwitchArm.saved g.packets q = 0#u32
  /-- Some LP pins each packet that the image left over. -/
  spare : ∀ q, left q → packets g q ≠ none → ∃ n ∈ g.image.nodes.val, pin n q
  /-- The sprayer has no path choice for a packet that is not there. -/
  lack : ∀ q, packets g q = none → picked g.spray q = none
  /-- A full stop drains the simultaneous completions. Every worker
      that still has a live choice has the current one. -/
  current : ∀ n ∈ g.image.nodes.val, ∀ p, ¬Earlier g.spray (z n).state.spray p
  /-- Each flow with sent segments starts at a node of the image. -/
  sources : ∀ e ∈ g.tcp_sent_segments.entries, e.2.entries ≠ [] → ∃ n ∈ g.image.nodes.val, owns g.image n e.1 = true

open DispatchProof.Assembly DispatchProof.SwitchArm in
/-- A saved length belongs to the upstream transmission of a packet cut at the same instant.
    If this completion were still pending at the end, its arrival would have to be pending
    too, or the packet would be left over from the image. Both would put a header on the
    upstream wire, which still has the uncut packet. -/
theorem ended_lengths {Y : Type} {r : Setting H M A Y} {g after} (ended : Start.Ended r g after) (q : Nat) :
    saved g.packets q = 0#u32 := by
  by_contra cut
  obtain ⟨_, _, _, _, _, _, ⟨_, copies⟩, during⟩ := ended.keeps
  obtain ⟨x, stored⟩ := Option.ne_none_iff_exists'.mp (mt saved_absent cut)
  obtain ⟨_, ⟨h, tag⟩, outstanding⟩ := copies.single q x stored cut
  obtain ⟨b, mem, done, rfl, _, _⟩ := outstanding.pending
  have header : IsHeader g b.payload := ⟨x, stored, header_iff.mpr ⟨h, tag⟩⟩
  have active := (during.copies.active _ header).1
  have whole : r.image.headerAt b.key.originNode b.payload ≠ true := by
    intro marked
    have wrong := header_copy marked
    change (r.image.wirePacket b).kind = .roceTrimmed at wrong
    rw [copies.serving _ mem done x stored] at wrong
    simp [copyOf, factsOf, transmitted, sent_uncut, uncut, tag, cut, HostArm.kindOf] at wrong
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩ := during.here
  rcases history.flight.paired b mem done (during.cuts.data active) with ⟨a, held, remote, id, _, origin⟩ | ⟨gone, _⟩
  · apply whole
    rw [origin, ← id]
    exact (during.copies.flying a held (.inl remote)).mpr (id.symm ▸ header)
  rcases during.rests.pairs b mem done (ended.quiet b mem) with spare | ⟨a, held, remote, id, _⟩
  · obtain ⟨v, initial⟩ := Option.ne_none_iff_exists'.mp spare.1
    have later : content g b.payload = some v := (during.rests.idle _ spare).1.trans initial
    rw [content, stored, Option.bind_some] at later
    split at later
    · contradiction
    cases later
    have old : IsHeader r.x₀ b.payload := by
      obtain ⟨e, was, eq⟩ := Option.bind_eq_some_iff.mp (show content r.x₀ b.payload = _ from initial)
      split at eq
      · contradiction
      have same := (Prod.mk.inj (Option.some.inj eq)).2
      exact ⟨e, was, header_iff.mpr ⟨h, same ▸ tag⟩⟩
    obtain ⟨c, is⟩ := Option.ne_none_iff_exists'.mp active
    rcases during.cuts.cases_cut is with ⟨rfl, _⟩ | ⟨_, _, _, _, src, _⟩
    · exact whole (by simp [SimulationImage.headerAt, is])
    · rw [cutSource_imported (header := r.facts.header) old] at src
      cases src
  · exact gone a held remote id

/-! ## After `gather` -/

/-- The sprayers `ys` of the LPs have what the sprayer `x` of the serial engine has: each path choice, and the state of each flow, at the LP where the flow starts. -/
structure Sprayed (net : image.SimulationImage) (x : Option scalar.SprayRuntime) (ys : List scalar.SprayRuntime) : Prop where
  none : x = none → ys = []
  choices : ∀ r, x = some r → ∀ p e, StoreProof.storeMap choiceOf r.packets p = some e ↔ ∃ y ∈ ys, StoreProof.storeMap choiceOf y.packets p = some e
  flows : ∀ r, x = some r → ∀ n ∈ net.nodes.val, ∀ f, owns net n f = true → ∃ y ∈ ys, sprayed y.flows f = sprayed r.flows f
  stores : ∀ y ∈ ys, StoreProof.StoreInv choiceOf y.packets

/-- **`all` has the parts of the last serial state `g`.** -/
structure Gathered (m : Mark) (g : State) (pending : List Event) (all : cpu.end.GatheredLps) (ys : List scalar.SprayRuntime) : Prop where
  hosts : all.host_states.val = (HostArm.states g.hosts).map some
  switches : all.switch_states.val = g.switch_states.val.map some
  summary : all.summary = g.summary
  events : (all.pending_events.val.map (project m)).Perm pending
  departures : all.departures.val.Perm g.departures.val
  arrivals : all.arrivals.val.Perm g.arrivals.val
  /-- Without `Full` observation nothing else is recorded. In `Full` mode `Whole` leaves two things open about the list of all packets: that the LP that writes the departure time
      into a packet has recorded this packet before, and that an LP has recorded each congestion bit that the serial engine has recorded. -/
  observed : g.observation_mode = .Summary → retainedIn all.observed_packets = retainedIn g.observed_packets
  /-- In `Summary` mode the serial engine has recorded no packet, no departure and no arrival. -/
  silent : g.observation_mode = .Summary → g.observed_packets.entries = [] ∧ g.departures.val = [] ∧ g.arrivals.val = []
  /-- Each packet of the serial engine is in the list. An LP that still transmits a packet may have a copy without the congestion bit. `distinct` returns an error if two
      copies differ, so one copy is left, and it is the packet of the serial engine. A run does not end with two such copies: a packet arrives at the next hop at the time when
      its transmission ends plus the propagation delay, so not before that end, and a run handles all events up to its last instant. -/
  residents : (∀ q x, packets g q = some x → x.descriptor ∈ all.resident_packets.val) ∧
    ∀ d ∈ all.resident_packets.val, ∃ x, packets g d.id.val = some x ∧ Near x.descriptor d
  segments : all.tcp_segment_ledger.val.Perm (segments g.tcp_sent_segments.entries)
  spray : Sprayed g.image g.spray ys

/-- **The statement.** If `gather` returns `Ok` for the LPs of the coordinator, then it has collected the last state of the serial engine. -/
def Gathers (c : Containers H M A) : Prop :=
  ∀ {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g : State} {pending : List Event} {z : Node → Seat} {lps : alloc.vec.Vec (cpu.CpuLp H M)}
    {blank all : cpu.end.GatheredLps} {ys : alloc.vec.Vec scalar.SprayRuntime},
    Last c left pin o g pending z lps.val → Blank g.image blank →
    cpu.end.gather c.store.heap c.store.map lps blank (alloc.vec.Vec.new _) = ok (.Ok (), all, ys) → Gathered c.marks g pending all ys.val

end EndCode
