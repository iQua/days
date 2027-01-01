import Proof.Dispatch.HostReady
import Proof.Dispatch.ReadyCopies
import Proof.Dispatch.Split
import Proof.Dispatch.Telemetry

/-! # A write into the packet that leaves

The common handler stamps a departing NSCC ACK. After the handler, the dispatcher
of a Swift run may make a second write. Neither changes the packet's identity or CE bit. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof

variable {sentBits : SentBits} {x y : Rust}

/-- The write changes the header of the packet, and nothing that the run fixes. -/
structure HeaderWrites (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) : Prop where
  alike : ∀ t d, Alike (write t d) d
  bit : ∀ t d, (write t d).ecn_marked = d.ecn_marked
  plain : ∀ t d b, write t { d with ecn_marked := b } = { write t d with ecn_marked := b }

/-- The packet in service at the host. -/
def serviced (x : Rust) (n : RustTime.image.NodeDescriptor) : Option Nat :=
  (states x.hosts)[n.state_slot.val]?.bind fun s => s.in_service.map (·.val)

theorem serviced_row {x : Rust} {n : RustTime.image.NodeDescriptor} {R : Row Kept}
    (at' : (hosts sentBits x)[n.state_slot.val]? = some R) : serviced x n = R.busy := by
  rw [hosts, List.getElem?_mapIdx] at at'
  obtain ⟨s, here, rfl⟩ := Option.map_eq_some_iff.mp at'
  simp only [serviced, here, Option.bind_some, row]; rfl

/-- The run `y` is `x` after the write to the packet `p`, if there is one. -/
structure Written (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) (x y : Rust)
    (p : Option Nat) (now : U64) : Prop where
  alone : ∃ ps observed, y = { x with packets := ps, observed_packets := observed }
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  table : packets y = fun q => (packets x q).map fun e =>
    if p = some q then { e with descriptor := write now e.descriptor } else e
  lengths : saved y.packets = saved x.packets
  /-- The retained packet of `p` gets the new header too. -/
  noted : y.observed_packets = x.observed_packets ∨ ∃ q e, p = some q ∧ packets x q = some e ∧
    Restamped x.observed_packets y.observed_packets q (write now e.descriptor)

/-- On a wake at a host, `dispatch_into` clears its buffer, calls the common handler and makes the write. -/
def ReadyRoutes {A Y : Type} (d : Driver A Rust Y)
    (step : Rust → RustTime.image.NodeDescriptor → event.Event → Children →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × Children))
    (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor) : Prop :=
  ∀ {x n a old y out}, n.kind = .Host → a.kind = .TxReady → d.ops.dispatch_into x n .HostTxReady a old = ok (.Ok (), y, out) →
    ∃ blank x1, blank.val = [] ∧ step x n a blank = ok (.Ok (), x1, out) ∧
      (x1.local_node = none → StoreProof.StoreInv StoreProof.payloadOf x1.packets → Written write x1 y (serviced x1 n) a.key.time_ns)

section Written

variable {write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor} {z : Rust}
  {left : Option Nat} {now : U64}

/-- The common handler writes first. A dispatcher may make a second write, for Swift. -/
def atServiceTime (on : Bool) (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor)
    (now : U64) (d : RustTime.image.PacketDescriptor) := write now (nsccWrite on now d)

theorem HeaderWrites.service (on : Bool) (h : HeaderWrites write) : HeaderWrites (atServiceTime on write) := by
  refine ⟨fun t d => ?_, fun t d => h.bit t (nsccWrite on t d), fun t d b => h.plain t (nsccWrite on t d) b⟩
  have a := h.alike t (nsccWrite on t d)
  have b := nscc_alike on t d
  exact ⟨a.id.trans b.id, a.size.trans b.size, a.flow.trans b.flow, a.kind.trans b.kind, a.edge.trans b.edge,
    a.dated.trans b.dated, a.choice.trans b.choice, a.nscc.trans b.nscc, a.falcon.trans b.falcon⟩

/-- Keep the observation of the common handler with the first state. Both packet writes
    are to the same slot. Only the second write can still affect the retained descriptor. -/
theorem Written.service {on : Bool} (step : AfterStamp on now left x y) (last : Written write y z left now) :
    Written (atServiceTime on write) { x with observed_packets := y.observed_packets } z left now := by
  refine ⟨?_, last.store, ?_, last.lengths.trans step.lengths, ?_⟩
  · obtain ⟨_, _, rfl⟩ := step.alone
    obtain ⟨_, _, rfl⟩ := last.alone
    exact ⟨_, _, rfl⟩
  · rw [last.table, step.table]
    funext q
    change ((packets x q).map _).map _ = (packets x q).map _
    cases packets x q with
    | none => rfl
    | some e => by_cases here : left = some q <;> simp [here, atServiceTime]
  · rcases last.noted with same | ⟨q, e, eq, stored, kept⟩
    · exact .inl same
    rw [step.table] at stored
    obtain ⟨e₀, old, rfl⟩ := Option.map_eq_some_iff.mp stored
    rw [ite_eq_left eq] at kept
    exact .inr ⟨_, e₀, eq, old, kept⟩

theorem Shifted.observed {w : Rust} {slot : Nat} {N : Row Kept}
    (F : Shifted sentBits w x slot N) (y : Rust) :
    Shifted sentBits w { x with observed_packets := y.observed_packets } slot N :=
  ⟨F.own, F.switches, F.single, F.timers, F.whole, F.net, F.choices, ⟨F.calm.1, F.calm.2, F.calm.3⟩⟩

theorem real_observed (h : Real (hostStorage sentBits) x) (y : Rust) :
    Real (hostStorage sentBits) { x with observed_packets := y.observed_packets } :=
  ⟨h.whole, h.single, h.store, h.counted, h.idle, h.leaves⟩

theorem Written.shifted (W : Written write x z left now) {w : Rust} {slot : Nat} {N : Row Kept}
    (F : Shifted sentBits w x slot N) : Shifted sentBits w z slot N := by
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
  exact ⟨F.own, F.switches, F.single, F.timers, F.whole, F.net, F.choices, ⟨F.calm.1, F.calm.2, F.calm.3⟩⟩

theorem Written.held (W : Written write x z left now) : HostArm.held z = HostArm.held x := by
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W; rfl

theorem Written.elsewhere (W : Written write x z left now) {p : Nat} (other : left ≠ some p) :
    packets z p = packets x p := by
  rw [W.table]; simp [other]

theorem Written.same (W : Written write x z left now) (writes : HeaderWrites write) (p : Nat)
    (e' : StoreSpec.Entry RustTime.image.PacketDescriptor) (stored : packets z p = some e') :
    ∃ e, packets x p = some e ∧ e'.resident = e.resident ∧ Alike e'.descriptor e.descriptor := by
  rw [W.table] at stored
  obtain ⟨e, old, rfl⟩ := Option.map_eq_some_iff.mp stored
  refine ⟨e, old, ?_⟩
  split
  · exact ⟨rfl, writes.alike _ _⟩
  · exact ⟨rfl, .refl _⟩

theorem Written.real (W : Written write x z left now) (writes : HeaderWrites write)
    (real : Real (hostStorage sentBits) x) : Real (hostStorage sentBits) z := by
  have same := W.same writes
  have store := W.store
  obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
  refine ⟨real.whole, real.single, store, fun p e' stored => ?_, fun p e' stored gone k r mem => ?_, fun p e' stored gone => ?_⟩
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    rw [eq]; exact real.counted p e old
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    exact real.idle p e old (eq ▸ gone) k r mem
  · obtain ⟨e, old, eq, _⟩ := same p e' stored
    rw [eq] at gone ⊢; exact real.leaves p e old gone

/-- **The write changes no record.** The model does not have the header field. The packet has a CE bit
    only if its record has it (`Reports.marks`). -/
theorem Written.reports {s : MachineState (family (Role Kept))}
    (W : Written write x z left now) (writes : HeaderWrites write)
    (packet : ∀ {q e}, left = some q → packets x q = some e → ∀ d ∈ s.observedPackets,
      d.id = q → d.identity = copyOf q e.descriptor)
    (reports : Reports x s) : Reports z s := by
  have table := W.table
  have noted := W.noted
  have was : ∀ {p e'}, packets z p = some e' →
      ∃ e, packets x p = some e ∧ e.descriptor.ecn_marked = e'.descriptor.ecn_marked := by
    intro p e' stored
    rw [table] at stored
    obtain ⟨e, old, rfl⟩ := Option.map_eq_some_iff.mp stored
    refine ⟨e, old, ?_⟩
    split
    · exact (writes.bit _ _).symm
    · rfl
  have names : ∀ {q e}, left = some q → packets x q = some e → (write now e.descriptor).id.val = q := by
    intro q e is stored
    refine stored_id (e := { e with descriptor := write now e.descriptor }) W.store ?_
    rw [table]; simp [stored, is]
  refine ⟨?_, fun p e' stored mark known => ?_, fun b mem done e' stored => ?_⟩
  · obtain ⟨⟨_, _, rfl⟩, _, _⟩ := W
    refine ⟨reports.same.counts, fun full => ?_⟩
    have mirror := reports.same.rows full
    refine ⟨mirror.full, mirror.counts, fun i => ?_, mirror.departures, mirror.arrivals, mirror.forms⟩
    have old := mirror.packets i
    change _ = (retainedIn _ i).map _
    change _ = (retainedIn _ i).map _ at old
    rcases noted with same | ⟨q, e, is, stored, restamped⟩
    · rw [same]; exact old
    rcases restamped i with same | ⟨rfl, r, was', now'⟩
    · rw [same]; exact old
    rw [was', Option.map_some] at old
    rw [now', Option.map_some, old]
    obtain ⟨inside, id⟩ := Trace.found old
    have facts := packet is stored _ inside id
    have alike := writes.alike now e.descriptor
    have named : (write now e.descriptor).id.val = i.val := names is stored
    have bit : r.ecn_marked = ((write now e.descriptor).ecn_marked || r.ecn_marked) := by
      rw [writes.bit]
      cases on : e.descriptor.ecn_marked with
      | false => rfl
      | true =>
        obtain ⟨q, look, mark⟩ := reports.marks _ e stored on (by change Trace.lookup i.val (observe s).packets ≠ none; rw [old]; simp)
        obtain rfl := Option.some.inj (old.symm.trans look)
        rw [Bool.true_or]; exact mark
    simp only [Trace.descriptor, DaysExecutor.PacketDescriptor.identity, copyOf, factsOf, PacketIdentity.mk.injEq] at facts
    simp only [Trace.descriptor, alike.size, alike.flow, alike.kind, facts, ← bit, named]
  · obtain ⟨e, old, same⟩ := was stored
    exact reports.marks p e old (same.trans mark) known
  · obtain ⟨e, old, same⟩ := was stored
    exact (reports.serves b mem done e old).imp same.symm.trans id

end Written

/-- The host port when the dispatcher makes this write. -/
def writing (write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor)
    (port : Port (Role Kept)) : Port (Role Kept) :=
  { port with sends := fun k => match k with
      | .host => fun seen a => (port.sends .host seen a).map (·.map fun s => (s.1, write a.key.time_ns s.2))
      | .switch => port.sends .switch }

theorem writing_none {port : Port (Role Kept)} :
    writing (fun _ d => d) port = port := by
  obtain ⟨pick, path, start, hands, ahead, departure, notes, sends⟩ := port
  simp only [writing, Port.mk.injEq, true_and, and_true]
  funext k seen a
  cases k with
  | host => simp
  | switch => rfl

end DispatchProof.HostArm
