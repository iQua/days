import Proof.Dispatch.Complete
import Proof.Dispatch.SwiftOpen

/-! # A run of the shipped Scalar engine with Swift

`first_swift_run` is `first_run` for an image with Swift. The driver uses the dispatcher of Swift
(`image_has_swift`). The image may also have RoCE, DCQCN, TCP, rate sources and collectives, all
five disciplines, PFC and credits. It has no HPCC and no spraying. The bodies of the nine arms are
`swiftBodies`, and F1 to F5 hold for the run as for a run without Swift. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf)

variable {HeapT M A Y : Type} [Ord M]

/-- **Only switches relay packets** on the routes of the image. `flows::check` says so. -/
def Relays (im : Image) : Prop :=
  ∀ f ∈ im.flows.deref.val, ∀ path ∈ [f.route.val, f.reverse_route.val], ∀ l ∈ path.tail,
    ∀ n ∈ im.nodes.val, n.id = Route.sourceOf im.links.deref l → n.kind = .Switch

/-- **What the validator checked of an image with Swift**, beside `Screened`. -/
structure SwiftApproved (im : Image) : Prop extends Screened false false im where
  /-- No timer packet is one of HPCC. -/
  unpaced : ∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer
  /-- No host sends the flow of its own Swift receiver. -/
  sided : HostArm.OneSided im
  /-- The packet of each drain timer is in the image. -/
  drained : Drained im

variable {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

theorem SwiftApproved.relays (p : SwiftApproved im) : Relays im := by
  intro f mem
  exact p.routed.relays p.nodeIds f (by simpa [slice_val] using mem)

/-- `Relays` for the image of the model. -/
theorem Relays.relayed {l : Launch HeapT M A Y} (relays : Relays l.im) : HostArm.Relayed l.setting.image l.im := by
  intro f mem path listed k inside n declared named
  obtain ⟨e, own, rfl⟩ := List.mem_map.mp (show n ∈ l.im.nodes.val.map descriptor from declared)
  have := relays f mem path listed k inside e own (UScalar.eq_of_val_eq named)
  change EventProof.role e.kind = _
  rw [this]; rfl

/-- **The premises of the nine arms** of a run with Swift. -/
theorem SwiftApproved.arms (p : SwiftApproved im) (start : Starts im mode x)
    {t : Tables d (first false false c d sides im x log).setting.image}
    (o : Driven (first false false c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false false true)
    {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (linking : Linking false im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (m : Machine (first false false c d sides im x log).setting) : SwiftOpen m t :=
  { p.toScreened.shared start o ledger walks linking channels staging m with
    enters := Into.enters_swift ops
    hpcc := rfl
    spray := rfl
    tokens := fun q token => by
      obtain ⟨u, loaded, kind⟩ := Launch.swift_loaded (l := first false false c d sides im x log) start rfl p.unpaced q token
      refine ⟨u, loaded, ?_⟩
      rcases kind with kind | kind | kind
      · exact .inr (.inr (.inl kind))
      · exact .inl kind
      · exact .inr (.inl kind)
    pairs := Passed.swift_tokens (l := first false false c d sides im x log) p.toPassed start
    drains := Passed.drain_tokens (l := first false false c d sides im x log) p.toPassed start p.drained fun stage => stage.still
    apart := p.sided
    relayed := Relays.relayed (l := first false false c d sides im x log) p.relays
    unsprayed := fun q => by
      unfold Wiring.chosen
      split
      · by_contra some'
        obtain ⟨way, is⟩ := Option.ne_none_iff_exists'.mp some'
        obtain ⟨_, _, on, _⟩ := Launch.offered (l := first false false c d sides im x log) is
        cases on
      · rfl }

/-- **The run of the shipped driver**, for an accepted image with Swift, without HPCC and spraying. -/
theorem first_swift_run (p : SwiftApproved im) (start : Starts im mode x)
    {t : Tables d (first false false c d sides im x log).setting.image}
    (o : Driven (first false false c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false false true)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first false false c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first false false c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image r.port.choice (Dispatched (swiftBodies r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log
        frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) := by
  intro r
  have linking := p.toScreened.linking watching
  have passed := p.passed start o
  have inner := p.decoding start o
  have machine := Passed.machine (l := first false false c d sides im x log) passed start inner
  obtain ⟨init, whole⟩ := Passed.whole (l := first false false c d sides im x log) passed start inner p.paced p.flowing
    (Passed.ported (l := first false false c d sides im x log) passed start inner linking channels) fallback startup calls memory
  obtain ⟨lawful, frames, after, run⟩ := (p.arms start o ops ledger walks linking channels staging machine).assembled whole
  exact ⟨_, init, lawful, frames, after, run, Passed.recorded (l := first false false c d sides im x log) p.toPassed start init run⟩

end DispatchProof.Start
