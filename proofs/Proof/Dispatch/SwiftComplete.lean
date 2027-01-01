import Proof.Dispatch.Complete
import Proof.Dispatch.SwiftOpen
import Proof.Dispatch.StartAttempts
import Proof.Dispatch.OnSpec.FalconOrdinary

/-! # A run of the shipped Scalar engine with Swift

`first_swift_run` is `first_run` for an image with Swift. The driver uses the dispatcher of Swift
(`image_has_swift`). The image may also have Falcon, RoCE, TCP, constant sources and collectives, all
five disciplines, PFC, credits, packet trimming and a spray plan with labelled flows (PLB). It has no HPCC. The bodies of the nine arms are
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
structure SwiftApproved (SPRAY : Bool) (im : Image) : Prop extends Screened false SPRAY im where
  /-- No timer packet is one of HPCC. -/
  unpaced : ∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer
  /-- No host sends the flow of its own Swift receiver. -/
  sided : HostArm.OneSided im
  /-- The packet of each drain timer is in the image. -/
  drained : Drained im
  /-- Each Falcon timer token belongs to its declared endpoint. -/
  acked : Acked im
  pacing : OnSpec.Falcon.Pacing im
  sources : OnSpec.FalconSources im
  /-- Sender shape, coverage, timer and host rows when Falcon is in use. -/
  boot : OnSpec.Falcon.Active im → OnSpec.Falcon.Boot im

variable {SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

theorem SwiftApproved.relays (p : SwiftApproved SPRAY im) : Relays im := by
  intro f mem
  exact p.routed.relays p.nodeIds f (by simpa [slice_val] using mem)

/-- `Relays` for the image of the model. -/
theorem Relays.relayed {l : Launch HeapT M A Y} (relays : Relays l.im) : HostArm.Relayed l.setting.image l.im := by
  intro f mem path listed k inside n declared named
  obtain ⟨e, own, rfl⟩ := List.mem_map.mp (show n ∈ l.im.nodes.val.map descriptor from declared)
  have := relays f mem path listed k inside e own (UScalar.eq_of_val_eq named)
  change EventProof.role e.kind = _
  rw [this]; rfl

theorem SwiftApproved.falcon (p : SwiftApproved SPRAY im) (start : Starts im mode x)
    {t : Tables d (first false SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first false SPRAY TRIM c d sides im x log).setting t)
    (options : Optioned TRIM im) (m : Machine (first false SPRAY TRIM c d sides im x log).setting) :
    FalconReady (first false SPRAY TRIM c d sides im x log).setting := by
  let l := first false SPRAY TRIM c d sides im x log
  by_cases has : OnSpec.Falcon.Active im
  swap
  · exact OnSpec.Falcon.ordinary_ready has p.pacing p.sources ⟨_, start⟩ p.toPassed.single
  have boot := p.boot has
  have inner := p.toScreened.decoding start o
  have accepted := Passed.accepted (l := l) p.toPassed start first_whole p.toPassed.single
  have rows : OnSpec.Falcon.Premises l.setting :=
    ⟨m, Launch.listed, ⟨t, Decoding.mapped (l := l) inner p.toPassed.placed⟩, rfl, rfl,
      rfl, rfl, rfl, ⟨_, start⟩, accepted.one, p.bound, boot.hosts, p.separatePackets, p.sources⟩
  have B := Passed.attempts (l := l) (p.toScreened.passed start o) start inner first_whole boot.checked
  exact OnSpec.Falcon.ready_of rows B (Launch.falcon_pins (l := l) start p.tokens) p.pacing
    accepted.small boot.limit (OnSpec.Falcon.Standing.initial rows B boot options.cutting.own)

/-- **The premises of the nine arms** of a run with Swift. -/
theorem SwiftApproved.arms (p : SwiftApproved SPRAY im) (start : Starts im mode x)
    {t : Tables d (first false SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first false SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false SPRAY true TRIM)
    {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n last im (headerSize im))
    (linking : Linking false im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (m : Machine (first false SPRAY TRIM c d sides im x log).setting) : SwiftOpen m t :=
  { p.toScreened.shared start o ledger walks options short linking channels staging m with
    enters := Into.enters_swift ops
    hpcc := rfl
    stop := rfl
    acks := Passed.ack_tokens (l := first false SPRAY TRIM c d sides im x log) p.toPassed start p.acked first_whole fun stage => stage.still
    falcon := p.falcon start o options m
    pins := Launch.falcon_pins (l := first false SPRAY TRIM c d sides im x log) start p.tokens
    tokens := fun q token => by
      obtain ⟨u, loaded, kind⟩ := Launch.swift_loaded (l := first false SPRAY TRIM c d sides im x log) start rfl p.unpaced q token
      refine ⟨u, loaded, ?_⟩
      rcases kind with kind | kind | kind | kind
      · exact .inr (.inr (.inl (.inl kind)))
      · exact .inl kind
      · exact .inr (.inl kind)
      · exact .inr (.inr (.inr kind))
    drains := Passed.drain_tokens (l := first false SPRAY TRIM c d sides im x log) p.toPassed start p.drained first_whole fun stage => stage.still
    relayed := Relays.relayed (l := first false SPRAY TRIM c d sides im x log) p.relays
    steers := p.steers }

/-- **The run of the shipped driver**, for an accepted image with Swift, without HPCC. -/
theorem first_swift_run (p : SwiftApproved SPRAY im) (start : Starts im mode x)
    {t : Tables d (first false SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first false SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false SPRAY true TRIM)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n notes im (headerSize im))
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first false SPRAY TRIM c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first false SPRAY TRIM c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (swiftBodies r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log
        frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) := by
  intro r
  have linking := p.toScreened.linking watching
  have passed := p.passed start o
  have inner := p.decoding start o
  have machine := Passed.machine (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole
  obtain ⟨init, whole⟩ := Passed.whole (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole
    (options.cutting.along (l := first false SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start
      first_whole (Wiring.wired o.tabled (p.decoding start o).decoded).distinct) p.once p.toScreened.steers options.choosing.mix p.paced p.flowing
    (Passed.ported (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole options.choosing linking channels) fallback startup calls memory
  obtain ⟨lawful, frames, after, run⟩ := (p.arms start o ops ledger walks options short linking channels staging machine).assembled init whole
  exact ⟨_, init, lawful, frames, after, run, Passed.recorded (l := first false SPRAY TRIM c d sides im x log) p.toPassed start first_whole init run⟩

end DispatchProof.Start
