import Proof.Dispatch.Accepted
import Proof.Dispatch.Assembly
import Proof.Dispatch.Mapped
import Proof.Dispatch.RemotePorts
import Proof.Dispatch.ReadyPorts

/-! # The two switch handlers in one run

[ReadyPorts.lean](ReadyPorts.lean) proves `switch_tx_ready` for any storage, and
[RemotePorts.lean](RemotePorts.lean) `switch_remote_arrival`. Here they are arms of a run.
`Setting.port` is the transmit port of the run: `hostPort` at a host and `gated` at a switch,
so both ready arms have one `choice`. At a switch it names the packet by the specification of
the discipline (`disciplined`), and F4 says that this packet leaves. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm SwitchReady
open HostArm (Known pathsOf)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- A port that sends nothing. It fills the part of a port that the other half defines. -/
def closed : Port (Role HostArm.Kept) where
  pick _ _ _ _ _ := none
  path _ _ _ := none
  start _ kept _ _ _ := kept

/-- The switch ports of a run. `host` is the host part of the port. -/
noncomputable abbrev gated (HPCC TRIM : Bool) (values : Values) (host : Port (Role HostArm.Kept)) : Port (Role HostArm.Kept) :=
  switchPort HPCC TRIM values.carried (pathsOf values.chosen) (disciplined (pathsOf values.chosen)) host values.slot

/-- **The transmit port of a run**, at its hosts and its switches. -/
noncomputable def Setting.port (r : Setting HeapT M A Y) : Port (Role HostArm.Kept) :=
  HostArm.portOf r.net r.HPCC r.TRIM r.values (gated r.HPCC r.TRIM r.values closed)

/-- The same port, with its two parts in the other order. -/
theorem Setting.port_eq (r : Setting HeapT M A Y) :
    r.port = gated r.HPCC r.TRIM r.values (HostArm.portOf r.net r.HPCC r.TRIM r.values closed) := by
  unfold Setting.port gated switchPort HostArm.portOf HostArm.hostPort
  congr 1 <;> (funext k; cases k <;> rfl)

/-- **What `switch_tx_ready` still needs**, and the arrival with it. `ported` is what the arms of a switch
    assume of each port. -/
structure Switching (r : Setting HeapT M A Y) : Prop where
  uncontrolled : Routing.Uncontrolled r.net
  alone : r.HPCC = true → r.SPRAY = false
  /-- The flag of the driver says whether the image has a sprayed fabric. -/
  sprayed : r.net.spray.isSome = r.SPRAY
  ported : r.good = Ported r.HPCC r.TRIM r.image r.net
  /-- The image of the model marks at departure and cuts as the ports say. -/
  tuned : Tuned r.image r.net r.TRIM
  /-- A control frame of a switch is an admitted packet. -/
  frames : ∀ flow h, r.fits ⟨64#u64, flow, .pfc h, none, false, false, false⟩

/-- **The facts about control frames** follow from the accepted tables. -/
theorem Switching.controls (o : Switching r) (given : Accepted r) {t : Tables r.d r.image} (mapped : Mapped r t) :
    Controls r.image r.net r.course r.fits where
  count := given.count
  small := given.small
  fits := o.frames
  course kind same found := by
    rw [mapped.course]
    exact Wiring.frame (by rw [← mapped.tabled.links]; exact link_ids_dense t.ids) kind same found

/-- A completion changes the state of WFQ only. -/
theorem stepped_eq (kept : Kept) (seen : List Seen) (parent : event.Event) :
    stepped kept seen parent = kept ∨ ∃ q wfq after, kept.queues = [q] ∧ q.scheduler = .WeightedFairQueue wfq ∧
      stepped kept seen parent = { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] } := by
  unfold stepped
  split
  · rename_i q _ packet queues
    split
    · rename_i wfq is
      split
      · exact .inr ⟨q, wfq, _, queues, is, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- A completion keeps the link control of a port. -/
theorem linked_stepped {HPCC TRIM : Bool} {image : SimulationImage Rows} {net : RustTime.image.SimulationImage} {kept : Kept}
    {seen : List Seen} {parent : event.Event} (good : Linked HPCC TRIM image net kept) :
    Linked HPCC TRIM image net (stepped kept seen parent) := by
  rcases stepped_eq kept seen parent with same | ⟨q, wfq, after, queues, is, same⟩
  · rwa [same]
  · rw [same]
    rcases good with (bare | ⟨port, watched⟩ | ⟨port, plain, watched⟩) | ⟨off, credit⟩
    · refine .inl (.inl fun q' one => ?_)
      obtain rfl := List.singleton_inj.mp one
      exact bare q queues
    · refine .inl (.inr (.inl ⟨fun q' one => ?_, fun q' p egress l one => ?_⟩)) <;>
        obtain rfl := List.singleton_inj.mp one
      · exact ⟨(port q queues).1, by simp only [servesHead]⟩
      · exact watched q p egress l queues
    · refine .inl (.inr (.inr ⟨fun q' one => ?_, plain, fun q' p egress l one => ?_⟩)) <;>
        obtain rfl := List.singleton_inj.mp one
      · exact ⟨(port q queues).1, by simpa only [servesHead, is] using (port q queues).2⟩
      · exact watched q p egress l queues
    · refine .inr ⟨off, fun q' one => ?_⟩
      obtain rfl := List.singleton_inj.mp one
      exact credit q queues

theorem Switching.remains (o : Switching r) {kept : Kept} {seen : List Seen} {parent : event.Event}
    (good : r.good kept) : r.good (stepped kept seen parent) := by
  rw [o.ported] at good ⊢
  obtain ⟨linked, firm, plain⟩ := good
  refine ⟨linked_stepped linked, firm.along fun q' one' => ?_, fun q' one' => ?_⟩
  swap
  · rcases stepped_eq kept seen parent with same | ⟨q, wfq, after, queues, is, same⟩ <;> rw [same] at one'
    · exact plain q' one'
    · obtain rfl := List.singleton_inj.mp one'
      exact fun trims => absurd is (plain q queues trims wfq)
  rcases stepped_eq kept seen parent with same | ⟨q, wfq, after, queues, is, same⟩ <;> rw [same] at one' ⊢
  · exact ⟨q', one', rfl, id, id, fun some => ⟨some, id⟩⟩
  · obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, queues, rfl, id, id, fun some => ⟨some, fun no => by rw [is] at no; cases no⟩⟩

/-- **What `switch_remote_arrival` still needs**, besides `Switching`. -/
structure Receiving (r : Setting HeapT M A Y) : Prop where
  /-- The validator checks both classes of a flow. -/
  classes : SwitchArrive.Classed r.net
  /-- The validator refuses a port with link control whose link starts at another LP. -/
  rooted : SwitchArrive.Rooted r.image r.net
  /-- The size of a data packet of a selective pair follows from its place in the flow. -/
  attempts : Edges.Attempts r.net r.fits
  prepared : AdaptiveArm.Prepared r.net r.fits

/-- **`switch_tx_ready` is an arm of every run**: FIFO, static priority, WFQ, DRR and WRR,
    each without link control, with PFC and with credits. HPCC and per-packet spraying may
    be on or off. -/
theorem switch_ready (m : Machine r) (s : MachineState Rows) (given : Accepted r)
    (listed : HostArm.Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (o : Switching r)
    (rooted : SwitchArrive.Rooted r.image r.net)
    (wired : ∀ {d : Driver A Rust Y}, InRun d r.image r.facts r.course r.values .SwitchTxReady (Serves r.image r.port) r.During →
      HostArm.Wired r.image r.net (pathsOf r.values.chosen) r.course (Known r.During)) :
    Shares r r.port.choice .SwitchTxReady (Serves r.image r.port) := by
  refine .of_arm (Serves.protocol m.ids m.oracle) (Serves.lawful s) fun w run => ?_
  have still : ∀ {x s}, r.During x s → HostArm.Still r.net x := fun there => run.still there
  have moded : ∀ {x s}, r.During x s → x.spray.isSome = r.SPRAY := fun there => (still there).sprays.trans o.sprayed
  have calls : Routes w.d .SwitchTxReady (SwitchReady.step r.HPCC r.SPRAY r.TRIM) := w.routed Into.switch_ready
  have wired := wired run
  have controls := o.controls given mapped
  have filled := fun {x s} (there : r.During x s) => given.filled (bits := r.values.sent) (still there)
  have ported := o.ported
  have tuned := o.tuned
  rw [r.port_eq] at run ⊢
  obtain ⟨c, d, image, net, HPCC, SPRAY, TRIM, fits, good, course, x₀, events, log⟩ := r
  change good = Ported HPCC TRIM image net at ported
  subst ported
  exact ported_arm (HostArm.portOf net HPCC TRIM _ closed) m.owned m.ids m.oracle m.distinct
    o.sprayed o.alone o.uncontrolled calls wired listed
    controls rooted run tuned filled moded w.buffer w.held w.rest

/-- **`switch_remote_arrival` is an arm of every run**: the five disciplines,
    each without link control, with PFC and with credits. HPCC and per-packet spraying may
    be on or off. -/
theorem switch_arrival (m : Machine r) {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : HostArm.Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (o : Switching r)
    (p : Receiving r) :
    Shares r choice .SwitchRemoteArrival (Lands r.image (SwitchArrive.landingsAt (pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot)) := by
  refine .of_arm (Lands.protocol m.ids m.oracle) (Lands.lawful s) fun w run => ?_
  have still : ∀ {x s}, r.During x s → HostArm.Still r.net x := fun there => run.still there
  have calls : Routes w.d .SwitchRemoteArrival (Routing.arrive r.HPCC r.SPRAY r.TRIM) :=
    w.routed Into.switch_arrival
  have controls := o.controls given mapped
  have filled := fun {x s} (there : r.During x s) => given.filled (bits := r.values.sent) (still there)
  have roads : ∀ m ∈ r.image.nodes, m.kind = .switch → ∀ p, m.id ∈ r.course p →
      (r.image.packetIdentity p).kind ≠ .stageNotify ∧ (r.image.packetIdentity p).kind ≠ .rocePacingTimer :=
    fun _ mem switch p visits => Wiring.roads mapped.tabled m.ids mem switch (mapped.course ▸ visits)
  have ported := o.ported
  have tuned := o.tuned
  have rooted := p.rooted
  have classes := p.classes
  have attempts := p.attempts
  obtain ⟨c, d, image, net, HPCC, SPRAY, TRIM, fits, good, course, x₀, events, log⟩ := r
  change good = Ported HPCC TRIM image net at ported
  subst ported
  exact SwitchArrive.remote_arm m.owned m.ids m.oracle m.distinct calls listed controls classes roads
    rooted tuned attempts o.sprayed o.alone o.uncontrolled p.prepared mapped.course
    run filled w.buffer w.held w.rest

end DispatchProof.Assembly
