import Proof.Dispatch.Accepted
import Proof.Dispatch.Assembly
import Proof.Dispatch.Mapped
import Proof.Dispatch.SwitchRemote
import Proof.Dispatch.SwitchSelect

/-! # The two switch handlers in one run

[SwitchSelect.lean](SwitchSelect.lean) proves `switch_tx_ready` for any storage, and
[SwitchRemote.lean](SwitchRemote.lean) `switch_remote_arrival`. Here they are arms of a run.
`Setting.port` is the transmit port of the run: `hostPort` at a host and `gated` at a switch,
so both ready arms have one `choice`. At a switch it names the packet by the specification of
the discipline (`disciplined`), and F4 says that this packet leaves. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm SwitchReady
open HostArm (Known pathsOf)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {selected : Into.Selected}

/-- A port that sends nothing. It fills the part of a port that the other half defines. -/
def closed : Port (Role HostArm.Kept) where
  pick _ _ _ _ _ := none
  path _ _ _ := none
  start _ kept _ _ _ := kept

/-- The switch ports of a run. `host` is the host part of the port. -/
noncomputable abbrev gated (HPCC : Bool) (values : Values) (host : Port (Role HostArm.Kept)) : Port (Role HostArm.Kept) :=
  switchPort HPCC values.carried (pathsOf values.chosen) (disciplined (pathsOf values.chosen)) host

/-- **The transmit port of a run**, at its hosts and its switches. -/
noncomputable def Setting.port (r : Setting HeapT M A Y) : Port (Role HostArm.Kept) :=
  HostArm.portOf r.HPCC r.values (gated r.HPCC r.values closed)

/-- The same port, with its two parts in the other order. -/
theorem Setting.port_eq (r : Setting HeapT M A Y) :
    r.port = gated r.HPCC r.values (HostArm.portOf r.HPCC r.values closed) := by
  unfold Setting.port gated switchPort HostArm.portOf HostArm.hostPort
  congr 1

/-- **What `switch_tx_ready` still needs**, and the arrival with it. `ported` is what the arms of a switch
    assume of each port. -/
structure Switching (r : Setting HeapT M A Y) : Prop where
  calls : Routes r.d .SwitchTxReady (SwitchReady.step r.HPCC r.SPRAY)
  /-- The flag of the driver says whether the image has a sprayed fabric. -/
  sprayed : r.net.spray.isSome = r.SPRAY
  ported : r.good = Ported r.HPCC r.image r.net
  /-- A control frame of a switch is an admitted packet. -/
  frames : ∀ flow h, r.fits ⟨64#u64, flow, .pfc h, none⟩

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
theorem linked_stepped {HPCC : Bool} {image : SimulationImage Rows} {net : RustTime.image.SimulationImage} {kept : Kept}
    {seen : List Seen} {parent : event.Event} (good : Linked HPCC image net kept) :
    Linked HPCC image net (stepped kept seen parent) := by
  rcases stepped_eq kept seen parent with same | ⟨q, wfq, after, queues, is, same⟩
  · rwa [same]
  · rw [same]
    rcases good with (bare | ⟨port, watched⟩ | ⟨port, plain, watched⟩) | credit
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
    · refine .inr fun q' one => ?_
      obtain rfl := List.singleton_inj.mp one
      exact credit q queues

theorem Switching.remains (o : Switching r) {kept : Kept} {seen : List Seen} {parent : event.Event}
    (good : r.good kept) : r.good (stepped kept seen parent) := by
  rw [o.ported] at good ⊢
  refine ⟨linked_stepped good.1, good.2.along fun q' one' => ?_⟩
  rcases stepped_eq kept seen parent with same | ⟨q, wfq, after, queues, is, same⟩ <;> rw [same] at one' ⊢
  · exact ⟨q', one', rfl, id, id, fun some => ⟨some, id⟩⟩
  · obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, queues, rfl, id, id, fun some => ⟨some, fun no => by rw [is] at no; cases no⟩⟩

/-- **What `switch_remote_arrival` still needs**, besides `Switching`. `plain` and
    `spray` say for which runs the arm is proved. -/
structure Receiving (r : Setting HeapT M A Y) : Prop where
  plain : r.HPCC = false
  spray : r.SPRAY = false
  calls : Routes r.d .SwitchRemoteArrival (scalar.switch.TransitionState.switch_remote_arrival r.HPCC r.SPRAY)
  /-- The validator checks both classes of a flow. -/
  classes : SwitchArrive.Classed r.net
  /-- The validator refuses a port with link control whose link starts at another LP. -/
  rooted : SwitchArrive.Rooted r.image r.net

/-- **`switch_tx_ready` is an arm of every run**: FIFO, static priority, WFQ, DRR and WRR,
    each without link control, with PFC and with credits. HPCC and per-packet spraying may
    be on or off. -/
theorem switch_ready {m : Machine r selected} (s : MachineState Rows) (given : Accepted r)
    (listed : HostArm.Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (o : Switching r)
    (wired : InRun r.d r.image r.facts r.course r.values .SwitchTxReady (Serves r.image r.port) r.During →
      HostArm.Wired r.image r.net (pathsOf r.values.chosen) r.course (Known r.During)) :
    Proves m r.port.choice .SwitchTxReady (Serves r.image r.port) := by
  refine .of_arm (Serves.protocol m.ids m.oracle) (Serves.lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → HostArm.Still r.net x := fun there => run.still there
  have moded : ∀ {x s}, r.During x s → x.spray.isSome = r.SPRAY := fun there => (still there).sprays.trans o.sprayed
  have calls : Routes r.d .SwitchTxReady (SwitchReady.step r.HPCC r.SPRAY) := o.calls
  have wired := wired run
  have controls := o.controls given mapped
  have filled := fun {x s} (there : r.During x s) => given.filled (bits := r.values.sent) (still there)
  have ported := o.ported
  rw [r.port_eq] at run ⊢
  obtain ⟨c, d, image, net, HPCC, SPRAY, fits, good, course, x₀, events, log⟩ := r
  change good = Ported HPCC image net at ported
  subst ported
  exact ported_arm (HostArm.portOf HPCC _ closed) m.owned m.ids m.oracle m.distinct calls wired listed
    controls run filled moded m.buffer rfl rfl

/-- **`switch_remote_arrival` is an arm of every run without HPCC and without spraying**:
    the five disciplines, each without link control, with PFC and with credits. -/
theorem switch_arrival {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows) (given : Accepted r)
    (listed : HostArm.Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (o : Switching r)
    (p : Receiving r) :
    Proves m choice .SwitchRemoteArrival (Lands r.image (SwitchArrive.landings r.values.content)) := by
  refine .of_arm (Lands.protocol m.ids m.oracle) (Lands.lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → HostArm.Still r.net x := fun there => run.still there
  have calls : Routes r.d .SwitchRemoteArrival (scalar.switch.TransitionState.switch_remote_arrival false false) := by
    have calls : Routes r.d .SwitchRemoteArrival
        (scalar.switch.TransitionState.switch_remote_arrival r.HPCC r.SPRAY) := p.calls
    rwa [p.plain, p.spray] at calls
  have controls := o.controls given mapped
  have filled := fun {x s} (there : r.During x s) => given.filled (bits := r.values.sent) (still there)
  have roads : ∀ m ∈ r.image.nodes, m.kind = .switch → ∀ p, m.id ∈ r.course p →
      (r.image.packetIdentity p).kind ≠ .stageNotify ∧ (r.image.packetIdentity p).kind ≠ .rocePacingTimer :=
    fun _ mem switch p visits => Wiring.roads mapped.tabled m.ids mem switch (mapped.course ▸ visits)
  have ported := o.ported
  have plain := p.plain
  have spray := p.spray
  have rooted := p.rooted
  have classes := p.classes
  obtain ⟨c, d, image, net, HPCC, SPRAY, fits, good, course, x₀, events, log⟩ := r
  change HPCC = false at plain
  change good = Ported HPCC image net at ported
  change SPRAY = false at spray
  subst ported spray plain
  exact SwitchArrive.remote_arm m.owned m.ids m.oracle m.distinct calls listed controls classes roads
    rooted run filled m.buffer rfl rfl

end DispatchProof.Assembly
