import Proof.Dispatch.Accepted
import Proof.Dispatch.Assembly
import Proof.Dispatch.Mapped
import Proof.Dispatch.SwitchCreditArm

/-! # `switch_tx_ready` in one run

[SwitchCreditArm.lean](SwitchCreditArm.lean) proves the handler for any storage. Here it is one of
the nine arms of a run. `Setting.port` is the transmit port of the run: `hostPort` at a host and
`gated` at a switch, so both ready arms have one `choice`. -/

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

/-- The switch ports of a run without HPCC. `host` is the host part of the port. -/
noncomputable abbrev gated (values : Values) (host : Port (Role HostArm.Kept)) : Port (Role HostArm.Kept) :=
  switchPort (pathsOf values.chosen) (switched (pathsOf values.chosen)) host

/-- **The transmit port of a run**, at its hosts and its switches. -/
noncomputable def Setting.port (r : Setting HeapT M A Y) : Port (Role HostArm.Kept) :=
  HostArm.portOf r.HPCC r.values (gated r.values closed)

/-- The same port, with its two parts in the other order. -/
theorem Setting.port_eq (r : Setting HeapT M A Y) :
    r.port = gated r.values (HostArm.portOf r.HPCC r.values closed) := by
  unfold Setting.port gated switchPort HostArm.portOf HostArm.hostPort
  congr 1

/-- **What `switch_tx_ready` still needs.** `plain` says for which runs the arm is proved:
    all runs without HPCC. -/
structure Switching (r : Setting HeapT M A Y) : Prop where
  plain : r.HPCC = false
  calls : Routes r.d .SwitchTxReady (SwitchReady.step r.HPCC r.SPRAY)
  /-- The flag of the driver says whether the image has a sprayed fabric. -/
  sprayed : r.net.spray.isSome = r.SPRAY
  linked : r.good = Linked r.image r.net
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
theorem linked_stepped {image : SimulationImage Rows} {net : RustTime.image.SimulationImage} {kept : Kept}
    {seen : List Seen} {parent : event.Event} (good : Linked image net kept) :
    Linked image net (stepped kept seen parent) := by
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
  rw [o.linked] at good ⊢
  exact linked_stepped good

/-- **`switch_tx_ready` is an arm of every run without HPCC**: FIFO, static priority, WFQ, DRR
    and WRR, each without link control, with PFC and with credits. Per-packet spraying may
    be on or off. -/
theorem switch_ready {m : Machine r selected} (s : MachineState Rows) (given : Accepted r)
    (listed : HostArm.Listed r.image r.values.identity) {t : Tables r.d r.image} (mapped : Mapped r t) (o : Switching r)
    (wired : InRun r.d r.image r.facts r.course r.values .SwitchTxReady (Serves r.image r.port) r.During →
      HostArm.Wired r.image r.net (pathsOf r.values.chosen) r.course (Known r.During)) :
    Proves m r.port.choice .SwitchTxReady (Serves r.image r.port) := by
  refine .of_arm (Serves.protocol m.ids m.oracle) (Serves.lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → HostArm.Still r.net x := fun there => run.still there
  have moded : ∀ {x s}, r.During x s → x.spray.isSome = r.SPRAY := fun there => (still there).sprays.trans o.sprayed
  have calls : Routes r.d .SwitchTxReady (SwitchReady.step false r.SPRAY) := o.plain ▸ o.calls
  have wired := wired run
  have controls := o.controls given mapped
  have filled := fun {x s} (there : r.During x s) => given.filled (bits := r.values.sent) (still there)
  have linked := o.linked
  rw [r.port_eq] at run ⊢
  obtain ⟨c, d, image, net, HPCC, SPRAY, fits, good, course, x₀, events, log⟩ := r
  change good = Linked image net at linked
  subst linked
  exact switched_arm (HostArm.portOf HPCC _ closed) HostArm.hosts_agree m.owned m.ids m.oracle m.distinct calls wired listed
    controls run filled moded m.buffer rfl rfl

end DispatchProof.Assembly
