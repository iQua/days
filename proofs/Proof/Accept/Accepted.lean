import Proof.Accept.HighBytes
import Proof.Accept.AdaptivePorts
import Proof.Accept.Checked
import Proof.Accept.TcpData
import Proof.Accept.FalconPackets

/-! # The premises of whole runs supplied by the validator -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof.Live
open DispatchProof.Start DispatchProof.Model DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf flowOf receiversOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- Fresh and restored Falcon senders are checked before dispatch. -/
theorem Accepted.falcon_boot (a : Accepted HPCC SPRAY SWIFT TRIM im last) (active : OnSpec.Falcon.Active im) :
    OnSpec.Falcon.Boot im :=
  a.falcons.boot active (a.reservations active) a.checked.toHostsStart a.events a.sends a.flowIds
    a.lone ⟨a.dense, a.hosts.1⟩ a.flows.routed

/-- With Adaptive the plan has no PLB labels. The spray check therefore
    excludes Swift and all Falcon packets, including pacing tokens. -/
theorem Accepted.adaptive (a : Accepted HPCC SPRAY SWIFT TRIM im last)
    (plan : spray.SprayImage) (has : im.spray = some plan) (mode : plan.config.mode = .Adaptive) :
    AdaptiveProof.Initial.Passed im plan ∧ Assembly.OrdinaryImage im := by
  have h : AdaptiveProof.Initial.Passed im plan :=
    ⟨has, mode, (a.planned plan has).1, (a.planned plan has).2⟩
  obtain ⟨labels, is, without, _⟩ := (plan_checked h.basic).1
  have initial := a.falcons.no_packets a.lone (without (Start.same (is.symm.trans h.switches.1))).1
  refine ⟨h, ?_, initial⟩
  intro s host g member handle kind
  obtain ⟨d, given, _, _, _, falcon⟩ := Senders.tokens a.tokened s host g member
    handle.pacing_timer_payload (by simp [Start.tokenOf, kind])
  have no := initial d given
  rw [falcon _ kind] at no
  cases no

/-- **The premises of `whole_run` about the image.** -/
theorem Accepted.premises (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Admissible HPCC SPRAY SWIFT im ∧ Staging im (marked im) := by
  have driven := flags_of a.driven a.unmixed
  have flag := driven.hpcc
  have moded := driven.spray
  have alone : HPCC = true → SPRAY = false := fun on => (driven.alone on).1
  have hosts := a.hosts
  have dense := a.dense
  have screened : Screened HPCC SPRAY im :=
    { a with
      flag, moded, alone
      paced := a.trimmed.choose_spec.paced a.clocked
      lanes := a.arrivals.lanes (packet_ids_nodup a.packetIds)
      stands := a.arrivals.stands (packet_ids_nodup a.packetIds)
      asked := a.asks
      attended := a.carded.attended a.falcons.turns a.rested.asleep
      separatePackets := a.separate_packets
      heard := a.heard.heard a.hears a.hosts a.lone
      bound := a.bounds
      sequenced := a.sequenced
      spraying := a.spraying
      uncontrolled := a.planned.uncontrolled
      tallied := fun _ => a.arrivals.queued.tallied
      adaptive := a.adaptive
      few := fun plan is => by simpa using ((plan_fits_iff _ _).mp (a.fits is)).2
      scan := a.events
      routed := a.flows.routed
      homed := a.ports
      carried := a.packets.carried
      places := a.positions
      marks := ⟨a.packets.marks, inputs_data (a.arrivals.lanes (packet_ids_nodup a.packetIds)) (packet_ids_nodup a.packetIds)⟩
      tokens := Senders.tokens a.tokened
      claims := a.ticked.claims
      made := by obtain ⟨_, ⟨reserved⟩, counts⟩ := a.reserved; exact a.numbered.allocated.made reserved counts
      unreleased := a.unstarted.unreleased
      boarded := a.boards
      ticking := a.ticking
      issued := a.attempted.issued a.unstarted hosts dense fun s ms g mg t kind => by
        have asks := a.asks s ms g mg
        simp only [Asked, kind] at asks
        obtain ⟨left, _, _, _, status, _⟩ := asks
        exact ⟨left, status⟩
      separate := separate_of a.recorded a.plain a.replied a.alone.choose_spec hosts dense fun q mq is => by
        cases HPCC with
        | true => exact flag
        | false => have := (hpcc_none flag).2 q mq; rcases is with ⟨h, is⟩ | ⟨h, is⟩ <;> simp_all
      apart := by rintro rfl; exact (alone_checked a.alone.choose_spec flag).1 }
  refine ⟨?_, a.staging⟩
  cases SWIFT with
  | false => exact { screened with ticks := a.timers.1 rfl, plainPackets := a.falcons.no_packets a.lone driven.swift }
  | true =>
    obtain rfl : HPCC = false := by cases HPCC with | false => rfl | true => exact nomatch (driven.alone rfl).2
    exact ⟨rfl, { screened with
      unpaced := a.timers.2 rfl
      sided := a.hears.sided screened.exact.1 a.sends
      drained := drained_of a.vetted
      acked := a.falcons.acked a.lone
      pacing := a.falcons.pacing a.lone
      sources := a.falcons.checked.sources a.lone
      boot := a.falcon_boot }⟩

/-- **The monitors watch the lanes that the driver claims**: those of `monitors::pause` in an image without credits,
    those of `monitors::grants` in an image without PFC. -/
theorem Accepted.watching (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    (Creditless im → Watching im (pauseClaims im)) ∧ (Pauseless im → Watching im (grantClaims im)) :=
  ⟨fun plain => ⟨a.policy, pauses_watched plain⟩, fun plain => ⟨a.policy, grants_watched plain⟩⟩

/-- What the walks of a sprayed flow need of the closure for its hops. -/
private theorem Accepted.spreading (a : Accepted HPCC SPRAY SWIFT TRIM im last) {P : Type}
    {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))} {p : P}
    (listed : im.spray.isSome = true → ∀ f ∈ im.flows.val, ∀ back all, hops.call p (f, back) = ok all → routeHops im f back = some all.val) :
    ∀ plan, im.spray = some plan → Spreading hops im p plan := fun plan is =>
  { hops := listed (by rw [is]; rfl)
    ids := packet_ids_nodup a.packetIds
    links := fun i l at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      have := DispatchProof.link_ids_dense a.linkIds i (by simpa [slice_val] using inside)
      simpa [slice_val, eq] using this
    woven := a.spraying.woven plan is
    seated := a.spraying.seated plan is
    narrow := ((plan_fits_iff _ _).mp (a.fits is)).1 }

/-- The third loop goes on from the notes of the second. In an image that trims it bounds the delay of each cut packet. -/
private theorem Accepted.cut (a : Accepted HPCC SPRAY SWIFT TRIM im last) {P : Type}
    {hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))} {p : P} {second : Notes} {c : trim.TrimConfig}
    (listed : im.spray.isSome = true → ∀ f ∈ im.flows.val, ∀ back all, hops.call p (f, back) = ok all → routeHops im f back = some all.val)
    (run : validate.packets.shortened hops Accept.noting im.links.deref im.flows.deref im.host_states.deref im.spray.isSome c.size_bytes p second = ok last) :
    notebook.Later second last ∧ Wiring.Shortened notebook last im c.size_bytes.val :=
  Trims.cut_delays notes (fun l mem => by
      have run := a.links
      unfold validate.structure.links at run
      obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
      simpa [slice_val] using (links_loop_facts im.nodes.deref _ _ 0#usize rfl run j (by simpa [slice_val] using inside) (by simp)).rate)
    (fun i f at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      simpa [slice_val, eq] using flow_ids_dense a.flowIds i (by simpa [slice_val] using inside))
    (a.spreading listed) run

/-- **The validator noted each hop that a packet can take**, on the fixed routes and on all paths of a sprayed flow. -/
theorem Accepted.walks (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Wiring.Walks notebook last im := by
  obtain ⟨_, _, _, _, _, _, _, _, _, config, listed, first, second, _, third⟩ := a.packets
  have walks := walks_of (HostArm.OneSender.single fun hi hj hp hq same => a.lone hi hj hp hq same) notes a.noting (a.spreading listed) first second
    (fun _ _ _ _ _ _ debt => by simp [reads, a.falcons.checked.held a.lone debt])
  cases config with
  | none => exact third ▸ walks
  | some c => exact Trims.walks_later walks (a.cut listed third).1

/-- **The delay of each cut packet is noted** (`Shortened`), with the size to which the image trims. -/
theorem Accepted.shortened_by (a : Accepted HPCC SPRAY SWIFT TRIM im last) {c : trim.TrimConfig} (trims : image.SimulationImage.trim_config im = ok (some c)) :
    Wiring.Shortened notebook last im c.size_bytes.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, config, listed, _, _, read, third⟩ := a.packets
  obtain rfl : config = some c := (Start.same (trims.symm.trans read)).symm
  exact (a.cut listed third).2

end DispatchProof.Accept
