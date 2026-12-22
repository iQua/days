import Proof.Dispatch.Paces
import Proof.Dispatch.StartArms

/-! # The stages of a collective at the start of a run

A stage without a transport has a constant source. For a compute stage the source waits for
the length of the computation. For a stage between two GPUs of one server it sends one notice
to the other host, over a channel of its own. This file proves from the checks of the
validator what the handler of a pacing timer needs of them: who runs a stage
(`Staging.staffed`), and the way of each notice (`Launch.ways`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf Known)

variable {HeapT M A Y : Type} {im : Image} {l : Launch HeapT M A Y}

/-- **The flow has a stage of a collective.** Only such a stage makes a notice. -/
def Noticed (im : Image) (flow : event.FlowId) : Prop :=
  ∃ h ∈ im.host_states.val, ∃ (k : Nat) (g : image.FlowGeneratorState) (r : image.CollectiveStage) (w : _),
    h.generators.val[k]? = some g ∧ h.stages.val[k]? = some (some r) ∧ r.role = .Collective w ∧ g.flow = flow

/-- **What the validator checks of a stage with a constant source** (`validate_compute_stage`,
    `validate_notify_timer`, `validate_packets_and_derive_delays`). `marked` is
    `is_notify_flow`: `notify_lanes` found the channel of these flows. -/
structure Staging (im : Image) (marked : image.FlowDescriptor → Bool) : Prop where
  constant : ∀ h ∈ im.host_states.val, ∀ {k : Nat} {g : image.FlowGeneratorState} {r w}, h.generators.val[k]? = some g →
    h.stages.val[k]? = some (some r) → r.role = .Compute w → ∃ c, g.kind = .Constant c ∧ c.packet_size_bytes = 0#u64
  marks : ∀ h ∈ im.host_states.val, ∀ {k : Nat} {g : image.FlowGeneratorState} {r w c}, h.generators.val[k]? = some g →
    h.stages.val[k]? = some (some r) → r.role = .Collective w → g.kind = .Constant c →
      ∀ f ∈ im.flows.val, f.id = g.flow → marked f = true
  /-- The source keeps the delay of the channel (`FlowIndex::notify_lane`). -/
  lane : ∀ h ∈ im.host_states.val, ∀ {k : Nat} {g : image.FlowGeneratorState} {r w c}, h.generators.val[k]? = some g →
    h.stages.val[k]? = some (some r) → r.role = .Collective w → g.kind = .Constant c →
      ∀ f ∈ im.flows.val, f.id = g.flow → ∃ i d, Joins im.links.val im.channels.val (f.source, f.target) i ∧
        im.channels.val[i]? = some d ∧ d.min_delay_ns = c.first_departure_ns
  notices : ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → Noticed im q.flow

/-- **Who runs a stage.** `tcpless` says that no stage of the image has a TCP sender. The
    validator accepts such stages, so this limits the runs. -/
theorem Staging.staffed {marked : image.FlowDescriptor → Bool} (staging : Staging im marked)
    (tcpless : ∀ h ∈ im.host_states.val, ∀ {k : Nat} {g : image.FlowGeneratorState} {r t}, h.generators.val[k]? = some g →
      h.stages.val[k]? = some (some r) → g.kind ≠ .Tcp t) : HostArm.Staffed im :=
  ⟨tcpless, fun h mem _ _ _ _ sender stage role => (staging.constant h mem sender stage role).imp fun _ is => is.1⟩

/-- **The timer of a compute stage has 0 bytes.** -/
theorem Staging.timers {marked : image.FlowDescriptor → Bool} (staging : Staging im marked) : HostArm.EmptyTimers im := by
  intro h mem i g r w sender stage role
  obtain ⟨c, is, empty⟩ := staging.constant h mem sender stage role
  simp [HostArm.fixedOf, is, HostArm.Transport.least, empty]

/-- **The way of each notice of the run.** `made` says it of the packets that the handlers make. -/
theorem Launch.ways [Ord M] {via : Wiring.Choices} (p : Passed l.im via) {t : Tables l.setting.d l.setting.image}
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.setting.net t) (channels : t.channels.channels = l.im.channels.deref)
    (ids : UniqueNodeIds l.setting.image) (facts : Facts l.setting.image t.links.val t.channels.channels.val t.channels.control t.channels.notify)
    (staging : Staging l.im t.channels.notifies.marked) {mode : scalar.ObservationMode} (start : Starts l.im mode l.x)
    (made : ∀ u, l.fits u → u.kind = .stageNotify → Noticed l.im u.flow) :
    HostArm.Ways l.setting.image l.setting.course l.im := by
  intro m mem host h here g inside c constant q kind flow f found
  -- The flow of the notice has a stage of a collective, and its source is `g`.
  have noticed : Noticed l.im g.flow := by
    change (packetOf l.setting.values.identity q).kind = _ at kind
    change (packetOf l.setting.values.identity q).flow = _ at flow
    unfold packetOf at kind flow
    cases is : l.setting.values.identity q with
    | none => rw [is] at kind; cases kind
    | some u =>
      rw [is] at kind flow
      have same : u.flow = g.flow := UScalar.eq_of_val_eq flow
      rw [← same]
      rcases (identified_iff.mp is).2 with loaded | fits
      · obtain ⟨d, md, _, rfl⟩ := start.identity loaded
        exact staging.notices d (image_packet md) (by
          change kindOf d.kind = _ at kind
          cases raw : d.kind <;> simp_all [kindOf])
      · exact made u fits kind
  obtain ⟨h', inS, k, g', r, w, at', stage, role, same⟩ := noticed
  obtain ⟨i, at₁⟩ := List.mem_iff_getElem?.mp inside
  obtain rfl : g' = g := HostArm.OneSender.single p.single h' inS g' (List.mem_of_getElem? at') h (List.mem_of_getElem? here) g inside same
  -- The flow starts at this host.
  obtain ⟨n, own, rfl⟩ := List.mem_map.mp (show m ∈ l.im.nodes.val.map descriptor from mem)
  have isHost : n.kind = .Host := by
    cases is : n.kind with
    | Host => rfl
    | Switch => simp [descriptor, EventProof.role, is] at host
  obtain ⟨f', mf, id, source⟩ := p.placed n own isHost h here g' inside
  obtain ⟨mf', label⟩ := Wiring.flow_known found
  have mf' : f ∈ l.im.flows.val := by rwa [slice_val] at mf'
  obtain rfl : f' = f := List.inj_on_of_nodup_map p.flows mf mf' (congrArg UScalar.val (id.trans label.symm))
  -- The validator found one channel for this pair of hosts, and the source keeps its delay.
  have marked := staging.marks h' inS at' stage role constant f' mf id
  obtain ⟨j, d, joins, at₂, delay⟩ := staging.lane h' inS at' stage role constant f' mf id
  obtain ⟨nf, mn, eq⟩ : ∃ nf ∈ l.setting.image.notifyFlows, (nf.flow, nf.source, nf.target) = (f'.id.val, f'.source.val, f'.target.val) := by
    refine List.mem_map.mp ?_
    rw [t.channels.notifies.decoded, tabled.flows]
    exact List.mem_map_of_mem (f := fun f : image.FlowDescriptor => (f.id.val, f.source.val, f.target.val))
      (List.mem_filter.mpr ⟨by rw [slice_val]; exact mf, marked⟩)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨_, ⟨peer, declared, label, _⟩, ends, ⟨a, b⟩, first, second, i', lane, _, lone⟩ := facts.notifies.2 nf mn
  obtain rfl : a = f'.source := UScalar.eq_of_val_eq (first.trans eq.2.1)
  obtain rfl : b = f'.target := UScalar.eq_of_val_eq (second.trans eq.2.2)
  have links : t.links.val = l.im.links.val := by
    rw [show t.links = l.im.links.deref from tabled.links, slice_val]
  obtain rfl : j = i' := lone j (by rw [links, channels, slice_val]; exact joins)
  have at₃ : t.channels.channels.val[j]? = some d := by rw [channels, slice_val]; exact at₂
  obtain ⟨d', _, atd, _, _, from', to', pair⟩ := joins
  obtain rfl := Option.some.inj (atd.symm.trans at₂)
  simp only [Prod.mk.injEq] at pair
  have apart : f'.source ≠ f'.target := fun same => ends (eq.2.1.trans ((congrArg UScalar.val same).trans eq.2.2.symm))
  have next := Wiring.notice (image := l.setting.image) (net := l.im) (via := HostArm.pathsOf l.setting.values.chosen)
    (by simpa [slice_val] using p.flows) (by simpa [slice_val] using mf) (flow.trans (congrArg UScalar.val id.symm)) kind apart
  refine ⟨fun same => apart (UScalar.eq_of_val_eq ((congrArg UScalar.val source).trans same.symm)), ⟨peer, declared, (label.trans eq.2.2).symm⟩, ?_,
    channelAt t.channels.control t.channels.notify j d', ?_, ?_⟩
  · obtain ⟨before, after, is⟩ := next
    change _ ∈ Wiring.courseOf l.setting.image l.im (HostArm.pathsOf l.setting.values.chosen) q
    rw [is]; simp
  · rw [← facts.decoded, List.mem_mapIdx]
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp at₃
    exact ⟨j, low, by rw [is]⟩
  · have way := facts.notified ids lane
    refine ⟨congrArg UScalar.val (pair.1.trans source), congrArg UScalar.val pair.2, ?_, ?_, congrArg UScalar.val delay⟩
    · obtain ⟨arrival, _⟩ := facts.every j d' at₃
      simp [channelAt, TimeProof.serviceChannel, arrival, EventProof.kind]
    · simp [channelAt, way]

end DispatchProof.Start
