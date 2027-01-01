import Proof.Dispatch.LaunchView
import Proof.Dispatch.OnSpec.History
import Proof.Dispatch.OnSpec.StageWaits

/-! # From a service to its remote child

The receiving LP uses the content of the packet at the end of this call.
The transmitting LP decodes the same store entry, without the CE bit. The
only other possible difference is the remembered data header of a cut. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {f : Frame Rows}
  {e : DaysExecutor.Event} {p : image.PacketDescriptor}

theorem Crossing.carried (step : Crossing r s f t) (child : e ∈ f.result.children)
    (remote : e.kind = .remoteArrival) (carried : Carries r e p) :
    ∃ y entry, Synced r.image r.shape y t ∧ packets y e.payload = some entry ∧ entry.descriptor = p := by
  obtain ⟨y, sync⟩ := step.result
  have during : r.During y t := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨c, now, there, _⟩ := during.comes _ (step.child child) (.inl remote)
  obtain ⟨_, eq⟩ := carried
  obtain rfl := Option.some.inj (there.symm.trans eq)
  obtain ⟨entry, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets y e.payload).bind _ = some _ from now)
  split at is
  · cases is
  · cases is; exact ⟨_, entry, sync, stored, rfl⟩

theorem Crossing.identity (step : Crossing r s f t) (listed : Listed r.image r.values.identity)
    (child : e ∈ f.result.children) (remote : e.kind = .remoteArrival) (carried : Carries r e p) :
    (r.image.packetIdentity e.payload).flow = p.flow.val ∧
      (Carrying (r.image.packetIdentity e.payload).kind ↔ Carrying (kindOf p.kind)) := by
  obtain ⟨_, _, sync, stored, rfl⟩ := step.carried child remote carried
  exact identity_of listed sync.valid.2.2.2.2.2.2.2.2.2 stored

theorem Crossing.service_count (step : Crossing r s f t) :
    f.input.privateState.serving.length = f.input.committedService.length := by
  obtain ⟨x, sync⟩ := step.source
  have at' := sync.arena _ step.member
  change (((hostStorage r.values.sent).rows x f.node.kind).map (decode ((hostStorage r.values.sent).table x)))[f.node.stateSlot]? = _ at at'
  obtain ⟨row, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [step.input, ← eq]
  simp only [decode, List.length_map]

/-- The stamp and the words of the selected packet, at the point its link
    takes them. This works for a host turn as well as for either queue. -/
theorem Crossing.served_at (step : Crossing r s f t) (child : e ∈ f.result.children)
    (remote : e.kind = .remoteArrival) (carried : Carries r e p)
    {j : Nat} (busy : f.result.nextState.committedService[j]? = some e.payload)
    {time : Option Nat} {d : image.PacketDescriptor}
    (packet : f.result.nextState.privateState.serving[j]? = some (some (time, d))) :
    ∃ y, d = unmarked (transmitted y e.payload p) := by
  obtain ⟨y, entry, sync, stored, rfl⟩ := step.carried child remote carried
  have at' := sync.arena _ step.member
  change (((hostStorage r.values.sent).rows y f.node.kind).map (decode ((hostStorage r.values.sent).table y)))[f.node.stateSlot]? = _ at at'
  obtain ⟨row, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [step.here] at eq
  rw [← eq] at busy packet
  change row.committed[j]? = _ at busy
  change (row.committed.map _)[j]? = _ at packet
  rw [List.getElem?_map, busy, Option.map_some] at packet
  change some ((packets y e.payload).map (active y e.payload)) = _ at packet
  rw [stored] at packet
  exact ⟨y, congrArg Prod.snd (Option.some.inj (Option.some.inj packet)).symm⟩

theorem Crossing.served (step : Crossing r s f t) (child : e ∈ f.result.children)
    (remote : e.kind = .remoteArrival) (carried : Carries r e p)
    (busy : f.result.nextState.committedService = [e.payload])
    {time : Option Nat} {d : image.PacketDescriptor}
    (packet : f.result.nextState.privateState.serving = [some (time, d)]) :
    ∃ y, d = unmarked (transmitted y e.payload p) := by
  exact step.served_at child remote carried (j := 0) (by rw [busy]; rfl) (by rw [packet]; rfl)

/-- A source arrival of a flow owned by a generator can only be at the
    host of that generator. The course begins at the source in the image. -/
theorem Crossing.source_host {run : Setting H M A Y} {m u : MachineState Rows} {id slot : Nat}
    {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {source : NodeDescriptor} {s₀ : image.HostState} {g₀ : image.FlowGeneratorState} {place : Nat}
    {t : DispatchProof.Tables run.d run.image} {time d}
    (step : Crossing run m ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ u)
    (machine : Machine run) (listed : Listed run.image run.values.identity) (mapped : Mapped run t)
    (member : source ∈ run.image.nodes) (host : source.kind = .host)
    (first : run.net.host_states.val[source.stateSlot]? = some s₀) (at₀ : s₀.generators.val[place]? = some g₀)
    (arrival' : a.kind = .PacketArrival) (brought : run.brings a = some (time, d)) (named : d.flow = g₀.flow) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = source := by
  obtain ⟨x, sync⟩ := step.source
  have live : wire a mark ∈ m.pending := step.live
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  have arrival : (wire a mark).kind = .packetArrival := by change kind a.kind = _; rw [arrival']; rfl
  obtain ⟨_, e, there, stored, is⟩ := content_stored during live (.inr arrival)
  unfold Setting.brings at brought
  rw [there] at brought
  have flow : d.flow = e.descriptor.flow := by cases brought; rw [is]
  obtain ⟨data, head⟩ := (during.begins _ live).source arrival
  obtain ⟨fd, inside, eq, src⟩ := mapped.placed _ member host s₀ first g₀ (List.mem_of_getElem? at₀)
  have known := known_of during stored
  have kind : ((factsOf e.descriptor).original run.net).kind = .data := by
    have is := congrArg PacketIdentity.kind (listed.packet known)
    exact is.symm.trans data
  have path := mapped.head listed known kind inside
    ((eq.trans (named.symm.trans flow)).trans (Facts.original_flow run.net (factsOf e.descriptor)).symm)
  have target : source.id = id := src.symm.trans ((Option.some.inj (head.symm.trans path)).symm.trans step.owner)
  exact List.inj_on_of_nodup_map machine.ids step.member member target.symm

end DispatchProof.OnSpec
