import Proof.Dispatch.OnSpec.AttemptClaims
import Proof.Dispatch.OnSpec.FalconOtherTimeout

/-! # What a mixed host knows about its timers -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}


open FelProof SwitchArm Assembly
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m : MachineState Rows} {x : Rust} {n : NodeDescriptor} {net : image.SimulationImage}
  {model : SimulationImage Rows} {node : event.NodeId} {id slot : Nat}
  {input : RoleState Rows .host} {f' : event.FlowId}

/-- An old TCP attempt with no packet in the cut is still absent.
    This also applies to the sender immediately after a card departure. -/
def Clean (net : image.SimulationImage) (input : RoleState Rows .host) : Prop :=
  ∀ {p}, Missing net p → p.val ∉ input.wireCopies ∧
    p.val ∉ (Start.sentAt input).map (fun segment => segment.packet.id)

theorem Basis.clean (B : Basis run) (sync : Synced run.image run.shape x m)
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes) :
    Clean run.net (m.localState ⟨id, .host, slot⟩) := by
  intro p miss
  obtain ⟨arena, _, _, _, inv⟩ := sync
  have during : run.During x m := inv.2.2.2.2.2.2.2
  obtain ⟨_, gone, absent, off⟩ := B.vacant during miss
  constructor
  · intro on
    rcases List.mem_append.mp on with wait | held
    · obtain ⟨c, read⟩ := Option.ne_none_iff_exists'.mp (during.rests.waits _ mem _ wait)
      exact run.facts.present read gone
    · exact off _ mem held
  · intro on
    have here := arena _ mem
    change ((hosts run.values.sent x).map _)[slot]? = _ at here
    obtain ⟨r, at', eq⟩ := List.mem_map.mp (List.mem_of_getElem? here)
    obtain ⟨i, h, _, rfl⟩ := List.mem_mapIdx.mp at'
    rw [← eq] at on
    obtain ⟨seg, inside, named⟩ := List.mem_map.mp on
    obtain ⟨e, me, inside⟩ := List.mem_flatMap.mp (show seg ∈ List.flatMap _ _ from inside)
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp inside
    exact absent ⟨e, (List.mem_filter.mp (List.mem_reverse.mp me)).1, d, List.mem_reverse.mp md, named⟩

structure Named (model : SimulationImage Rows) (net : image.SimulationImage) (id : Nat)
    (gs : List image.FlowGeneratorState) : Prop where
  single : (gs.map (·.flow)).Nodup
  pins : ∀ {g}, g ∈ gs → ∀ {p}, tokenIn (fixedOf g) = some p → Pin model id g.flow p
  owns : Own model net gs
  active : ∀ {g}, g ∈ gs → ∀ {t : image.TcpGenerator}, g.kind = .Tcp t →
    ∀ {e}, t.active_timer = some e → g.next_emission.status ≠ .Scheduled

theorem Basis.named (B : Basis run) (one : OneSender run.net)
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes) {k : HostArm.Kept}
    (now : OccursAt run.net slot k) (own : Own run.image run.net k.state.generators.val) :
    Named run.image run.net id k.state.generators.val where
  single := by
    refine List.pairwise_iff_getElem.mpr fun i j mi mj lt eq => ?_
    simp only [List.length_map] at mi mj
    simp only [List.getElem_map] at eq
    exact Nat.ne_of_lt lt (now.single one (List.getElem?_eq_getElem mi) (List.getElem?_eq_getElem mj) eq)
  pins := by
    intro g inside p token
    obtain ⟨s, first⟩ := now.host
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨g₀, was, same⟩ := now.fixed_at first at'
    have pin := B.pins mem first (List.mem_of_getElem? was) (p := p) (by rw [same]; exact token)
    rwa [show g.flow = g₀.flow from (congrArg Prod.fst same).symm]
  owns := own
  active := fun {_} inside {_} kind {_} on => ((Falcon.issued now.occurs _ inside _ kind).2.2 _ on).1

/-- A Falcon frame changes no TCP sender. -/
theorem Named.frame (N : Named model net id gs) (fixed : hs.map fixedOf = gs.map fixedOf)
    (tcp : ∀ g ∈ hs, ∀ t, g.kind = .Tcp t → g ∈ gs) : Named model net id hs where
  single := by
    have eq := congrArg (List.map Prod.fst) fixed
    simp only [List.map_map, Function.comp_def, fixedOf] at eq
    rw [eq]; exact N.single
  pins := by
    intro g inside p token
    have was : fixedOf g ∈ gs.map fixedOf := fixed ▸ List.mem_map_of_mem inside
    obtain ⟨g₀, mem, eq⟩ := List.mem_map.mp was
    rw [show g.flow = g₀.flow from (congrArg Prod.fst eq).symm]
    exact N.pins mem (eq ▸ token)
  owns := by
    rintro f p ⟨g, mem, rfl, t, kind, rest⟩
    exact N.owns ⟨g, tcp _ mem _ kind, rfl, t, kind, rest⟩
  active := fun {_} mem {_} kind {_} live => N.active (tcp _ mem _ kind) kind live

end DispatchProof.OnSpec.Attempts
