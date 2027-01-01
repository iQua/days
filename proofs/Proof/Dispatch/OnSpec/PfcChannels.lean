import Proof.Dispatch.AdaptivePublish
import Proof.Dispatch.SwitchPauseArm

/-! # Physical reverse lanes of an adaptive switch

Two ports that monitor the same incoming link use the same channel.
The controlled link fixes its target, and uniqueness of channel routes
then fixes both the reverse cable and the delay. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model
open PfcControl.Threshold SwitchReady

variable {S : StateFamily} {im : SimulationImage S} {owner link : Nat}

def lane (im : SimulationImage S) (owner link : Nat) : Lane :=
  let route := im.channels.find? fun c => c.lane == .pfc link && c.source == owner
  (route.bind fun c =>
    (im.links.find? fun l => l.id == c.link).map fun l => ⟨l, c.target⟩).getD
    ⟨⟨0, 0, 0, 0, 0⟩, 0⟩

private theorem cable (static : StaticImageWellFormed im)
    {c : RemoteChannel} (mem : c ∈ im.channels) (kind : c.lane = .pfc link) :
    (∃ l ∈ im.links, l.id = c.link ∧ c.minDelayNs = linkDelayNs l 64) ∧
    (∃ l ∈ im.links, l.id = link ∧ l.source = c.target) := by
  have directed : ChannelsReferenceDirectedLinks im := static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨l, ml, id, valid, _⟩ := directed c mem
  simp only [ChannelLinkValid, kind] at valid
  obtain ⟨_, _, _, delay, f, mf, ix, src, _⟩ := valid
  exact ⟨⟨l, ml, id, delay⟩, f, mf, ix, src⟩

private theorem find_one {α : Type} {xs : List α} {a : α} {p : α → Bool}
    (mem : a ∈ xs) (yes : p a) (one : ∀ b ∈ xs, p b → b = a) : xs.find? p = some a := by
  cases found : xs.find? p with
  | none => exact (List.find?_eq_none.mp found a mem yes).elim
  | some b => exact congrArg some (one b (List.mem_of_find?_eq_some found) (List.find?_some found))

theorem on_lane (static : StaticImageWellFormed im) {c : RemoteChannel}
    (mem : c ∈ im.channels) (kind : c.lane = .pfc link) (src : c.source = owner) :
    c.target = (lane im owner link).target ∧
    c.minDelayNs = linkDelayNs (lane im owner link).reverse 64 := by
  have ids : UniqueLinkIds im := static.2.2.2.2.2.1
  have routes : UniqueChannelRoutes im := static.2.2.2.2.2.2.1
  obtain ⟨⟨l, ml, id, delay⟩, f, mf, ix, target⟩ := cable static mem kind
  have route : (im.channels.find? fun d => d.lane == .pfc link && d.source == owner) = some c := by
    apply find_one mem (by simp [kind, src])
    intro d md match'
    simp only [Bool.and_eq_true, beq_iff_eq] at match'
    obtain ⟨g, mg, idx, dst⟩ := (cable static md match'.1).2
    cases List.inj_on_of_nodup_map ids mg mf (idx.trans ix.symm)
    apply List.inj_on_of_nodup_map routes.2.1 md mem
    simp [kind, src, match'.1, match'.2, ← dst, ← target]
  have back : (im.links.find? fun x => x.id == c.link) = some l := by
    apply find_one ml (by simp [id])
    exact fun x mx hit => List.inj_on_of_nodup_map ids mx ml ((beq_iff_eq.mp hit).trans id.symm)
  simp only [lane, route, Option.bind_some, back, Option.map_some, Option.getD_some]
  exact ⟨trivial, delay⟩

theorem routed {im : SimulationImage (family (SwitchArm.Role SwitchReady.H))}
    {net : image.SimulationImage} {site : AdaptivePfcSpec.Site} {f : scalar.PfcFramePlan}
    (static : StaticImageWellFormed im) (read : site.lane = lane im owner)
    (path : Reaches im net owner f.channel_index f.header.controlled_link) :
    RoutedPlan net site f := by
  obtain ⟨c, _, at', _, _, src, _, _, _, mem⟩ := path
  rw [RoutedPlan, read]
  exact ⟨c, at', on_lane (owner := owner) (link := f.header.controlled_link.val) static mem rfl src⟩

end DispatchProof.OnSpec.Adaptive.Pause
