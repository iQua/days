import Proof.Accept.Transports

/-! # The premises of `whole_run` about one compiled image, together

`all_premises` proves them for the image `compiled` of the open namespace and joins them in one theorem. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring
open HostArm (kindOf)

/-- `is_notify_flow`: the flow has a lane of its own. -/
def marked (im : Image) (f : image.FlowDescriptor) : Bool := (senderOf im f.id).any notifies

/-- What the validator checks of one sender with a stage. -/
def Staged (im : Image) (p : image.FlowGeneratorState × Option image.CollectiveStage) : Prop := ∀ r, p.2 = some r →
  match r.role with
  | .Compute w => validate.senders.compute_timer p.1 w.duration_ns = ok true
  | .Collective _ => ∀ c, p.1.kind = .Constant c → ∀ f ∈ im.flows.val, f.id = p.1.flow → marked im f = true ∧
      ∃ lane ∈ im.channels.val.zipIdx, ∃ l, im.links.val[lane.1.link.val]? = some l ∧ l.id = lane.1.link ∧
        lane.1.source = l.source ∧ lane.1.target = l.target ∧ (lane.1.source, lane.1.target) = (f.source, f.target) ∧
        lane.1.min_delay_ns = c.first_departure_ns

theorem staging_of {im : Image} (each : ∀ h ∈ im.host_states.val, ∀ p ∈ h.generators.val.zip h.stages.val, Staged im p)
    (notices : ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → ∃ h ∈ im.host_states.val,
      ∃ p ∈ h.generators.val.zip h.stages.val, ∃ r w, p.2 = some r ∧ r.role = .Collective w ∧ p.1.flow = q.flow) :
    Staging im (marked im) where
  computes h mh _ _ _ _ g s role := by
    have := each h mh _ (paired g s) _ rfl
    simpa [role] using this
  marks h mh _ _ _ _ _ g s role kind f mf id := by
    have := each h mh _ (paired g s) _ rfl
    simp only [role] at this
    exact (this _ kind f mf id).1
  lane h mh _ _ _ _ _ g s role kind f mf id := by
    have := each h mh _ (paired g s) _ rfl
    simp only [role] at this
    obtain ⟨_, ⟨d, i⟩, mem, l, link, own, source, target, ends, least⟩ := this _ kind f mf id
    have there := List.mem_zipIdx_iff_getElem?.mp mem
    exact ⟨i, d, ⟨d, l, there, link, own, source, target, ends⟩, there, least⟩
  notices q mq kind := by
    obtain ⟨h, mh, p, mp, r, w, stage, role, flow⟩ := notices q mq kind
    obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mp
    obtain ⟨g, s⟩ := List.getElem?_zip_eq_some.mp there
    exact ⟨h, mh, k, p.1, r, w, g, by rw [s, stage], role, flow⟩

set_option hygiene false in
/-- The checks of the stages. -/
macro "staging_premise" : command => `(
theorem staging : Staging compiled (marked compiled) := by
  apply staging_of
  · intro h mh
    revert h
    pairs
    look [Staged, marked, senderOf, staged, notifies]
    repeat' with_reducible apply And.intro
    all_goals first | (compute; done) | (compute; split <;> first | (simp; done) | exact absurd rfl ‹_›)
  · pairs
    look [])

set_option hygiene false in
/-- All premises in one theorem. The term says whether the image runs HPCC. -/
macro "all_premises" hpcc:term:max : command => `(
theorem approved : Approved $hpcc false compiled where
  flowIds := flow_ids
  packetIds := packet_ids
  nodeIds := node_ids
  linkIds := link_ids
  scan := scanned
  routed := routed
  homed := homed
  carried := carried
  one := one_queue
  owners := owners
  services := services
  places := ⟨_, _, never _, never _, (), (), places, fun _ _ _ _ => by simp [never]⟩
  stands := by rw [imagePath_off (im := compiled) rfl]; exact stands
  lanes := lanes
  sends := sends
  claims := claims
  tables := tables
  made := made
  fit := fit
  sequenced := sequenced
  asked := asked
  heard := heard
  unreleased := unreleased
  issued := issued
  marks := marking
  few := few
  slots := slots
  tokens := tokens
  named := named
  reserved := reserved
  bound := bound
  paced := paced
  ranked := ranked
  flag := flag
  separate := separate
  moded := rfl
  spraying := .off rfl
  alone _ := rfl
  ticks := ticks
  apart := by first | (simp; done) | look []
theorem image_premises : Approved $hpcc false compiled ∧ Watching compiled (monitored compiled) ∧
    Staging compiled (marked compiled) ∧ ∃ (T : Type) (n : Wiring.Notebook T) (notes : T), Wiring.Walks n notes compiled :=
  ⟨approved, watching, staging, _, notebook, channelled compiled, walks⟩)

end DispatchProof.Accept
