import Proof.Accept.Rows
import Proof.Dispatch.Channel
import Proof.Accept.Readers

/-! # What the validator says about the stages with a constant source

`senders::compute_timer` checks the timer of a compute stage, and `senders::notice_timer` that of a stage notify, with the latency of a channel
that `channel::direct` accepts. `senders::notified` finds the sender of each stage notice. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start

variable {im : Image}

/-- The checks of one sender with a stage. `FlowIndex::notify_lane` gives the latency of a channel that joins the two hosts of the flow. -/
def Staged (im : Image) (p : image.FlowGeneratorState × Option image.CollectiveStage) : Prop := ∀ r, p.2 = some r →
  match r.role with
  | .Compute w => validate.senders.compute_timer p.1 w.duration_ns = ok true
  | .Collective w => ∀ c, p.1.kind = .Constant c → ∀ f ∈ im.flows.val, f.id = p.1.flow → ∃ lane ∈ im.channels.val,
      validate.channel.direct im.links.deref lane = ok true ∧ lane.source = f.source ∧ lane.target = f.target ∧
        validate.senders.notice_timer p.1 c (some lane.min_delay_ns) w.chunk_bytes = ok true

/-- **The checks of the timers of the stages and of the stage notices.** -/
structure Durations (im : Image) : Prop where
  senders : ∀ h ∈ im.host_states.val, ∀ p ∈ h.generators.val.zip h.stages.val, Staged im p
  notices : ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → ∃ h ∈ im.host_states.val,
    ∃ p ∈ h.generators.val.zip h.stages.val, p.1.flow = q.flow ∧ validate.senders.notified q p.1 p.2 = ok true

theorem notice_latency {g : image.FlowGeneratorState} {c : image.ConstantGenerator} {latency chunk : U64}
    (run : validate.senders.notice_timer g c (some latency) chunk = ok true) : latency = c.first_departure_ns := by
  by_contra other
  cases status : g.next_emission.status <;> simp [validate.senders.notice_timer, status, other] at run

theorem notified_role {q : Packet} {g : image.FlowGeneratorState} {o : Option image.CollectiveStage}
    (run : validate.senders.notified q g o = ok true) : ∃ r w, o = some r ∧ r.role = .Collective w := by
  unfold validate.senders.notified at run
  obtain ⟨b, notifies, run⟩ := Start.bound run
  cases b with
  | false => simp at run
  | true =>
    unfold validate.senders.notifies at notifies
    obtain ⟨source, _, notifies⟩ := Start.bound notifies
    cases o with
    | none => cases source <;> simp at notifies
    | some r =>
      cases role : r.role with
      | Compute => cases source <;> simp [role] at notifies
      | Collective w => exact ⟨r, w, rfl, role⟩

private theorem paired {h : image.HostState} {k : Nat} {g : image.FlowGeneratorState} {o : Option image.CollectiveStage}
    (at' : h.generators.val[k]? = some g) (stage : h.stages.val[k]? = some o) : (g, o) ∈ h.generators.val.zip h.stages.val :=
  List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨at', stage⟩)

/-- **The sender of a flow is the one that `generator_for_flow` finds.** -/
theorem sender_is (one : HostArm.OneSender im) {h : image.HostState} (mh : h ∈ im.host_states.val) {k : Nat} {g : image.FlowGeneratorState}
    (at' : h.generators.val[k]? = some g) : senderOf im g.flow = some (g, (h.stages.val[k]?).join) := by
  have inside {t : image.HostState} {m : Nat} {p : image.FlowGeneratorState × Option image.CollectiveStage} :
      (staged t)[m]? = some p ↔ ∃ g, t.generators.val[m]? = some g ∧ p = (g, (t.stages.val[m]?).join) := by
    simp [staged, List.getElem?_mapIdx, eq_comm]
  have mem : (g, (h.stages.val[k]?).join) ∈ im.host_states.val.flatMap staged :=
    List.mem_flatMap.mpr ⟨h, mh, List.mem_of_getElem? (inside.mpr ⟨g, at', rfl⟩)⟩
  cases found : senderOf im g.flow with
  | none => exact absurd (List.find?_eq_none.mp found _ mem) (by simp)
  | some p =>
    obtain ⟨t, mt, mp⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    obtain ⟨m, there⟩ := List.getElem?_of_mem mp
    obtain ⟨g', at₂, rfl⟩ := inside.mp there
    have flow : g'.flow = g.flow := by simpa using List.find?_some found
    obtain ⟨i, here⟩ := List.getElem?_of_mem mh
    obtain ⟨j, here₂⟩ := List.getElem?_of_mem mt
    obtain ⟨rfl, rfl⟩ := one here₂ here at₂ at' flow
    cases here.symm.trans here₂
    cases at'.symm.trans at₂
    rfl

/-- **The facts about the stages with a constant source** (`Staging`). -/
theorem Durations.staging (t : Durations im) (one : HostArm.OneSender im) : Staging im (marked im) where
  computes h mh _ _ _ _ g s role := by
    have := t.senders h mh _ (paired g s) _ rfl
    simpa only [role] using this
  marks h mh _ _ _ _ _ g s role kind f _ id := by
    simp [marked, id, sender_is one mh g, s, notifies, kind, role]
  lane h mh _ _ _ _ _ g s role kind f mf id := by
    have := t.senders h mh _ (paired g s) _ rfl
    simp only [role] at this
    obtain ⟨d, md, direct, source, target, timer⟩ := this _ kind f mf id
    obtain ⟨i, there⟩ := List.getElem?_of_mem md
    obtain ⟨l, link, own, ends⟩ := (DispatchProof.direct_iff direct).mp rfl
    exact ⟨i, d, ⟨d, l, there, by simpa [slice_val] using link, own, ends.1, ends.2, by rw [source, target]⟩, there, notice_latency timer⟩
  notices q mq kind := by
    obtain ⟨h, mh, p, mp, flow, run⟩ := t.notices q mq kind
    obtain ⟨r, w, stage, role⟩ := notified_role run
    obtain ⟨k, there⟩ := List.getElem?_of_mem mp
    obtain ⟨g, s⟩ := List.getElem?_zip_eq_some.mp there
    exact ⟨h, mh, k, p.1, r, w, g, by rw [s, stage], role, flow⟩

end DispatchProof.Accept
