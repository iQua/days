import Proof.Wfq.Complete

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open LeanGuard.Days

/-- The scheduler parser's shape and weight requirements. -/
structure Configured (s : WfqSchedulerState) : Prop where
  nonempty : 0 < s.weights.val.length
  positive : ∀ w ∈ s.weights.val, 0 < w.val
  finish : s.finish_times.val.length = s.weights.val.length
  active : s.active_packets.val.length = s.weights.val.length

structure Related (s : WfqSchedulerState) (ts : Table) : Prop where
  unsigned : Unsigned s
  unique : Unique s.packet_finish_times
  tags : SameTags s.packet_finish_times ts

theorem ready_iff (s : WfqSchedulerState) (p : PacketDescriptor) (configured : Configured s) :
    Ready s p ↔ 0 < count s p := by
  refine ⟨Ready.occupied, fun busy => ⟨configured.finish, configured.active, ?_, busy⟩⟩
  obtain ⟨k, _, bound, eq⟩ := class_exists s p configured.nonempty
  simp only [weight, weights, ← eq, read_word s.weights k bound]
  exact configured.positive _ (List.getElem_mem _)

theorem completed_unsigned (s out : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64)
    (valid : Unsigned s) (clock : clockState out = completedClock s p time rate)
    (tags : out.packet_finish_times = erased p.id.val s.packet_finish_times) :
    Unsigned out := by
  have keep : ∀ x ∈ out.packet_finish_times, Representable x.2 := by
    rw [tags]
    intro x hx
    exact valid.2.2 _ (List.mem_filter.mp hx).1
  simp only [clockState, completedClock] at clock
  split at clock
  · obtain ⟨v, _, finishes, _⟩ := Semantics.Wfq.State.mk.inj clock
    unfold Unsigned
    rw [v, finishes]
    have zero : Representable 0 := ⟨0,1,by decide,by simp⟩
    refine ⟨zero, ?_, keep⟩
    intro f hf
    rcases mem_written _ _ _ _ hf with rfl | old
    · exact zero
    · exact valid.2.1 f old
  · obtain ⟨v, _, finishes, _⟩ := Semantics.Wfq.State.mk.inj clock
    unfold Unsigned
    rw [v, finishes]
    exact ⟨(advance_unsigned s time rate valid).1, valid.2.1, keep⟩

theorem configured_after (s out : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64)
    (cfg : Configured s) (ws : out.weights = s.weights)
    (clock : clockState out = completedClock s p time rate) : Configured out := by
  have lengths : out.finish_times.val.length = s.finish_times.val.length ∧
      out.active_packets.val.length = s.active_packets.val.length := by
    simp only [clockState, completedClock] at clock
    split at clock <;>
      obtain ⟨_, _, finishes, counts⟩ := Semantics.Wfq.State.mk.inj clock <;>
      have h := congrArg List.length counts <;>
      simp only [remainingCounts, clockState, List.length_set, List.length_map] at h <;>
      simp [finishes, h]
  exact ⟨by rw [ws]; exact cfg.nonempty, by rw [ws]; exact cfg.positive,
    by rw [lengths.1, ws, cfg.finish], by rw [lengths.2, ws, cfg.active]⟩

/-- Successful refinement of the entire scheduler state, including every
    packet-tag lookup. Only the departing packet's class must be positive. -/
theorem complete_refines (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (line : Nat) (ts : Table) (same : Related s ts)
    (ready : Ready s p) (monotone : s.last_updated_ns.val ≤ time.val)
    (progress : Progress s time rate) (found : ts.get? p.id.val ≠ none) :
    ∃ out, wfq_complete s p time rate node = ok (.Ok (), out) ∧
      (scheduler s ts).complete line rate.val time.val (packet p) =
        .ok (scheduler out (ts.erase p.id.val)) ∧
      Related out (ts.erase p.id.val) ∧ (Configured s → Configured out) := by
  have hit : readTag p.id.val s.packet_finish_times ≠ none := by rwa [same.tags]
  obtain ⟨out, run, ws, clock, tags⟩ :=
    complete_success s p time rate node ready monotone progress same.unique hit
  refine ⟨out, run, ?_, ⟨completed_unsigned s out p time rate same.unsigned clock tags, ?_, ?_⟩,
    fun cfg => configured_after s out p time rate cfg ws clock⟩
  · rw [scheduler_complete s p time rate line ts monotone ready.occupied]
    simp only [scheduler, clock, weights, ws]
  · rw [tags]
    exact unique_erased _ _ same.unique
  · rw [tags]
    exact same_erased _ _ _ same.tags

/-- Under a well-formed configuration both sides reject the same events.
    On a physically possible completion the departed packet has a tag.
    Scheduler.State.complete drops that tag without checking membership. -/
theorem complete_equivalence (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (line : Nat) (ts : Table)
    (same : Related s ts) (cfg : Configured s)
    (present : s.last_updated_ns.val ≤ time.val → 0 < count s p → ts.get? p.id.val ≠ none) :
    let model := (scheduler s ts).complete line rate.val time.val (packet p)
    let run := wfq_complete s p time rate node
    (∃ out, run = ok (.Ok (), out) ∧ model = .ok (scheduler out (ts.erase p.id.val)) ∧
      Related out (ts.erase p.id.val) ∧ Configured out) ∨
    (∃ error msg, run = ok (.Err error, s) ∧ model = .error msg) := by
  dsimp only
  by_cases busy : 0 < count s p
  · have ready := (ready_iff s p cfg).mpr busy
    rcases lt_or_ge time.val s.last_updated_ns.val with early | monotone
    · exact .inr ⟨_, _, complete_backwards s p time rate node ready early,
        scheduler_early s p time rate line ts early⟩
    · obtain ⟨out, run, model, rel, valid⟩ :=
        complete_refines s p time rate node line ts same ready monotone
          (positive_weights_progress s time rate cfg.positive) (present monotone busy)
      exact .inl ⟨out, run, model, rel, valid cfg⟩
  · have invalid := invalid_state s p time rate node (mt (ready_iff s p cfg).mp busy)
    right
    rcases lt_or_ge time.val s.last_updated_ns.val with early | monotone
    · exact ⟨_, _, invalid, scheduler_early s p time rate line ts early⟩
    · exact ⟨_, _, invalid, scheduler_empty s p time rate line ts monotone (by omega)⟩

end WfqProof
