import Proof.Pfc.CheckedHost

/-! Preservation of the PFC inventory across the receiving role.
Generator validation rules out an active, incomplete sender with work
left and no tick, no window park, no pause, and no stop. An incoming
PAUSE may inhibit the next tick. Only a tick can park a new pair. -/

namespace PfcControl.Host

open Aeneas Aeneas.Std RustTime RustTime.image RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics
open EventProof (Children)

variable {classes : FlowId → Option U8} {stages : Slice (Option CollectiveStage)}
  {initial final : Table} {before after : Pfc.PauseMask} {i c d : Nat}

/-- Sender conditions checked by `validate_roce_generator` on a PFC
host, where the only link-layer reason for blocking is a pause. -/
structure SenderGates (s : Table) (stages : Slice (Option CollectiveStage))
    (classes : FlowId → Option U8) (mask : Pfc.PauseMask) : Prop where
  check : ∀ i g r p, s.val[i]? = some g → g.kind = .Roce r → classes g.flow = some p →
    (g.next_emission.status = .Finished ↔ r.snd_una = r.pacer.total_bytes) ∧
    (r.pacer_armed = false → g.next_emission.status ≠ .Scheduled) ∧
    (r.pacer_armed = false → g.next_emission.status = .Blocked →
      r.next_psn.val < r.pacer.total_bytes.val → activeAt stages i →
      r.window_parked = false → Pfc.eligible mask p.val = false)

private theorem original (gates : SenderGates initial stages classes before)
    (same : final.val[i]? = initial.val[i]?)
    (selected : Selected final stages classes after c i) :
    Selected initial stages classes before c i := by
  obtain ⟨g, r, p, atPos, kind, priority, rfl, mem⟩ := selected
  rw [same] at atPos
  have ⟨done, tick, blocked⟩ := gates.check _ _ _ _ atPos kind priority
  rw [member_iff] at mem
  obtain ⟨active, _, off, window, live, pending, unfinished⟩ := mem
  have scheduled := tick off
  have incomplete : g.next_emission.status ≠ .Finished := by
    intro complete
    rw [done.mp complete] at unfinished
    exact Nat.lt_irrefl _ unfinished
  have status : g.next_emission.status = .Blocked := by
    cases h : g.next_emission.status <;> simp_all [Grid.status]
  have paused := blocked off status pending active window
  exact ⟨g, r, p, atPos, kind, priority, rfl,
    (member_iff _ _ _ _ _).mpr ⟨active, by simp [paused], off, window, live, pending, unfinished⟩⟩

theorem Applied.flow {parent : Event} {s es rows t} (done : Applied parent s es rows t)
    (i : Nat) : t[i]?.map FlowGeneratorState.flow = s[i]?.map FlowGeneratorState.flow := by
  induction done with
  | nil => rfl
  | @cons s e g t rows es rest final entry write tail ih =>
    rw [ih]
    by_cases pos : e.pair.position = i
    · subst i
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fields, _⟩ := write
      have valid := (List.getElem?_eq_some_iff.mp entry).choose
      simp only [List.getElem?_set_self valid, entry, Option.map_some, Option.some.injEq]
      rw [fields]
    · rw [List.getElem?_set_ne pos]

variable {p : Port} {f : Frame} {stop : Nat} {qs : List Pair}
  {parent : Event} {seq : U64} {children out : Children}
  {actual : pfc.resume.HostStep} {table last : Generators}

private theorem changed (h : Output parent p f stop qs table seq children actual last out)
    (complete : ∀ c i, (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
      Selected table.items stages classes p.mask c i)
    (diff : last.items.val[i]? ≠ table.items.val[i]?) :
    released p f ∧ Selected table.items stages classes p.mask f.header.priority i := by
  obtain ⟨_, applied, _⟩ := h.result
  by_contra no
  apply diff
  apply applied.untouched
  intro e he eq
  have mem := (List.takeWhile_prefix _).subset he
  obtain ⟨q, pick, rfl⟩ := List.mem_map.mp mem
  simp only [affected, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at pick
  exact no ⟨pick.2.1, (complete _ _).mp ⟨q, pick.1, pick.2.2, eq.symm⟩⟩

private theorem same_class
    (flow : final.val[i]?.map FlowGeneratorState.flow = initial.val[i]?.map FlowGeneratorState.flow)
    (old : Selected initial stages classes before c i)
    (new : Selected final stages classes after d i) : c = d := by
  obtain ⟨g, _, p, hg, _, hp, rfl, _⟩ := old
  obtain ⟨t, _, q, ht, _, hq, rfl, _⟩ := new
  simp only [hg, ht, Option.map_some, Option.some.injEq] at flow
  rw [flow, hp, Option.some.injEq] at hq
  exact congrArg UScalar.val hq

private theorem stayed (old : Selected initial stages classes p.mask c i)
    (kept : ¬(released p f ∧ c = f.header.priority)) :
    Pfc.eligible (f.maskAfter p.mask) c = false := by
  obtain ⟨g, r, d, _, _, _, rfl, mem⟩ := old
  have paused := ((member_iff _ _ _ _ _).mp mem).2.1
  by_cases target : d.val = f.header.priority
  · rw [target] at paused ⊢
    simpa [target, released, paused] using kept
  · have other : (f.maskAfter p.mask).getD d.val [] = p.mask.getD d.val [] :=
      step_other_priority .switch p f target
    simpa [Pfc.eligible, other] using paused

/-- The physical clear removes exactly the entries absent from a fresh
inventory on the resulting table. This also covers duplicate frames,
a partial grid restart and exhausted origin numbers. -/
theorem Output.inventory (h : Output parent p f stop qs table seq children actual last out)
    (complete : ∀ c i, (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
      Selected table.items stages classes p.mask c i)
    (gates : SenderGates table.items stages classes p.mask) (c i : Nat) :
    Selected last.items stages classes (f.maskAfter p.mask) c i ↔
      Selected table.items stages classes p.mask c i ∧
        ¬(actual.drained ∧ c = f.header.priority) := by
  rw [h.drained]
  constructor
  · intro new
    have keep : ¬(released p f ∧ c = f.header.priority) := by
      rintro ⟨edge, rfl⟩
      obtain ⟨_, _, _, _, _, _, _, mem⟩ := new
      have pause := ((member_iff _ _ _ _ _).mp mem).2.1
      simp only [released, Bool.and_eq_true] at edge
      simp [edge.2] at pause
    refine ⟨original gates ?_ new, keep⟩
    by_contra diff
    have ⟨edge, old⟩ := changed h complete diff
    obtain ⟨_, applied, _⟩ := h.result
    exact keep ⟨edge, (same_class (applied.flow i) old new).symm⟩
  · rintro ⟨old, keep⟩
    have same : last.items.val[i]? = table.items.val[i]? := by
      by_contra diff
      have ⟨edge, former⟩ := changed h complete diff
      exact keep ⟨edge, same_class rfl old former⟩
    have pause := stayed old keep
    obtain ⟨g, r, d, slot, kind, priority, eq, mem⟩ := old
    refine ⟨g, r, d, same.trans slot, kind, priority, eq, ?_⟩
    rw [member_iff] at mem ⊢
    exact ⟨mem.1, by simp [pause], mem.2.2⟩

end PfcControl.Host
