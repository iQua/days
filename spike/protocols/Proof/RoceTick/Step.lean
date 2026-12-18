import Proof.RoceTick.Aligned

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

private theorem available_before {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (line : Nat)
    (arrival : Arrives d s a k) (h : Faithful (params d s a k) a.g a.r false o)
    (prev : Prior d p a) :
    let w := projected d s a k o line
    ∃ f, continuity p w f ∧ f.controller = none ∧ available w f a.rate f.rateBps := by
  have slot : ((projected d s a k o line).nodeId, (projected d s a k o line).flowId) =
      a.slot d := rfl
  have ready := (prev.ready arrival).2
  cases prev with
  | fresh none init =>
    have earned : (projected d s a k o line).rateBps = some a.rate :=
      first_priced _ _ _ _ _ _ _ ready h init.2
    refine ⟨initialFlow (projected d s a k o line), ?_, rfl, ?_⟩
    · rw [continuity, slot, none]
      exact ⟨rfl, a.rate, earned, init.2⟩
    · simp [initialFlow, earned, available]
  | @known f some good =>
    refine ⟨f, ?_, good.controller, ?_⟩
    · rw [continuity, slot, some]
      exact ⟨rfl, good.config, good.dataClass, good.state⟩
    · rw [good.known]; rfl

theorem Aligned.follows {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (align : Aligned d s p) (line : Nat)
    (arrival : Arrives d s a k) (h : Faithful (params d s a k) a.g a.r false o) :
    ∃ f, f.controller = none ∧ Follows p f (projected d s a k o line) a.rate := by
  have prev := align.prior arrival
  have steady := (prev.ready arrival).1
  obtain ⟨f, cont, none, known⟩ := available_before line arrival h prev
  refine ⟨f, none, cont, arrival.pending, ?_, known, ?_, fun _ => steady.rate,
    arrival.room, align.order line h⟩
  · simp [Quiet, none]
  · rw [none]
    exact steady.due

theorem next_rate {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (h : Faithful (params d s a k) a.g a.r false o) :
    (advance a o).rate = a.rate := by
  simp only [Pair.rate, advance, h.scheduled.controller]
  match reason a.g a.r false with | none | some .ClassPaused | some .WindowBlocked => rfl

theorem Aligned.updated {d : Network} {s : World} {a : Pair} {k : event.EventKey}
    {o : Output} {p q : SenderTrack} {f : FlowTrack} (align : Aligned d s p) (line : Nat)
    (arrival : Arrives d s a k) (h : Faithful (params d s a k) a.g a.r false o)
    (count : 0 < d.count.val)
    (saved : Saved p (projected d s a k o line) f a.rate none q) :
    Aligned d (write d s a o) q := by
  refine ⟨?_, ?_, saved.expectation.trans align.idle, saved.paused.trans align.quiet,
    saved.stop.trans align.given⟩
  · intro key
    have slot : ((projected d s a k o line).nodeId, (projected d s a k o line).flowId) =
        a.slot d := rfl
    simp only [lookup_write, saved.flows, slot, Std.HashMap.get?_insert, beq_iff_eq]
    split
    · obtain ⟨steady, ready⟩ := (align.prior arrival).ready arrival
      refine ⟨steady_next _ _ _ _ steady ready h, ?_, rfl, rfl, congrArg some (next_rate h).symm,
        rfl, record_floor _ _ _ _ _ _ _ _ ready h (steady.unparked ready.armed)⟩
      change a.config = senderConfig o.landing.r
      rw [h.scheduled.config]
      match reason a.g a.r false with | none | some .ClassPaused | some .WindowBlocked => rfl
    · exact align.flow key
  · intro n last mem
    rw [saved.payload] at mem
    exact align.cursor line h count n last mem

theorem unpaused_warrant {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (line : Nat) (h : Faithful (params d s a k) a.g a.r false o)
    (quiet : p.hostPausedLinks = ∅) :
    checkWarrant p (projected d s a k o line) = .ok p := by
  have clear : (projected d s a k o line).classPaused = false := by
    simp only [projected, row, h.reasonEq]
    exact (policy_window false _ _ _).1
  have tag : (projected d s a k o line).kind = .tick := rfl
  simp [checkWarrant, tag, clear, quiet, requireAt]
  rfl

end RoceTickProof
