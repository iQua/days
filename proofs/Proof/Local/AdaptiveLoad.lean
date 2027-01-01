import Proof.Local.SwitchState
import Proof.Dispatch.AdaptiveSamples

/-! # The load read by a switch worker

The dispatch proof identifies the physical link for every sample,
including the remembered port. At that link the service slot and the
queue counters belong to this worker. A cut at the next switch can
shorten the serial descriptor, but the charge is still the size sent. -/

namespace LocalProof.Adaptive

open Aeneas Aeneas.Std Result RustTime DispatchProof AdaptiveProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (bound same)
open StoreProof (StoreInv payloadOf storeView specOf)
open scalar.adaptive.TransitionState

variable {n : Node} {g l : State} {p : event.PayloadId} {link : event.LinkId}

/-- Two consequences of the counts of outstanding transmissions. -/
structure Service (g l : State) : Prop where
  busy : ∀ s, vec l.switch_states 0 = some s → ∀ q ∈ s.queues.val, ∀ id,
    q.in_service = some id → sent (packets l id.val) ≠ 0
  cut : ∀ k e, packets g k = some e → saved g.packets k ≠ 0#u32 →
    e.resident.transmitters = 1 ∧ ∃ h, e.descriptor.kind = .RoceTrimmed h

private theorem charge {x : State} {e : Entry} {b : U64} (inv : StoreInv payloadOf x.packets)
    (atId : packets x p.val = some e)
    (cut : saved x.packets p.val ≠ 0#u32 →
      e.resident.transmitters = 1 ∧ ∃ h, e.descriptor.kind = .RoceTrimmed h)
    (run : sent_bytes x (some link) p = ok (.Ok b)) :
    b = (uncut (saved x.packets p.val) e.descriptor).size_bytes := by
  unfold sent_bytes at run
  rw [StoreProof.store_get _ _ payloadOf StoreProof.reads _ inv p, ← StoreProof.storeView_eq, bind_ok] at run
  unfold packets specOf at atId
  cases found : storeView x.packets p.val with
  | none => simp [found] at atId
  | some v =>
    simp only [found, Option.map_some, Option.some.injEq] at atId
    subst e
    rw [found] at run
    by_cases bare : v.before_trim = 0#u32
    · simp only [bare, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
      cases same run
      rw [show saved x.packets p.val = 0#u32 by simp [saved, found, bare], uncut_zero]
      rfl
    have length : saved x.packets p.val = v.before_trim := by simp [saved, found]
    obtain ⟨one, h, trimmed⟩ := cut (length ▸ bare)
    have single : v.transmitters = 1#u64 := UScalar.eq_of_val_eq one
    simp only [bne_iff_ne.mpr bare, ↓reduceIte, lift, bind_ok, single] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    rw [length]
    simp [uncut, trimmed, bare]

private theorem wire (P : Part n g l) (W : Service g l) (busy : sent (packets l p.val) ≠ 0) :
    Agree (Both Eq) (sent_bytes g (some link) p) (sent_bytes l (some link) p) := by
  rintro _ _ left right _ _ rfl rfl
  cases here : packets l p.val with
  | none => rw [here] at busy; exact absurd rfl busy
  | some y =>
    obtain ⟨x, found, copy⟩ := (P.held _).copy y here
    rw [here] at busy
    obtain ⟨_, eq, _⟩ := copy.sends busy
    rw [charge P.store found (W.cut _ _ found) left,
      charge P.lstore here (fun h => absurd (P.bare _) h) right, P.bare, uncut_zero, eq]

/-- The serial read and the worker read name the same port, including
    a possible high-priority trim queue. -/
theorem load {f : spray.SprayFabric} {m : U32} (P : Part n g l) (W : Service g l)
    (cable : adaptive.uplink f n.state_slot m = ok (some link)) :
    Agree (Both Eq)
      (uplink_load g f ⟨n.state_slot, home n⟩ m n.id)
      (uplink_load l f ⟨n.state_slot, 0#usize⟩ m n.id) := by
  simp only [uplink_load, cable, bind_ok]
  refine Agree.call (index_agree P.switches) ?_
  rintro s _ ⟨rfl, here⟩
  apply Agree.both
  intro i _
  apply Agree.choice
  · intros; exact Agree.ret Both.left
  intro _
  apply Agree.both
  intro q queue
  apply Agree.both
  intro t _
  have bytes := slice_index_agree P.bytes
  cases active : q.in_service with
  | none => cases t <;> walk
  | some id =>
    have sameWire := wire (link := link) P W (W.busy s here q (List.mem_of_getElem? (vec_get queue)) id active)
    cases t <;> walk

end LocalProof.Adaptive
