import Proof.Adaptive.Service
import Proof.Adaptive.Uplink

/-! # Waiting classes, trimmed headers and the current transmission -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime
open StoreProof (StoreInv payloadOf)

private theorem trim_state (q : image.SwitchQueueState) :
    q.trim_state = ok (highQueue q) := by
  unfold image.SwitchQueueState.trim_state highQueue
  cases q.pfc with
  | none => rfl
  | some c =>
    cases c <;> try rfl
    case Sack port =>
      change core.option.Option.as_deref (core.ops.deref.DerefBoxInst trim.TrimQueueState)
        port.trim = ok port.trim
      cases port.trim <;> simp only [core.option.Option.as_deref, core.ops.deref.DerefBoxInst,
        alloc.boxed.Box.deref, bind_ok]

private def highBytes (q : image.SwitchQueueState) : U64 :=
  match highQueue q with
  | some t => t.high_bytes
  | none => 0#u64

theorem waiting_bytes {x l q cached v} (h : Accounted x l q cached v) :
    cached.val + (highBytes q).val = v.depth := by
  obtain ⟨main, high, _, second, perm, total⟩ := h.depth
  have above : (highBytes q).val = (high.map (·.bytes)).sum := by
    unfold High at second
    unfold highBytes
    cases hq : highQueue q <;> simp only [hq] at second ⊢
    · rw [second]; rfl
    · exact second.2
  rw [total, above, QueueSpec.Port.depth, (perm.map QueueSpec.Packet.bytes).sum_eq,
      List.map_append, List.sum_append]

private theorem service {x : State} {l q v} (inv : StoreInv payloadOf x.packets)
    (h : Busy x l q v) :
    ∃ wire : U64, wire.val = (v.busy.map (·.bytes)).getD 0 ∧
      match q.in_service with
      | none => wire = 0#u64
      | some id => scalar.adaptive.TransitionState.sent_bytes x (some l) id = ok (.Ok wire) := by
  unfold Busy at h
  cases hs : q.in_service <;> cases hb : v.busy <;> simp only [hs, hb] at h
  · exact ⟨0#u64, rfl, rfl⟩
  · obtain ⟨n, run, val⟩ := sent_bytes_refines inv h.2
    exact ⟨n, val, run⟩

theorem uplink_load_refines : LoadClaim := by
  intro x f ep a p d node sw hw inv many mem ports
  obtain ⟨_, l, _, _, link, cable⟩ := uplink_refines hw many mem
  obtain ⟨ss, i, q, row, cached, at_s, at_i, feeds, unique, at_row, depth, account⟩ :=
    ports l cable
  have queue := port_slot at_i feeds unique
  have inside : ¬ i >= alloc.vec.Vec.len ss.queues :=
    Nat.not_le.mpr (List.getElem?_eq_some_iff.mp at_i).1
  have waits := waiting_bytes account
  have fits := account.fits
  obtain ⟨wire, vw, used⟩ := service inv account.busy
  obtain ⟨sum, add, vs⟩ := success (U64.add_spec (x := cached) (y := highBytes q) (by omega))
  obtain ⟨n, total, vn⟩ := success (U64.add_spec (x := sum) (y := wire) (by omega))
  refine ⟨n, ?_, ?_⟩
  · unfold scalar.adaptive.TransitionState.uplink_load
    simp only [link, bind_ok, readVec at_s, queue, inside, ↓reduceIte, readVec at_i,
      trim_state, readSlice at_row, readVec depth]
    unfold highBytes at add
    cases hs : q.in_service
    · simp only [hs] at used
      subst wire
      cases hq : highQueue q <;> simp only [hq] at add ⊢ <;> simp only [add, bind_ok, total]
    · simp only [hs] at used
      cases hq : highQueue q <;> simp only [hq] at add ⊢ <;>
        simp only [used, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, add, total]
  · rw [vn, vs, waits, vw]
    rfl

end AdaptiveProof
