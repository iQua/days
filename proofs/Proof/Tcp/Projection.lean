import Proof.Tcp.Clock

/-! Connect host effects to per-instant accounting. A pending first
emission and a scheduled reservation are distinguished: a dependency-
blocked stage has not sent any bytes and cannot react to an ACK. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std RustTime TcpHost Host

set_option maxHeartbeats 900000

variable {s t : Sender} {a : Action} {now : U64} {h : AckHeader} {held : Bool}

theorem start_move (v : Valid s) (time : Timed s) (openFlow : s.highest_ack.val < s.total_bytes.val)
    (timer : s.active_timer = none) (atNs : ℕ) :
    Move atNs .start (point s true) (finish atNs s true false)
      (chosen true s).length (wants s true false).toNat := by
  rw [before_release timer openFlow]
  simpa only [Nat.zero_add] using Move.start s atNs 0 v timer time.positive

theorem reserved_move (v : Valid s) (time : Timed s) (timer : s.active_timer = none)
    (n f id : U64) (valid : Valid (advance s n f id))
    (seq : n.val = s.next_sequence.val + min s.mss_bytes.val (left s))
    (openFlow : s.next_sequence.val < s.total_bytes.val) (atNs : ℕ) :
    let t := advance s n f id
    Move atNs .start (point s true) (finish atNs t true false)
      (1 + (chosen true t).length) (wants t true false).toNat := by
  intro t
  rw [before_reserved (t := t) v openFlow timer rfl rfl seq]
  exact .start t atNs 1 valid timer time.positive

theorem no_feedback_before_release (s : Sender) (h : AckHeader) (now : U64)
    (empty : s.next_sequence = 0#u64) : onAck s h now = none := by
  simp [onAck,TcpHost.feedback,empty]

theorem request_held (p : ActionResult s t a now.val (onAck s h now))
    (scheduled : Bool) (blocked : held ≠ scheduled → s.next_sequence = 0#u64) :
    request a scheduled = request a held := by
  by_cases eq : held = scheduled
  · rw [eq]
  have row := p.row
  rw [no_feedback_before_release _ _ _ (blocked eq),Option.map_eq_none_iff] at row
  simp [request,row]

theorem ack_move (v : Valid s) (time : Timed s) (p : ActionResult s t a now.val (onAck s h now))
    (r : Request) (plan : request a held = some r) :
    Move now.val .ack (point s held) (finish now.val t r.fill held)
      (packets t r.fill r.retry) (wants t r.fill held).toNat ∧
      r.reserved = held ∧ (held → r.fill = false) := by
  refine ⟨.ack s t a now h held r v p plan (time.feedback p).positive, ?_⟩
  unfold request at plan
  split at plan
  · cases plan
    exact ⟨rfl, fun on => by simp [on]⟩
  · contradiction

theorem loss_move {g g' : Gen} {node : Node} {e : Expiry} {r : Hit}
    (kind : g.kind = .Tcp s) (v : Valid s) (time : Timed s) (p : LossResult g node e r g') :
    ∃ t, g'.kind = .Tcp t ∧ Valid t ∧ Timed t ∧ Gap t r.2.1 ∧
      t.highest_ack = s.highest_ack ∧ t.next_sequence = s.next_sequence ∧
      t.timer_generation = s.timer_generation ∧
      Move e.key.time_ns.val .timeout (point s false) (finish e.key.time_ns.val t false false)
        (packets t false (some r.2.1)) (wants t false false).toNat := by
  obtain ⟨u, tm, c, rto, k, timer, _, deadline, rfl, rfl, backoff, _, valid⟩ := p.effect
  rw [kind, image.FlowGeneratorKind.Tcp.injEq] at k
  subst u
  have pos := time.expired timer backoff c
  have live := (time.live tm timer).2.2.2
  refine ⟨_,rfl,valid,pos,⟨rfl,live⟩,rfl,rfl,rfl,?_⟩
  obtain ⟨eq,yes,one⟩ := loss_intent s e.key.time_ns.val c rto v live
  simp only [loss,eq,yes,one,Bool.toNat_true]
  exact .loss s _ rto.val v live ⟨rfl,by simp [point,timer,deadline]⟩ pos.positive

end TcpProof.Runtime
