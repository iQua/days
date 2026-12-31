import Proof.Bbr.Begin

/-!
# A timeout

`on_timeout_joined` says that `on_timeout` of `executor/src/sack/bbr.rs` is that of [Spec](Spec.lean).
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open SackSpec (Segment)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {tm : Option ℕ} {n p a first last : ℕ} {s : Sender} {st : bbr.Bbr} {f f' : bbr.Flow}
  {ps : bbr.packets.Packets}

/-! ## Another state of the TCP sender -/

theorem Whole.tell (w : Whole st f ps first last s) {t : SackSpec.Sender} (seed : f'.seed = f.seed) (key : f'.key = f.key)
    (smss : f'.smss = f.smss) (total : f'.total = f.total) (tells : Tells f' t) : Whole st f' ps first last { s with tcp := t } := by
  obtain ⟨l, good, i⟩ := w.stands
  exact w.keep i good ⟨by rw [seed]; exact i.seed, by rw [key]; exact i.key, tells, i.conn, i.model, i.ring, i.extra,
    by rw [smss, total]; exact i.rest, i.round, i.full⟩ rfl

theorem Room.tell (h : Room n p a s) {t : SackSpec.Sender} (smss : t.smss = s.smss) (cwnd : t.control.window ≤ n) :
    Room n p a { s with tcp := t } := by
  have least : 1 ≤ t.smss := by rw [smss]; exact h.least
  have most : t.smss ≤ 16777216 := by rw [smss]; exact h.most
  have floor : 10 * t.smss ≤ n := by rw [smss]; exact h.floor
  have slope : t.smss ≤ s.model.probeUpAckedPerInc := by rw [smss]; exact h.slope
  cases h
  constructor <;> assumption

/-- The flow that `flow_of` makes tells the truth. -/
theorem tells_flow (r : Rep g b tm) (reno : ∃ r, g.control = .Reno r) (row : Row) : Tells (flowOf g row) (senderOf g b tm) := by
  obtain ⟨r', e⟩ := reno
  refine ⟨⟨TcpProof.renoOf r', by show controlOf g.control = _; rw [e]; rfl⟩, r.mss.symm, ?_, ?_⟩
  · show (controlOf g.control).window = (windowIn g.control).val
    rw [e]; rfl
  · unfold flowOf
    exact decide_eq_decide.mpr (busy_iff g b tm)

/-- The records are those of the packets between the two edges. -/
theorem Core.count (h : Core g b row tm n s) : row.end.val - row.first.val = s.packets.length := by
  rw [h.whole.packets]; simp [window]

/-- What a step inside `s.tcp` has to leave: the record with the window of `flow`. -/
theorem poured_tcp {r : tcp.TcpReno} {s' : Sender} (reno : s.tcp.control = .reno (TcpProof.renoOf r)) (poured : Poured s s')
    (cwnd : s'.cwnd = f.cwnd.val) : s'.tcp = { s.tcp with control := .reno (TcpProof.renoOf { r with cwnd_bytes := f.cwnd }) } := by
  obtain ⟨w, e⟩ := poured _ reno
  have : w = f.cwnd.val := by
    rw [← cwnd]
    show w = s'.tcp.control.window
    rw [e]; rfl
  rw [e, this]; rfl

theorem checkAppLimited_tcp (s : Sender) : s.checkAppLimited.tcp = s.tcp ∧ s.checkAppLimited.packets = s.packets := by
  unfold BbrSpec.Sender.checkAppLimited BbrSpec.Sender.markAppLimited
  split <;> exact ⟨rfl, rfl⟩

theorem handleLostPacket_tcp (now : ℕ) (s : Sender) (q : BbrSpec.Packet) : (s.handleLostPacket now q).tcp = s.tcp := by
  have noted : ∀ s : Sender, s.noteLoss.tcp = s.tcp := by
    intro s; unfold BbrSpec.Sender.noteLoss BbrSpec.Sender.saveCwnd; dsimp only; split <;> rfl
  have high : ∀ (s : Sender) t x, (s.handleInflightTooHigh t x now).tcp = s.tcp := by
    intro s t x; unfold BbrSpec.Sender.handleInflightTooHigh; dsimp only; split <;> split <;> rfl
  unfold BbrSpec.Sender.handleLostPacket
  dsimp only
  split
  · rw [noted]
  · split
    · rw [high, noted]
    · rw [noted]

theorem markLost_tcp (s : Sender) (q : BbrSpec.Packet → Bool) (now : ℕ) : (s.markLost q now).tcp = s.tcp := by
  unfold BbrSpec.Sender.markLost
  dsimp only
  generalize (s.packets.filter _) = l
  suffices ∀ (l : List BbrSpec.Packet) (t : Sender), (l.foldl (BbrSpec.Sender.handleLostPacket now) t).tcp = t.tcp from this _ _
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => intro t; rw [List.foldl_cons, ih, handleLostPacket_tcp]

theorem backoff_run (x : U64) : (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add x x) tcp.MAX_RTO_NS).val = TcpSpec.backoff x.val := by
  have m : tcp.MAX_RTO_NS.val = 60000000000 := by simp only [tcp.MAX_RTO_NS]; rfl
  have limit : TcpSpec.maxRto = 60000000000 := rfl
  rw [min_word, sat_add, m]
  unfold TcpSpec.backoff BbrSpec.inf
  rw [limit]
  omega

/-- **A timeout.** `flying`: something is outstanding, as `setTimer` of the specification only then leaves a timer. -/
theorem on_timeout_joined (h : Holds g b row tm n s) (now : U64) (runs : tm = some now.val) (flying : g.highest_ack.val < g.next_sequence.val)
    (fits : Within s n (timeoutCost s) now.val) (pace : Paces (expired s now.val) now.val) (out : alloc.vec.Vec sack.Segment) (empty : out.val = []) :
    ∃ g' b' row' out', sack.bbr.on_timeout g b row now out = ok (g', b', row', out') ∧
      Holds g' b' row' (if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (now.val + g'.rto_ns.val)) (n + timeoutCost s)
        (s.onTimeout now.val).1 ∧
      out'.val.map segmentOf = (s.onTimeout now.val).2 ∧
      g' = { g with
        next_sequence := g'.next_sequence
        control := g'.control
        bytes_in_flight := g'.bytes_in_flight
        duplicate_acks := g'.duplicate_acks
        recovery_high_sequence := g'.recovery_high_sequence
        rto_ns := g'.rto_ns } ∧
      row' = { row with state := row'.state, «end» := row'.end, packets := row'.packets } := by
  have space : out.val.length < Usize.max := by rw [empty]; simp; scalar_tac
  obtain ⟨early, few, budget⟩ := fits
  obtain ⟨r, reno⟩ := h.reno
  have count := h.toCore.count
  have m : s.smss = g.mss_bytes.val := h.toCore.smss
  unfold timeoutCost at budget
  rw [m] at budget
  have control : s.tcp.control = .reno (TcpProof.renoOf r) := by rw [h.tcp]; show controlOf g.control = _; rw [reno]; rfl
  obtain ⟨q1, r1, w1, h1⟩ := success (check_if_application_limited_whole h.whole h.room (by omega) (g.total_bytes ≤ g.next_sequence) (by
    rw [h.tcp]; rfl))
  obtain ⟨e1, e2⟩ := checkAppLimited_tcp s
  have m1 : (flowOf g row).smss.val = g.mss_bytes.val := rfl
  obtain ⟨⟨st2, f2, ps2⟩, r2, w2, h2, own⟩ := success (on_timeout_spec w1 h1 (by rw [count, m1]; omega) row.first row.end now rfl rfl early)
  dsimp only at w2 h2 own
  have less : (victims s.checkAppLimited fun _ => true).length ≤ s.packets.length := by
    unfold victims
    rw [← e2]
    first | exact List.length_filter_le _ _ | exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  have h2 := h2.mono (m := n + s.packets.length * (g.mss_bytes.val + 2) + g.mss_bytes.val) (by
    rw [m1]
    have := Nat.mul_le_mul_right (g.mss_bytes.val + 2) less
    omega)
  -- the sender after the losses, with the window of BBR
  generalize hs : ((s.checkAppLimited.markLost (fun _ => true) now.val).saveCwnd) = s1 at w2 h2
  have tcp1 : s1.tcp = s.tcp := by
    rw [← hs, ← e1]
    exact markLost_tcp _ _ _
  have cwnd2 : (s1.setCwnd (s1.conn.inflight + s1.smss)).cwnd = f2.cwnd.val := by
    obtain ⟨l, -, i⟩ := w2.stands
    exact i.cwnd
  have tcp2 := poured_tcp (f := f2) (r := r) control ((Poured.of_eq tcp1).trans (.setCwnd _ _)) cwnd2
  -- the new record
  obtain ⟨rr, r4, good, void⟩ := SackProof.clear_spec b.ranges h.rep.good
  have rto := backoff_run g.rto_ns
  generalize hr : core.cmp.impls.OrdU64.min (core.num.U64.saturating_add g.rto_ns g.rto_ns) tcp.MAX_RTO_NS = i1 at rto
  let r3 : tcp.TcpReno := { r with phase := .SlowStart, recovery_high_sequence := g.next_sequence }
  let g3 : Gen := { g with rto_ns := i1, control := .Reno r3 }
  let b3 : Board := { b with ranges := rr, again := 0#u64, high_rxt := g.highest_ack }
  have zero : (0#u64 : U64).val = 0 := rfl
  have poured : pour g3 f2.cwnd = { g3 with control := .Reno { r3 with cwnd_bytes := f2.cwnd } } := pour_reno rfl _
  have exp : expired s now.val = { s1.setCwnd (s1.conn.inflight + s1.smss) with tcp := senderOf (pour g3 f2.cwnd) b3 tm } := by
    unfold expired
    simp only [hs]
    generalize s1.setCwnd (s1.conn.inflight + s1.smss) = s2 at tcp2
    unfold BbrSpec.Sender.withReno
    rw [tcp2]
    simp only
    rw [h.tcp, poured]
    unfold senderOf
    rw [show SackProof.Ring.view b3.ranges = [] from void, show g3.rto_ns.val = TcpSpec.backoff g.rto_ns.val from rto]
    rfl
  have so := h.rep.sound
  have mode3 : (senderOf (pour g3 f2.cwnd) b3 tm).mode ≠ .ordinary := (busy_iff _ _ _).mpr (.inr (by rw [poured]; exact flying))
  have phase3 : (senderOf (pour g3 f2.cwnd) b3 tm).control.phase ≠ .recovery := by rw [poured]; exact fun e => by cases e
  have rep : Rep (pour g3 f2.cwnd) b3 tm := by
    have una' : (senderOf (pour g3 f2.cwnd) b3 tm).una = g.highest_ack.val := by rw [poured]; rfl
    have nxt' : (senderOf (pour g3 f2.cwnd) b3 tm).nxt = g.next_sequence.val := by rw [poured]; rfl
    have view : (senderOf (pour g3 f2.cwnd) b3 tm).sacked = [] := void
    refine ⟨good, ⟨by rw [una', nxt']; exact so.una, by rw [nxt', poured]; exact so.nxt, ?_, ?_, ?_, fun e => absurd e phase3, fun _ => ?_, fun _ => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [view]; exact .nil _ _
    · show b.limited.val ≤ _; rw [h.limited]; exact Nat.zero_le _
    · rw [poured]
      have := so.smss
      rw [show (senderOf g b tm).smss = r.mss_bytes.val by show (controlOf g.control).smss = _; rw [reno]; rfl] at this
      exact this
    · rw [nxt']; exact so.una
    · rw [poured]; exact so.una
    · rw [poured]
      have := h.rep.ready
      rw [reno] at this; exact this
    · rw [poured]
      have := h.rep.mss
      rw [reno] at this; exact this
    · rw [poured]; exact h.rep.room
    · rw [ite_eq_right mode3, poured]
      show 0 = SackSpec.bare g.highest_ack.val _ g.highest_ack.val g.next_sequence.val
      rw [SackSpec.bare_above le_rfl]
  have flow3 : ({ f2 with recovering := true } : bbr.Flow) = flowOf (pour g3 f2.cwnd) { row with state := st2, packets := ps2 } := by
    rw [own, poured]
    unfold flowOf
    simp only [bbr.Flow.mk.injEq, true_and]
    exact ⟨rfl, rfl, rfl, (decide_eq_true (Or.inr flying)).symm⟩
  have mid : Mid g3 b3 { row with state := st2, packets := ps2 } { f2 with recovering := true } tm
      (n + s.packets.length * (g.mss_bytes.val + 2) + g.mss_bytes.val) (expired s now.val) := by
    refine ⟨⟨rep, ⟨_, by rw [poured]⟩, by rw [exp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, flow3⟩
    · have := tells_flow rep ⟨_, by rw [poured]⟩ { row with state := st2, packets := ps2 }
      rw [exp]
      refine w2.tell ?_ ?_ ?_ ?_ this <;> (rw [own, poured]; rfl)
    · rw [exp]
      refine h2.tell ?_ ?_
      · show (controlOf (pour g3 f2.cwnd).control).smss = (s1.setCwnd (s1.conn.inflight + s1.smss)).tcp.smss
        rw [tcp2, poured]; rfl
      · have := h2.cwnd
        rw [cwnd2] at this
        rw [poured]; exact this
    · rw [poured]; exact h.first
    · rw [poured]; exact h.last
    · rw [poured]; exact h.una
    · rw [poured]; exact h.nxt
    · rw [poured]; exact h.una
    · rw [poured]; exact h.nxt
    · intro x hx
      rw [show SackProof.Ring.view b3.ranges = [] from void] at hx; cases hx
    · rw [exp]
      intro x _ hx
      obtain ⟨y, hy, -⟩ := hx
      rw [show (senderOf (pour g3 f2.cwnd) b3 tm).sacked = [] from void] at hy; cases hy
    · exact h.limited
  have m3 : (expired s now.val).smss = g.mss_bytes.val := by
    have := mid.core.smss
    rw [this, poured]
  have count3 : (expired s now.val).packets.length = s.packets.length := by
    rw [← mid.core.count, ← count]
  obtain ⟨g', b', row', out', r5, holds, list, still⟩ := act_spec mid (by unfold sendCost; rw [m3]; omega) now early (by rw [count3]; exact few) pace out space
  rw [empty, List.map_nil, List.nil_append] at list
  refine ⟨g', b', row', out', ?_, ?_, ?_, ?_, ?_⟩
  · unfold sack.bbr.on_timeout
    rw [flow_of_eq g row h.reno, bind_ok, r1, bind_ok, r2, bind_ok]
    have p1 : sack.bbr.set_phase g.control .SlowStart = ok (.Reno { r with phase := .SlowStart }) := by rw [reno]; rfl
    have p2 : tcp.TcpCongestionControl.set_recovery_high_sequence (.Reno { r with phase := .SlowStart }) g.next_sequence = ok (.Reno r3) := rfl
    have p3 : lift (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add g.rto_ns g.rto_ns) tcp.MAX_RTO_NS) = ok i1 := congrArg ok hr
    rw [uncurry_apply_pair, uncurry_apply_pair, p1, bind_ok, p2, bind_ok, r4, bind_ok,
      show lift (core.num.U64.saturating_add g.rto_ns g.rto_ns) = ok (core.num.U64.saturating_add g.rto_ns g.rto_ns) from rfl, bind_ok, p3, bind_ok]
    exact r5
  · rw [onTimeout_eq (by rw [h.tcp]; exact runs)]
    show Holds g' b' row' _ _ { ((expired s now.val).act now.val).1 with
      tcp := ((expired s now.val).act now.val).1.tcp.setTimer now.val true ((expired s now.val).act now.val).2 }
    have timer : ((expired s now.val).act now.val).1.tcp.setTimer now.val true ((expired s now.val).act now.val).2 =
        { ((expired s now.val).act now.val).1.tcp with
          timer := if g'.next_sequence.val ≤ g'.highest_ack.val then none else some (now.val + g'.rto_ns.val) } := by
      rw [holds.tcp]; rfl
    rw [timer]
    refine (holds.timer _).budget ?_
    unfold sendCost timeoutCost
    rw [m3, m]; omega
  · rw [onTimeout_eq (by rw [h.tcp]; exact runs)]; exact list
  · rw [still.gen]
  · rw [still.row]

end BbrProof
