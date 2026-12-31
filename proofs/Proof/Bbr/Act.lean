import Proof.Bbr.Joined
import Proof.Bbr.Flow

/-!
# One packet leaves

`act` of `executor/src/sack/bbr.rs` is `BbrSpec.Sender.act`: SACK chooses the segment, BBR makes a whole packet of it and records
it, and the window goes back into the Reno record (`act_spec`). `departure` and `arm` say when the next one leaves.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open CardProof (ran same)
open SackProof (Gen Board Rep senderOf controlOf segmentOf)
open SackSpec (Segment isSacked)
open BbrSpec (Sender divUp)

variable {g : Gen} {b : Board} {row : Row} {flow : bbr.Flow} {tm : Option ℕ} {n : ℕ} {s : Sender}

/-! ## What the parts read -/

theorem busy_iff (g : Gen) (b : Board) (tm : Option ℕ) : (senderOf g b tm).mode ≠ .ordinary ↔
    ((controlOf g.control).phase = .recovery ∨ g.highest_ack.val < (controlOf g.control).recover) := by
  unfold SackSpec.Sender.mode senderOf
  dsimp only
  split_ifs <;> simp [*]

theorem flow_of_eq (g : Gen) (row : Row) (reno : ∃ r, g.control = .Reno r) : sack.bbr.flow_of g row = ok (flowOf g row) := by
  obtain ⟨m, run, is⟩ := SackProof.mode_spec g ⟨⟨alloc.vec.Vec.new _, 0#usize, 0#usize⟩, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ none
  have busy := busy_iff g ⟨⟨alloc.vec.Vec.new _, 0#usize, 0#usize⟩, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ none
  rw [← is] at busy
  obtain ⟨r, control⟩ := reno
  unfold sack.bbr.flow_of sack.own_window flowOf windowIn
  rw [run]
  simp only [control, bind_ok] at busy ⊢
  cases m <;> simp only [SackProof.modeOf, bind_ok, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, false_iff, true_iff] at busy ⊢ <;>
    simp [busy]

/-- Another window changes nothing that SACK reads. -/
theorem pour_mode (g : Gen) (w : U64) (b : Board) (tm : Option ℕ) : (controlOf (pour g w).control).phase = (controlOf g.control).phase ∧
    (controlOf (pour g w).control).recover = (controlOf g.control).recover ∧ (controlOf (pour g w).control).smss = (controlOf g.control).smss := by
  unfold pour
  cases g.control <;> exact ⟨rfl, rfl, rfl⟩

theorem senderOf_control (g : Gen) (b : Board) (tm : Option ℕ) (c : tcp.TcpCongestionControl) :
    senderOf { g with control := c } b tm = { senderOf g b tm with control := controlOf c } := rfl

theorem pour_reno {r : tcp.TcpReno} (h : g.control = .Reno r) (w : U64) : pour g w = { g with control := .Reno { r with cwnd_bytes := w } } := by
  unfold pour; rw [h]

/-- The relation of SACK does not name the window. -/
theorem Rep.window {c : tcp.TcpCongestionControl} (r : Rep g b tm) (phase : (controlOf c).phase = (controlOf g.control).phase)
    (recover : (controlOf c).recover = (controlOf g.control).recover) (smss : (controlOf c).smss = (controlOf g.control).smss)
    (ready : SackProof.Ready (controlOf c)) : Rep { g with control := c } b tm := by
  have mode : (senderOf { g with control := c } b tm).mode = (senderOf g b tm).mode := by
    unfold SackSpec.Sender.mode senderOf; dsimp only; rw [phase, recover]
  obtain ⟨good, ⟨una, nxt, board, limited, pos, point, high, below⟩, -, mss, room, again⟩ := r
  refine ⟨good, ⟨una, nxt, board, limited, ?_, ?_, ?_, ?_⟩, ready, mss.trans smss.symm, room, ?_⟩
  · show 0 < (controlOf c).smss
    rw [smss]; exact pos
  · intro e
    show _ < (controlOf c).recover
    rw [recover]; exact point (phase.symm.trans e)
  · rw [mode]; exact high
  · intro e
    show _ ≤ (controlOf c).recover
    rw [recover]; exact below (mode.symm.trans e)
  · rw [mode]; exact again

theorem Core.aligned (h : Core g b row tm n s) : Aligned s.tcp := by
  have m : s.tcp.smss = g.mss_bytes.val := by rw [h.tcp]; exact h.rep.mss.symm
  have t : s.tcp.total = g.total_bytes.val := by rw [h.tcp]; rfl
  constructor
  · rw [m, t, h.tcp]; exact h.una
  · rw [m, t, h.tcp]; exact h.nxt
  · rw [m, t, h.tcp]; exact h.high
  · rw [m, t, h.tcp]; exact h.point
  · rw [m, t, h.tcp]; exact h.ranges

theorem Core.sound (h : Core g b row tm n s) : s.tcp.Sound := by rw [h.tcp]; exact h.rep.sound

theorem Core.smss (h : Core g b row tm n s) : s.smss = g.mss_bytes.val := by
  show s.tcp.smss = _
  rw [h.tcp]; exact h.rep.mss.symm

/-! ## The segment -/

theorem send_new_frame {o : Option sack.Segment} {g' : Gen} (h : sack.send_new g = ok (o, g')) : ∃ x, g' = { g with next_sequence := x } := by
  unfold sack.send_new at h
  split at h
  · exact ⟨_, (congrArg Prod.snd (same h)).symm⟩
  · obtain ⟨_, -, h⟩ := ran h
    obtain ⟨_, -, h⟩ := ran h
    obtain ⟨x, -, h⟩ := ran h
    exact ⟨x, (congrArg Prod.snd (same h)).symm⟩

/-- **The choice in Rust.** Only SND.NXT of the sender changes. -/
theorem take_next_spec (r : Rep g b tm) : ∃ o g' b', sack.bbr.take_next g b = ok (o, g', b') ∧
    pick (senderOf g b tm) = o.map (fun x => (senderOf g' b' tm, segmentOf x)) ∧ Rep g' b' tm ∧ (o = none → g' = g ∧ b' = b) := by
  obtain ⟨m, run, is⟩ := SackProof.mode_spec g b tm
  obtain ⟨recover, r1, v1⟩ := SackProof.recover_spec g.control
  unfold sack.bbr.take_next pick
  rw [r1, bind_ok, run, bind_ok, ← is]
  cases m with
  | Ordinary =>
    obtain ⟨o, g', r2, e, r', none'⟩ := SackProof.send_new_spec r
    exact ⟨o, g', b, by simp only [r2, bind_ok, uncurry_apply_pair], e, r', fun x => ⟨none' x, rfl⟩⟩
  | Recovery =>
    obtain ⟨o, b', g', r2, e, r', none'⟩ := SackProof.next_in_recovery_spec r recover (SackSpec.Sender.mode_recovery.mp is.symm) v1
    exact ⟨o, g', b', by simp only [r2, bind_ok, uncurry_apply_pair], e, r', fun x => (none' x).symm⟩
  | AfterTimeout =>
    obtain ⟨o, b', g', r2, e, r', none'⟩ := SackProof.next_after_timeout_spec r recover (by rw [← is]; simp [SackProof.modeOf]) v1
    exact ⟨o, g', b', by simp only [r2, bind_ok, uncurry_apply_pair], e, r', fun x => (none' x).symm⟩

private theorem moved {g1 g2 : Gen} (e : g1 = g2) (h : ∃ x, g1 = { g with next_sequence := x }) : ∃ x, g2 = { g with next_sequence := x } := e ▸ h

theorem take_next_frame {o : Option sack.Segment} {g' : Gen} {b' : Board} (h : sack.bbr.take_next g b = ok (o, g', b')) :
    ∃ x, g' = { g with next_sequence := x } := by
  have stay : ∃ x, g = { g with next_sequence := x } := ⟨g.next_sequence, rfl⟩
  unfold sack.bbr.take_next at h
  obtain ⟨recover, -, h⟩ := ran h
  obtain ⟨m, -, h⟩ := ran h
  cases m with
  | Ordinary =>
    obtain ⟨⟨o1, g1⟩, r1, h⟩ := ran h
    have e : g1 = g' := congrArg (·.2.1) (same h)
    rw [← e]; exact send_new_frame r1
  | Recovery =>
    obtain ⟨⟨o1, b1, g1⟩, r1, h⟩ := ran h
    have e : g1 = g' := congrArg (·.2.1) (same h)
    rw [← e]
    unfold sack.SackSender.next_in_recovery at r1
    obtain ⟨c, -, r1⟩ := ran r1
    cases c with
    | none =>
      obtain ⟨⟨o2, g2⟩, r2, r1⟩ := ran r1
      have f := send_new_frame r2
      cases o2 with
      | none =>
        obtain ⟨⟨o3, b3⟩, -, r1⟩ := ran r1
        exact moved (congrArg (·.2.2) (same r1)) (f)
      | some y => exact moved (congrArg (·.2.2) (same r1)) (f)
    | some hole =>
      obtain ⟨q, -, r1⟩ := ran r1
      cases q with
      | true =>
        obtain ⟨⟨x, b3⟩, -, r1⟩ := ran r1
        exact moved (congrArg (·.2.2) (same r1)) (stay)
      | false =>
        obtain ⟨⟨o2, g2⟩, r2, r1⟩ := ran r1
        have f := send_new_frame r2
        cases o2 with
        | none =>
          obtain ⟨⟨o3, b3⟩, -, r1⟩ := ran r1
          exact moved (congrArg (·.2.2) (same r1)) (f)
        | some y => exact moved (congrArg (·.2.2) (same r1)) (f)
  | AfterTimeout =>
    obtain ⟨⟨o1, b1, g1⟩, r1, h⟩ := ran h
    have e : g1 = g' := congrArg (·.2.1) (same h)
    rw [← e]
    unfold sack.SackSender.next_after_timeout at r1
    obtain ⟨c, -, r1⟩ := ran r1
    obtain ⟨o, -, r1⟩ := ran r1
    cases o with
    | none =>
      obtain ⟨⟨o2, g2⟩, r2, r1⟩ := ran r1
      exact moved (congrArg (·.2.2) (same r1)) (send_new_frame r2)
    | some hole =>
      dsimp only at r1
      split at r1
      · obtain ⟨i, -, r1⟩ := ran r1
        obtain ⟨⟨x, b3⟩, -, r1⟩ := ran r1
        exact moved (congrArg (·.2.2) (same r1)) (stay)
      · obtain ⟨⟨o2, g2⟩, r2, r1⟩ := ran r1
        exact moved (congrArg (·.2.2) (same r1)) (send_new_frame r2)

/-! ## The relation with an old window in the record -/

theorem Core.record (h : Core (pour g w) b row tm n s) : ∃ r, g.control = .Reno r := by
  obtain ⟨r, e⟩ := h.reno
  unfold pour at e
  cases c : g.control <;> rw [c] at e <;> cases e
  exact ⟨_, rfl⟩

theorem Core.unpoured (h : Core (pour g w) b row tm n s) : Rep g b tm := by
  obtain ⟨r, reno⟩ := h.record
  obtain ⟨p1, p2, p3⟩ := pour_mode g w b tm
  have := Rep.window (c := g.control) h.rep p1.symm p2.symm p3.symm (by
    have := h.rep.ready
    rw [pour_reno reno] at this
    rw [reno]; exact this)
  rw [pour_reno reno] at this
  exact this

theorem Core.pick_eq (h : Core (pour g w) b row tm n s) :
    pick s.tcp = (pick (senderOf g b tm)).map fun x => ({ x.1 with control := controlOf (pour g w).control }, x.2) := by
  obtain ⟨p1, p2, p3⟩ := pour_mode g w b tm
  rw [h.tcp, show senderOf (pour g w) b tm = { senderOf g b tm with control := controlOf (pour g w).control } from rfl]
  exact pick_control _ _ p3 p1 p2

theorem Holds.budget (h : Holds g b row tm n s) (le : n ≤ n') : Holds g b row tm n' s :=
  { h with room := h.room.mono le }

/-! ## The end of a step -/

/-- **What `act` leaves alone.** -/
structure Still (g g' : Gen) (row row' : Row) : Prop where
  gen : g' = { g with
    next_sequence := g'.next_sequence
    control := g'.control
    bytes_in_flight := g'.bytes_in_flight
    duplicate_acks := g'.duplicate_acks
    recovery_high_sequence := g'.recovery_high_sequence }
  row : row' = { row with state := row'.state, «end» := row'.end, packets := row'.packets }

theorem Still.refl (g : Gen) (row : Row) : Still g g row row := ⟨rfl, rfl⟩

theorem Still.trans {g g' g'' : Gen} {r r' r'' : Row} (a : Still g g' r r') (c : Still g' g'' r' r'') : Still g g'' r r'' :=
  ⟨by rw [c.gen, a.gen], by rw [c.row, a.row]⟩

/-- If there is no room for another segment, the window is full. -/
def filled (s : Sender) : Sender := if s.room then s else { s with conn.cwndLimited := s.conn.delivered + s.conn.inflight }

theorem filled_same (s : Sender) : (filled s).tcp = s.tcp ∧ (filled s).packets = s.packets := by
  unfold filled; split <;> exact ⟨rfl, rfl⟩

/-- Another state of BBR with the same packets and the same sender. -/
theorem Core.state (h : Core g b row tm n s) {row' : Row} {n' : ℕ} {s' : Sender} (tcp : s'.tcp = s.tcp) (packets : s'.packets = s.packets)
    (whole : Whole row'.state (flowOf g row') row'.packets row'.first.val row'.end.val s') (room : Room n' 0 0 s')
    (first : row'.first = row.first) (last : row'.end = row.end) : Core g b row' tm n' s' :=
  ⟨h.rep, h.reno, tcp.trans h.tcp, whole, room, by rw [first]; exact h.first, by rw [last]; exact h.last, h.una, h.nxt, h.high, h.point,
    h.ranges, by rw [tcp, packets]; exact h.held, h.limited⟩

/-- **The end of a step**: the window goes back into the record. -/
theorem leave_spec (h : Mid g b row flow tm n s) (hn : n ≤ topBudget) : ∃ g' row', sack.bbr.leave g row flow = ok (g', row') ∧
    Holds g' b row' tm n (filled s) ∧ Still g g' row row' := by
  obtain ⟨core, same'⟩ := h
  have w := core.whole
  rw [← same'] at w
  obtain ⟨q, r1, w', room'⟩ := success (note_full_window_whole w core.room hn)
  obtain ⟨r, reno⟩ := core.record
  have poured := pour_reno reno flow.cwnd
  rw [poured] at core same'
  have le : g.highest_ack.val ≤ g.next_sequence.val := core.rep.sound.una
  obtain ⟨i, r2, v2, -⟩ := success (U64.sub_spec (x := g.next_sequence) (y := g.highest_ack) le)
  let g' : Gen := { g with
    control := .Reno { r with cwnd_bytes := flow.cwnd }
    bytes_in_flight := i
    duplicate_acks := r.duplicate_acks
    recovery_high_sequence := r.recovery_high_sequence }
  refine ⟨g', { row with state := q }, ?_, ?_, ⟨rfl, rfl⟩⟩
  · unfold sack.bbr.leave sack.set_window sack.settle tcp.TcpCongestionControl.duplicate_acks tcp.TcpCongestionControl.recovery_high_sequence
    simp only [r1, reno, bind_ok, r2]
    rfl
  · obtain ⟨e1, e2⟩ := filled_same s
    have core' := core.state (row' := { row with state := q }) e1 e2 (by
      show Whole q (flowOf _ row) row.packets row.first.val row.end.val (filled s)
      rw [← same']; exact w') room' rfl rfl
    obtain ⟨⟨good, sound, ready, mss, memory, again⟩, reno', tcp, whole, room, first, last, una, nxt, high, point, ranges, held, limited⟩ := core'
    exact ⟨⟨⟨good, sound, ready, mss, memory, again⟩, ⟨_, rfl⟩, tcp, whole, room, first, last, una, nxt, high, point, ranges, held, limited⟩, v2⟩

/-! ## The restart from idle changes the window and nothing else of the sender -/

theorem setCwnd_tcp {r : TcpSpec.Reno} (reno : s.tcp.control = .reno r) (w : ℕ) :
    (s.setCwnd w).tcp = { s.tcp with control := .reno { r with cwnd := w } } := by
  unfold BbrSpec.Sender.setCwnd BbrSpec.Sender.withReno
  rw [reno]

/-- The window of the sender `s'` is new, and the rest is that of `s`. -/
def Poured (s s' : Sender) : Prop := ∀ r, s.tcp.control = .reno r → ∃ w, s'.tcp = { s.tcp with control := .reno { r with cwnd := w } }

theorem Poured.of_eq {s' : Sender} (h : s'.tcp = s.tcp) : Poured s s' := by
  intro r reno
  refine ⟨r.cwnd, ?_⟩
  rw [h]
  show s.tcp = { s.tcp with control := .reno r }
  rw [← reno]

theorem Poured.trans {s' s'' : Sender} (a : Poured s s') (c : Poured s' s'') : Poured s s'' := by
  intro r reno
  obtain ⟨w, e⟩ := a r reno
  obtain ⟨w', e'⟩ := c { r with cwnd := w } (by rw [e])
  exact ⟨w', by rw [e', e]⟩

theorem Poured.setCwnd (s : Sender) (w : ℕ) : Poured s (s.setCwnd w) := fun _ reno => ⟨w, setCwnd_tcp reno w⟩

/-- The clock of the pacer and the records stay too. -/
def Idle (s s' : Sender) : Prop := Poured s s' ∧ s'.conn.nextSend = s.conn.nextSend ∧ s'.packets = s.packets

theorem Idle.of_eq {s' : Sender} (h : s'.tcp = s.tcp) (h' : s'.conn.nextSend = s.conn.nextSend) (h'' : s'.packets = s.packets) : Idle s s' :=
  ⟨.of_eq h, h', h''⟩

theorem Idle.trans {s' s'' : Sender} (a : Idle s s') (c : Idle s' s'') : Idle s s'' :=
  ⟨a.1.trans c.1, c.2.1.trans a.2.1, c.2.2.trans a.2.2⟩

theorem idle_setCwnd (s : Sender) (w : ℕ) : Idle s (s.setCwnd w) := by
  refine ⟨.setCwnd s w, ?_, ?_⟩ <;>
  · unfold BbrSpec.Sender.setCwnd BbrSpec.Sender.withReno
    split <;> rfl

theorem idle_down (s : Sender) (now : ℕ) : Idle s (s.startDown now) := by
  unfold BbrSpec.Sender.startDown
  refine Idle.trans (s' := s.resetCongestionSignals) (.of_eq rfl rfl rfl) ?_
  generalize s.resetCongestionSignals = t
  unfold BbrSpec.Sender.startRound BbrSpec.Sender.pickProbeWait
  exact .of_eq rfl rfl rfl

theorem idle_exit (s : Sender) (now : ℕ) : Idle s (s.exitProbeRtt now) := by
  unfold BbrSpec.Sender.exitProbeRtt
  refine Idle.trans (s' := s.resetShortTermModel) (.of_eq rfl rfl rfl) ?_
  dsimp only
  generalize s.resetShortTermModel = t
  split
  · refine (idle_down t now).trans ?_
    generalize t.startDown now = u
    exact .of_eq rfl rfl rfl
  · exact .of_eq rfl rfl rfl

theorem idle_rate (s : Sender) (gain : ℕ) : Idle s (s.setPacingRateWithGain gain) := by
  unfold BbrSpec.Sender.setPacingRateWithGain
  dsimp only
  split <;> exact .of_eq rfl rfl rfl

theorem idle_done (s : Sender) (now : ℕ) : Idle s (s.checkProbeRttDone now) := by
  unfold BbrSpec.Sender.checkProbeRttDone
  split
  · split
    · let s1 : Sender := { s with model.minRttStamp := now }
      exact (Idle.of_eq (s' := s1) rfl rfl rfl).trans ((idle_setCwnd s1 (max s1.cwnd s1.model.priorCwnd)).trans (idle_exit _ now))
    · exact .of_eq rfl rfl rfl
  · exact .of_eq rfl rfl rfl

theorem idle_restart (s : Sender) (now : ℕ) : Idle s (s.handleRestartFromIdle now) := by
  unfold BbrSpec.Sender.handleRestartFromIdle
  split
  · dsimp only
    split
    · exact Idle.trans (s' := { s with model.idleRestart := true, model.extraAckedStart := now }) (.of_eq rfl rfl rfl) (idle_rate _ 100)
    · split
      · exact Idle.trans (s' := { s with model.idleRestart := true, model.extraAckedStart := now }) (.of_eq rfl rfl rfl) (idle_done _ now)
      · exact .of_eq rfl rfl rfl
  · exact .of_eq rfl rfl rfl

end BbrProof
