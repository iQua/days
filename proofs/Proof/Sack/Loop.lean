import Proof.Sack.Send

/-!
# The loops of the sender in Rust

* `transmit_spec`: steps (C.1) to (C.5), (3.3) and the refill after a timeout, with SetPipe () from the counter.
* `fill_spec`: new data outside a recovery.

The Rust loops have no counter of steps. They end because each segment has at least one octet.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec TcpSpec

def segmentsOf (out : alloc.vec.Vec sack.Segment) : List Segment := out.val.map segmentOf

/-- The choice of the specification. -/
def choose : sack.Next → Sender → Option (Sender × Segment)
  | .Recovery => Sender.nextSeg
  | .AfterTimeout => Sender.nextHole
  | .Limited => Sender.nextLimited

/-- What a loop needs of the mode and of the recovery point that it is given. -/
def Suits (recover : U64) (s : Sender) : sack.Next → Prop
  | .Recovery => s.control.phase = .recovery ∧ recover.val = s.control.recover
  | .AfterTimeout => s.mode ≠ .ordinary ∧ recover.val = s.control.recover
  | .Limited => True

theorem Suits.keep {recover : U64} {s t : Sender} {n : sack.Next} (h : Suits recover s n) (c : t.control = s.control) (u : t.una = s.una) :
    Suits recover t n := by
  cases n with
  | Recovery => exact ⟨by rw [c]; exact h.1, by rw [c]; exact h.2⟩
  | AfterTimeout => exact ⟨by rw [Sender.mode_congr c u]; exact h.1, by rw [c]; exact h.2⟩
  | Limited => trivial

theorem choose_step {recover : U64} {n : sack.Next} {s t : Sender} {y : Segment} (h : s.Sound) (suits : Suits recover s n)
    (e : choose n s = some (t, y)) : Sender.Step s t y := by
  cases n with
  | Recovery => exact Sender.nextSeg_step h suits.1 e
  | AfterTimeout => exact Sender.nextHole_step h e
  | Limited => exact Sender.nextLimited_step h e

/-- One turn of the loop. -/
def turn (n : sack.Next) (b : Board) (g : Gen) (recover : U64) : Result (Board × Gen × Option sack.Segment) :=
  match n with
  | .Recovery => Std.bind (sack.SackSender.next_in_recovery b g recover) fun r => ok (r.2.1, r.2.2, r.1)
  | .AfterTimeout => Std.bind (sack.SackSender.next_after_timeout b g recover) fun r => ok (r.2.1, r.2.2, r.1)
  | .Limited => Std.bind (sack.SackSender.next_limited b g) fun r => ok (r.2.1, r.2.2, r.1)

theorem turn_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (recover : U64) (n : sack.Next) (suits : Suits recover (senderOf g b tm) n) :
    ∃ o b' g', turn n b g recover = ok (b', g', o) ∧ Chosen (choose n (senderOf g b tm)) tm g b o b' g' := by
  cases n with
  | Recovery =>
    obtain ⟨o, b', g', run, c⟩ := next_in_recovery_spec r recover suits.1 suits.2
    exact ⟨o, b', g', by unfold turn; simp only; rw [run, bind_ok], c⟩
  | AfterTimeout =>
    obtain ⟨o, b', g', run, c⟩ := next_after_timeout_spec r recover suits.1 suits.2
    exact ⟨o, b', g', by unfold turn; simp only; rw [run, bind_ok], c⟩
  | Limited =>
    obtain ⟨o, b', g', run, c⟩ := next_limited_spec r
    exact ⟨o, b', g', by unfold turn; simp only; rw [run, bind_ok], c⟩

/-- The loop in terms of `turn`. -/
theorem transmit_loop_eq (b : Board) (g : Gen) (n : sack.Next) (recover : U64) (out : alloc.vec.Vec sack.Segment) (mss window pipe : U64) :
    sack.SackSender.transmit_loop b g n recover out mss window pipe =
      if mss ≤ window then
        Std.bind (window - mss) fun i =>
          if pipe ≤ i then
            Std.bind (turn n b g recover) fun r =>
              match r.2.2 with
              | none => ok (r.1, r.2.1, out)
              | some x =>
                Std.bind (pipe + x.size) fun p => Std.bind (alloc.vec.Vec.push out x) fun o =>
                  sack.SackSender.transmit_loop r.1 r.2.1 n recover o mss window p
          else ok (b, g, out)
      else ok (b, g, out) := by
  rw [sack.SackSender.transmit_loop.eq_def]
  cases n <;> rfl

/-- **The loop in Rust is the loop of the specification.** -/
theorem transmit_loop_spec (n : sack.Next) (recover mss window : U64) (tm : Option ℕ) :
    ∀ (k : ℕ) {g : Gen} {b : Board} (out : alloc.vec.Vec sack.Segment) (pipe : U64), Rep g b tm → Suits recover (senderOf g b tm) n →
      mss.val = (senderOf g b tm).smss → window.val = (senderOf g b tm).control.window → window.val < pipe.val + k →
      out.length + (senderOf g b tm).left ≤ Usize.max →
      ∃ b' g' out', sack.SackSender.transmit_loop b g n recover out mss window pipe = ok (b', g', out') ∧ Rep g' b' tm ∧
        Sender.loop (choose n) k pipe.val (senderOf g b tm) = (senderOf g' b' tm, (segmentsOf out').drop out.length) ∧
        (segmentsOf out').take out.length = segmentsOf out ∧ out.length ≤ out'.length ∧
        out'.length + (senderOf g' b' tm).left ≤ out.length + (senderOf g b tm).left := by
  intro k
  induction k with
  | zero =>
    intro g b out pipe r _ hm hw fuel _
    refine ⟨b, g, out, ?_, r, ?_, ?_, le_rfl, le_rfl⟩
    · rw [transmit_loop_eq]
      by_cases c : mss ≤ window
      · have c' : mss.val ≤ window.val := c
        obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := window) (y := mss) c')
        have no : ¬ pipe ≤ i := fun h => by have : pipe.val ≤ i.val := h; omega
        simp only [c, ↓reduceIte, hi, bind_ok, no]
      · simp only [c, ↓reduceIte]
    · simp [Sender.loop, segmentsOf]
    · simp [segmentsOf]
  | succ k ih =>
    intro g b out pipe r suits hm hw fuel room
    have stop : ∀ (_ : ¬ pipe.val + (senderOf g b tm).smss ≤ (senderOf g b tm).control.window),
        Sender.loop (choose n) (k + 1) pipe.val (senderOf g b tm) = (senderOf g b tm, (segmentsOf out).drop out.length) := fun h => by
      rw [Sender.loop, ite_eq_right h]; simp [segmentsOf]
    rw [transmit_loop_eq]
    by_cases c : mss ≤ window
    swap
    · have c' : ¬ mss.val ≤ window.val := c
      exact ⟨b, g, out, by simp only [c, ↓reduceIte], r, stop (by omega), by simp [segmentsOf], le_rfl, le_rfl⟩
    have c' : mss.val ≤ window.val := c
    obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := window) (y := mss) c')
    by_cases d : pipe ≤ i
    swap
    · have d' : ¬ pipe.val ≤ i.val := d
      exact ⟨b, g, out, by simp only [c, ↓reduceIte, hi, bind_ok, d], r, stop (by omega), by simp [segmentsOf], le_rfl, le_rfl⟩
    have d' : pipe.val ≤ i.val := d
    have go : pipe.val + (senderOf g b tm).smss ≤ (senderOf g b tm).control.window := by omega
    obtain ⟨o, b1, g1, ht, ch, r1, same⟩ := turn_spec r recover n suits
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := same rfl
      refine ⟨b1, g1, out, by simp only [c, ↓reduceIte, hi, bind_ok, d, ht], r1, ?_, by simp [segmentsOf], le_rfl, le_rfl⟩
      rw [Sender.loop, ite_eq_left go, ch]; simp [segmentsOf]
    | some x =>
      have ch : choose n (senderOf g b tm) = some (senderOf g1 b1 tm, segmentOf x) := ch
      have st := choose_step r.sound suits ch
      have big : 1 ≤ x.size.val := st.size
      have small : x.size.val ≤ (senderOf g b tm).smss := st.most
      have fewer := st.left
      obtain ⟨p, hp, pv⟩ := success (U64.add_spec (x := pipe) (y := x.size) (by scalar_tac))
      obtain ⟨o1, ho, ov⟩ := success (alloc.vec.Vec.push_spec out x (by have : out.val.length = out.length := rfl; omega))
      have len : o1.length = out.length + 1 := by simp [alloc.vec.Vec.length, ov]
      have sm : (senderOf g1 b1 tm).smss = (senderOf g b tm).smss := by unfold Sender.smss; rw [st.control]
      obtain ⟨b2, g2, o2, run, r2, eq, keep, le, tot⟩ := ih o1 p r1 (suits.keep st.control st.una) (by rw [sm]; exact hm)
        (by rw [st.control]; exact hw) (by omega) (by omega)
      have split : segmentsOf o1 = segmentsOf out ++ [segmentOf x] := by simp [segmentsOf, ov]
      have l1 : (segmentsOf out).length = out.length := by simp [segmentsOf, alloc.vec.Vec.length]
      have whole : segmentsOf o2 = segmentsOf out ++ segmentOf x :: (segmentsOf o2).drop o1.length := by
        conv_lhs => rw [← List.take_append_drop o1.length (segmentsOf o2), keep, split]
        simp
      refine ⟨b2, g2, o2, by simp only [c, ↓reduceIte, hi, bind_ok, d, ht, hp, ho, run], r2, ?_, ?_, by omega, by omega⟩
      · rw [Sender.loop, ite_eq_left go, ch]
        simp only
        rw [show pipe.val + (segmentOf x).size = p.val from pv.symm, eq]
        simp only [Prod.mk.injEq, true_and]
        conv_rhs => rw [whole, ← l1, List.drop_left]
      · conv_lhs => rw [whole, ← l1, List.take_left]

/-- The pipe that a loop starts with. -/
def startOf : sack.Next → Sender → Sender × List Segment
  | .Recovery => Sender.recoverMore
  | .AfterTimeout => Sender.refill
  | .Limited => Sender.limitedTransmit

/-- All octets below this one are taken as lost. -/
def presumedOf (recover : U64) : sack.Next → U64
  | .AfterTimeout => recover
  | _ => 0#u64

/-- The second part of SetPipe (). -/
def resentOf (b : Board) : sack.Next → U64
  | .Limited => 0#u64
  | _ => b.again

theorem transmit_eq (b : Board) (g : Gen) (n : sack.Next) (recover : U64) (out : alloc.vec.Vec sack.Segment) :
    sack.SackSender.transmit b g n recover out =
      Std.bind (tcp.TcpCongestionControl.cwnd_bytes g.control g.mss_bytes) fun w =>
        Std.bind (sack.SackSender.in_flight b g.highest_ack g.next_sequence g.mss_bytes (presumedOf recover n)) fun i =>
          sack.SackSender.transmit_loop b g n recover out g.mss_bytes w (core.num.U64.saturating_add i (resentOf b n)) := by
  cases n <;> simp only [sack.SackSender.transmit, bind_ok, lift, presumedOf, resentOf] <;> rfl

/-- **Set pipe and send.** `out` keeps what it had. -/
theorem transmit_spec {g : Gen} {b : Board} {tm : Option ℕ} (r : Rep g b tm) (n : sack.Next) (recover : U64)
    (suits : Suits recover (senderOf g b tm) n) (busy : n = .Recovery → (senderOf g b tm).mode ≠ .ordinary)
    (out : alloc.vec.Vec sack.Segment) (room : out.length + (senderOf g b tm).left ≤ Usize.max) :
    ∃ b' g' out', sack.SackSender.transmit b g n recover out = ok (b', g', out') ∧ Rep g' b' tm ∧
      startOf n (senderOf g b tm) = (senderOf g' b' tm, (segmentsOf out').drop out.length) ∧
      (segmentsOf out').take out.length = segmentsOf out ∧ out.length ≤ out'.length ∧
      out'.length + (senderOf g' b' tm).left ≤ out.length + (senderOf g b tm).left := by
  obtain ⟨w, hw, wv⟩ := Controller.window g.control g.mss_bytes r.ready
  have asc := r.sound.asc
  have sm : g.mss_bytes.val = (senderOf g b tm).smss := r.mss
  have start : startOf n (senderOf g b tm) = Sender.loop (choose n) (w.val + 1)
      (quiet g.mss_bytes.val (presumedOf recover n).val (Ring.view b.ranges) (holes g.next_sequence.val g.highest_ack.val (Ring.view b.ranges)) +
        (resentOf b n).val) (senderOf g b tm) := by
    cases n with
    | Recovery =>
      simp only [presumedOf, resentOf]
      rw [r.again, ite_eq_right (busy rfl), wv, sm]
      exact congrArg (fun p => Sender.loop Sender.nextSeg _ p _) (pipe_split asc)
    | AfterTimeout =>
      simp only [presumedOf, resentOf]
      rw [r.again, ite_eq_right suits.1, wv, sm, suits.2]
      exact congrArg (fun p => Sender.loop Sender.nextHole _ p _) (pipe_split asc)
    | Limited =>
      simp only [presumedOf, resentOf]
      rw [wv, sm]
      refine (congrArg (fun p => Sender.loop Sender.nextLimited _ p _) (pipe_split asc)).trans ?_
      rw [bare_above (le_refl _)]; rfl
  obtain ⟨f, hf, fv⟩ := in_flight_spec r.stands g.mss_bytes (presumedOf recover n)
  have pv := sat_add_val f (resentOf b n)
  rw [transmit_eq, hw, bind_ok, hf, bind_ok, start, ← fv]
  generalize resentOf b n = res at pv
  by_cases fits : f.val + res.val ≤ word
  · have pv' : (core.num.U64.saturating_add f res).val = f.val + res.val := by rw [pv]; simp only [sat]; omega
    rw [← pv']
    exact transmit_loop_spec n recover g.mss_bytes w tm (w.val + 1) out _ r suits sm wv (by omega) room
  · -- pipe is beyond every window: no loop makes a turn
    have pv' : (core.num.U64.saturating_add f res).val = word := by rw [pv]; simp only [sat]; omega
    have top : w.val ≤ word := by have := w.hBounds; simp only [word]; scalar_tac
    have pos : 0 < g.mss_bytes.val := sm ▸ r.sound.smss
    refine ⟨b, g, out, ?_, r, ?_, by simp [segmentsOf], le_rfl, le_rfl⟩
    · rw [transmit_loop_eq]
      by_cases c : g.mss_bytes ≤ w
      · have c' : g.mss_bytes.val ≤ w.val := c
        obtain ⟨i, hi, iv⟩ := success (U64.sub_spec (x := w) (y := g.mss_bytes) c')
        have no : ¬ core.num.U64.saturating_add f res ≤ i := fun h => by
          have : (core.num.U64.saturating_add f res).val ≤ i.val := h; omega
        simp only [c, ↓reduceIte, hi, bind_ok, no]
      · simp only [c, ↓reduceIte]
    · rw [Sender.loop, ite_eq_right (by have : w.val = (senderOf g b tm).control.window := wv; omega)]; simp [segmentsOf]

end SackProof
