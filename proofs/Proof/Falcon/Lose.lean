import Proof.Falcon.Window
import Proof.Falcon.Cc

/-!
# Packets that a Falcon sender finds lost

The code finds the packets one by one in the tree of departures. The specification goes through the whole window. Both pick the same
packets, in the order of the PSNs.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec

/-! ## Lists of packets -/

theorem change_getElem? (t : Nat → Packet → Bool) (f : Packet → Packet) (b : Nat) (ps : List Packet) (i : Nat) :
    (change t f b ps)[i]? = ps[i]?.map fun p => if p.place = .inFlight ∧ t (b + i) p then f p else p := by
  induction ps generalizing b i with
  | nil => simp [change]
  | cons p rest ih =>
    unfold change
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ]
      rw [ih, show b + 1 + i = b + (i + 1) by omega]

theorem change_length (t : Nat → Packet → Bool) (f : Packet → Packet) (b : Nat) (ps : List Packet) :
    (change t f b ps).length = ps.length := by
  induction ps generalizing b with
  | nil => rfl
  | cons p rest ih => unfold change; simp [ih]

theorem change_none {t : Nat → Packet → Bool} {f : Packet → Packet} {b : Nat} {ps : List Packet}
    (h : ∀ (i : Nat) (p : Packet), ps[i]? = some p → ¬ (p.place = .inFlight ∧ t (b + i) p = true)) : change t f b ps = ps := by
  apply List.ext_getElem?
  intro i
  rw [change_getElem?]
  rcases hp : ps[i]? with _ | p
  · rfl
  · simp only [Option.map_some, Option.some.injEq]; rw [ite_eq_right (h i p hp)]

theorem pick_none {t : Nat → Packet → Bool} {b : Nat} {ps : List Packet}
    (h : ∀ (i : Nat) (p : Packet), ps[i]? = some p → ¬ (p.place = .inFlight ∧ t (b + i) p = true)) : pick t b ps = [] := by
  induction ps generalizing b with
  | nil => rfl
  | cons p rest ih =>
    unfold pick
    rw [ite_eq_right (by simpa using h 0 p (by simp))]
    exact ih fun i q hq => by
      have := h (i + 1) q (by simpa using hq)
      rwa [show b + 1 + i = b + (i + 1) by omega]

theorem pick_step {t : Nat → Packet → Bool} {b i : Nat} {ps : List Packet} {p : Packet} (hp : ps[i]? = some p)
    (ht : p.place = .inFlight ∧ t (b + i) p = true)
    (hl : ∀ (j : Nat) (q : Packet), j < i → ps[j]? = some q → ¬ (q.place = .inFlight ∧ t (b + j) q = true)) :
    pick t b ps = p :: pick t (b + (i + 1)) (ps.drop (i + 1)) := by
  induction i generalizing b ps with
  | zero =>
    cases ps with
    | nil => simp at hp
    | cons a rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      conv => lhs; unfold pick
      rw [ite_eq_left (by simpa using ht)]
      simp
  | succ i ih =>
    cases ps with
    | nil => simp at hp
    | cons a rest =>
      conv => lhs; unfold pick
      rw [ite_eq_right (by simpa using hl 0 a (by omega) (by simp))]
      rw [ih (b := b + 1) (ps := rest) (by simpa using hp) (by rwa [show b + 1 + i = b + (i + 1) by omega]) (fun j q hj hq => by
        have := hl (j + 1) q (by omega) (by simpa using hq)
        rwa [show b + 1 + j = b + (j + 1) by omega])]
      rw [show b + 1 + (i + 1) = b + (i + 1 + 1) by omega]
      simp

/-! ## The parameters -/

structure Params (f : falcon.FalconConfig) (c : Config) : Prop where
  firstFcwnd : f.first_fcwnd_q16.val = c.firstFcwndQ16
  firstNcwnd : f.first_ncwnd_q16.val = c.firstNcwndQ16
  recovery : f.recovery = match c.recovery with | .distance => .Distance | .rackTlp => .RackTlp
  oooThreshold : f.ooo_threshold.val = c.oooThreshold
  rackFactor : f.rack_factor_q16.val = c.rackFactorQ16
  tlpFactor : f.tlp_factor_q16.val = c.tlpFactorQ16
  minTlp : f.min_tlp_ns.val = c.minTlpPtoNs
  txWindow : f.tx_window.val = c.txWindow
  rxWindow : f.rx_window.val = c.rxWindow
  arThreshold : f.ar_threshold_q16.val = c.arThresholdQ16
  arRate : f.ar_rate.val = c.arRate
  ackTimeout : f.ack_timeout_ns.val = c.ackTimeoutNs
  maxTimeouts : f.max_timeouts.val = c.maxTimeouts
  maxEarly : f.max_early.val = c.maxEarly
  rxPackets : f.rx_packets.val = c.rxPackets
  rxBytes : f.rx_bytes.val = c.rxBytes
  rxService : f.rx_service_bps.val = c.rxServiceBps

/-- What the sender needs of `Config.valid`. -/
structure TxConfig (c : Config) : Prop extends CcConfig c where
  packets : c.packets < 2 ^ 32
  firstFcwndLo : c.swift.minCwndQ16 ≤ c.firstFcwndQ16
  firstFcwndHi : c.firstFcwndQ16 ≤ c.swift.maxCwndPackets * SwiftSpec.Q16
  firstNcwndLo : SwiftSpec.Q16 ≤ c.firstNcwndQ16
  firstNcwndHi : c.firstNcwndQ16 ≤ c.swift.maxCwndPackets * SwiftSpec.Q16
  oooThreshold : c.oooThreshold < 128
  txWindow : 1 ≤ c.txWindow ∧ c.txWindow ≤ 1024
  arRate : c.arRate ≤ 15
  maxTimeouts : c.maxTimeouts < 2 ^ 32
  maxEarly : c.maxEarly < 2 ^ 32

/-! ## Whether a packet has used up its repetitions -/

def causeOf : falcon.Cause → FalconSpec.Cause
  | .Timeout => .timeout
  | .Early => .early
  | .Probe => .probe

section
variable {w : FalconWindow} {k base : Nat} {ps : List Packet} {t : Nat → Packet → Bool} {limit bound : U64}

/-- The packets that the code looks for are those that the test picks. -/
def Picks (base : Nat) (ps : List Packet) (t : Nat → Packet → Bool) (limit bound : Nat) : Prop :=
  ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place = .inFlight → (t (base + i) p = true ↔ base + i < limit ∧ p.sentNs ≤ bound)

theorem left_iff {ps' : List Packet} {n i : Nat} (hT : Picks base ps t limit.val bound.val)
    (hs : ∀ j, n ≤ j → ps'[j]? = ps[j]?) (hn : n ≤ i) (hl : base + i < limit.val) :
    Left base ps' bound.val (base + i) ↔ ∃ p, ps[i]? = some p ∧ p.place = .inFlight ∧ t (base + i) p = true := by
  unfold Left
  rw [show base + i - base = i by omega, hs i hn]
  constructor
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, h2, (hT i p h1 h2).mpr ⟨hl, h3⟩⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, h2, ((hT i p h1 h2).mp h3).2⟩

theorem usedUp_spec {f : falcon.FalconConfig} {c : Config} (hf : Params f c) (cause : falcon.Cause) (r : FalconRepeats) (p : Packet)
    (h1 : r.timeouts.val = p.timeouts) (h2 : r.early.val = p.early) :
    (match cause with
      | falcon.Cause.Timeout => ok (f.max_timeouts, r.timeouts)
      | falcon.Cause.Early => ok (f.max_early, r.early)
      | falcon.Cause.Probe => ok (f.max_early, r.early)) ⦃ m => decide (m.1 ≤ m.2) = p.usedUp c (causeOf cause) ⦄ := by
  have e1 := hf.maxTimeouts
  have e2 := hf.maxEarly
  cases cause <;> simp only [WP.spec_ok, causeOf, Packet.usedUp, reduceCtorEq, if_true, if_false, decide_eq_decide,
    UScalar.le_equiv] <;> omega

theorem used_up_loop_spec {f : falcon.FalconConfig} {c : Config} (hf : Params f c) (h : Holds w k base ps)
    (hb : bound.val < never) (cause : falcon.Cause) (hT : Picks base ps t limit.val bound.val) (n : Nat) (from1 : U64)
    (hfrom : from1.val = base + n) :
    falcon.used_up_loop bound f cause limit w.base w.next w.unacknowledged w.lost w.repeated w.open w.waiting w.departures w.repeats
      from1 ⦃ r => r = (pick t (base + n) (ps.drop n)).any (·.usedUp c (causeOf cause)) ⦄ := by
  unfold falcon.used_up_loop
  step with next_departed_spec h from1 limit bound hb (by omega) as ⟨o, ho⟩
  have hdrop : ∀ i, (ps.drop n)[i]? = ps[n + i]? := fun i => List.getElem?_drop
  cases o with
  | none =>
    dsimp only at ho ⊢
    rw [pick_none]
    · simp
    · intro i p hp hc
      rw [hdrop] at hp
      rw [Nat.add_assoc] at hc
      have hl := ((hT _ p hp hc.1).mp hc.2).1
      exact ho (base + (n + i)) (by omega) hl ((left_iff hT (n := n) (fun _ _ => rfl) (by omega) hl).mpr ⟨p, hp, hc.1, hc.2⟩)
  | some psn =>
    dsimp only at ho ⊢
    obtain ⟨o1, o2, o3, o4, o5⟩ := ho
    obtain ⟨i, hi⟩ : ∃ i, psn.val = base + (n + i) := ⟨psn.val - base - n, by omega⟩
    rw [hi] at o4
    obtain ⟨p, p1, p2, p3⟩ := (left_iff hT (n := n) (fun _ _ => rfl) (by omega) (by omega)).mp o4
    have hstep := pick_step (t := t) (b := base + n) (i := i) (ps := ps.drop n) (p := p) (by rw [hdrop]; exact p1)
      ⟨p2, by rw [Nat.add_assoc]; exact p3⟩ (by
        intro j q hj hq hc
        rw [hdrop] at hq
        rw [Nat.add_assoc] at hc
        exact o5 (base + (n + j)) (by omega) (by omega)
          ((left_iff hT (n := n) (fun _ _ => rfl) (by omega) (by omega)).mpr ⟨q, hq, hc.1, hc.2⟩))
    obtain ⟨r, r1, r2, r3⟩ := h.counts _ p p1 (by rw [p2]; exact fun hc => by cases hc)
    step with place_of_spec (w := w) h.places as ⟨pl, hpl⟩
    rw [hi] at hpl
    have hplen : pl.val < w.repeats.length := by rw [h.places, hpl]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    step as ⟨x, hx⟩
    have hxe : x = r := by
      rw [← hpl, List.getElem?_eq_getElem hplen, Option.some.injEq] at r1
      rw [hx]; exact r1
    subst hxe
    apply WP.spec_bind (usedUp_spec hf cause x p r2 r3)
    rintro ⟨most, count⟩ hm
    dsimp only at hm
    rw [hstep, List.any_cons, ← hm]
    change WP.spec (if most ≤ count then ok true else _) _
    split
    case isTrue hc => simp [hc]
    case isFalse hc =>
      have hbd := h.bound
      step as ⟨from2, hfrom2⟩
      have := used_up_loop_spec hf h hb cause hT (n + i + 1) from2 (by omega)
      apply WP.spec_mono this
      intro r hr
      rw [hr, List.drop_drop]
      simp [hc, show n + (i + 1) = n + i + 1 by omega, show base + n + (i + 1) = base + (n + i + 1) by omega]
termination_by ps.length - n
decreasing_by omega

/-! ## The packets are found lost -/

/-- The window after the packets below `n` have been looked at. -/
def lostBelow (base : Nat) (t : Nat → Packet → Bool) (cause : FalconSpec.Cause) (n : Nat) (ps : List Packet) : List Packet :=
  change (fun x p => decide (x < base + n) && t x p) (·.lose cause) base ps

theorem lostBelow_getElem? (cause : FalconSpec.Cause) (n i : Nat) :
    (lostBelow base t cause n ps)[i]? =
      ps[i]?.map fun p => if p.place = .inFlight ∧ i < n ∧ t (base + i) p = true then p.lose cause else p := by
  unfold lostBelow
  rw [change_getElem?]
  congr 1; funext p
  have : (base + i < base + n) ↔ i < n := by omega
  simp [this]

theorem lostBelow_length (cause : FalconSpec.Cause) (n : Nat) : (lostBelow base t cause n ps).length = ps.length := change_length _ _ _ _

theorem lostBelow_zero (cause : FalconSpec.Cause) : lostBelow base t cause 0 ps = ps := by
  apply change_none
  intro i p _ hc; simp at hc

/-- No more packets are picked: all are done. -/
theorem lostBelow_done (cause : FalconSpec.Cause) {n : Nat}
    (h : ∀ (i : Nat) (p : Packet), n ≤ i → ps[i]? = some p → ¬ (p.place = .inFlight ∧ t (base + i) p = true)) :
    lostBelow base t cause n ps = change t (·.lose cause) base ps := by
  apply List.ext_getElem?
  intro i
  rw [lostBelow_getElem?, change_getElem?]
  rcases hp : ps[i]? with _ | p
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    by_cases hi : i < n
    · simp [hi]
    · have := h i p (by omega) hp
      rw [ite_eq_right this, ite_eq_right (fun hc => hi hc.2.1)]

theorem lostBelow_step (cause : FalconSpec.Cause) {n i : Nat} {p : Packet} (hn : n ≤ i) (hp : ps[i]? = some p)
    (ht : p.place = .inFlight ∧ t (base + i) p = true)
    (hl : ∀ (j : Nat) (q : Packet), n ≤ j → j < i → ps[j]? = some q → ¬ (q.place = .inFlight ∧ t (base + j) q = true)) :
    (lostBelow base t cause n ps).set i (p.lose cause) = lostBelow base t cause (i + 1) ps := by
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp hp).1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, lostBelow_getElem?, lostBelow_getElem?, lostBelow_length]
  by_cases hj : i = j
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left hi, hp]
    simp only [Option.map_some, Option.some.injEq]
    rw [ite_eq_left ⟨ht.1, by omega, ht.2⟩]
  · rw [ite_eq_right hj]
    rcases hq : ps[j]? with _ | q
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      by_cases h1 : j < n
      · simp [h1, show j < i + 1 by omega]
      · by_cases h2 : j < i
        · have := hl j q (by omega) h2 hq
          rw [ite_eq_right (fun hc => h1 hc.2.1), ite_eq_right (fun hc => this ⟨hc.1, hc.2.2⟩)]
        · rw [ite_eq_right (fun hc => h1 hc.2.1), ite_eq_right (fun hc => by have := hc.2.1; omega)]

theorem lose_loop_spec {g : image.SwiftGenerator} {c : Config} {kc : Control} (hc : TxConfig c) (h0 : Holds w k base ps)
    (hb : bound.val < never) (cause : falcon.Cause) (hT : Picks base ps t limit.val bound.val) (now : U64) (n : Nat)
    (w1 : FalconWindow) (hw : Holds w1 k base (lostBelow base t (causeOf cause) n ps)) (hg : Controls g c kc)
    (hu : (pick t (base + n) (ps.drop n)).any (·.usedUp c (causeOf cause)) = false) (b : Bool) (from1 : U64)
    (hfrom : from1.val = base + n) :
    falcon.lose_loop bound g w1 b cause limit now from1 ⦃ g' w' b' =>
      Controls g' c ((pick t (base + n) (ps.drop n)).foldl (fun k p => k.onRepeat c (p.repeats + 1) now.val) kc) ∧ Keeps g g' ∧
      Holds w' k base (change t (·.lose (causeOf cause)) base ps) ∧
      b' = (b || (decide (causeOf cause = .probe) && !(pick t (base + n) (ps.drop n)).isEmpty)) ⦄ := by
  unfold falcon.lose_loop
  step with next_departed_spec hw from1 limit bound hb (by omega) as ⟨o, ho⟩
  have hdrop : ∀ i, (ps.drop n)[i]? = ps[n + i]? := fun i => List.getElem?_drop
  have hsame : ∀ j, n ≤ j → (lostBelow base t (causeOf cause) n ps)[j]? = ps[j]? := by
    intro j hj
    rw [lostBelow_getElem?]
    rcases ps[j]? with _ | p
    · rfl
    · simp only [Option.map_some, Option.some.injEq]; rw [ite_eq_right (fun hc => by have := hc.2.1; omega)]
  rw [lostBelow_length] at ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    have hnone : ∀ (i : Nat) (p : Packet), n ≤ i → ps[i]? = some p → ¬ (p.place = .inFlight ∧ t (base + i) p = true) := by
      intro i p hi hp hc
      have hl := ((hT _ p hp hc.1).mp hc.2).1
      exact ho (base + i) (by omega) hl ((left_iff hT hsame hi hl).mpr ⟨p, hp, hc.1, hc.2⟩)
    rw [pick_none (by
      intro i p hp hc
      rw [hdrop] at hp
      rw [Nat.add_assoc] at hc
      exact hnone _ p (by omega) hp hc)]
    simp only [WP.spec_ok]
    refine ⟨hg, ⟨rfl, rfl, rfl, rfl⟩, ?_, by simp⟩
    rw [← lostBelow_done _ hnone]; exact hw
  | some psn =>
    dsimp only at ho ⊢
    obtain ⟨o1, o2, o3, o4, o5⟩ := ho
    obtain ⟨i, hi⟩ : ∃ i, psn.val = base + (n + i) := ⟨psn.val - base - n, by omega⟩
    rw [hi] at o4
    obtain ⟨p, p1, p2, p3⟩ := (left_iff hT hsame (by omega) (by omega)).mp o4
    have hbefore : ∀ (j : Nat) (q : Packet), n ≤ j → j < n + i → ps[j]? = some q → ¬ (q.place = .inFlight ∧ t (base + j) q = true) := by
      intro j q h1 h2 hq hc
      exact o5 (base + j) (by omega) (by omega) ((left_iff hT hsame h1 (by omega)).mpr ⟨q, hq, hc.1, hc.2⟩)
    have hstep := pick_step (t := t) (b := base + n) (i := i) (ps := ps.drop n) (p := p) (by rw [hdrop]; exact p1)
      ⟨p2, by rw [Nat.add_assoc]; exact p3⟩ (by
        intro j q hj hq hc
        rw [hdrop] at hq
        rw [Nat.add_assoc] at hc
        exact hbefore _ q (by omega) (by omega) hq hc)
    rw [List.drop_drop, show n + (i + 1) = n + i + 1 by omega, show base + n + (i + 1) = base + (n + i + 1) by omega] at hstep
    rw [hstep, List.any_cons, Bool.or_eq_false_iff] at hu
    have hbd := h0.bound
    -- The counters do not overflow.
    obtain ⟨r, _, r2, r3⟩ := h0.counts _ p p1 (by rw [p2]; exact fun hc => by cases hc)
    have hmax : (p.lose (causeOf cause)).timeouts < 2 ^ 32 ∧ (p.lose (causeOf cause)).early < 2 ^ 32 := by
      have b1 : r.timeouts.val < 2 ^ 32 := r.timeouts.hBounds
      have b2 : r.early.val < 2 ^ 32 := r.early.hBounds
      have hu1 := hu.1
      have m1 := hc.maxTimeouts
      have m2 := hc.maxEarly
      unfold Packet.usedUp at hu1
      unfold Packet.lose
      dsimp only
      split <;> rename_i he
      · rw [ite_eq_left he] at hu1; simp at hu1; omega
      · rw [ite_eq_right he] at hu1; simp at hu1; omega
    have hlose : ∀ timeout, timeout = decide (causeOf cause = .timeout) → lose_packet w1 psn timeout ⦃ r =>
        r.1.val = p.repeats + 1 ∧ Holds r.2 k base (lostBelow base t (causeOf cause) (n + i + 1) ps) ∧
          r.2.repeats.length = w1.repeats.length ⦄ := by
      intro timeout hto
      have := lose_packet_spec hw (i := n + i) (p := p) (by rw [hsame _ (by omega)]; exact p1) p2 (causeOf cause) psn timeout hto hi hmax
      rwa [lostBelow_step _ (by omega) p1 ⟨p2, p3⟩ hbefore] at this
    -- The rest of the loop.
    have hrest : ∀ (count : U64) (w2 : FalconWindow) (b2 : Bool), count.val = p.repeats + 1 →
        Holds w2 k base (lostBelow base t (causeOf cause) (n + i + 1) ps) →
        b2 = (b || decide (causeOf cause = .probe)) →
        (do
          let g1 ← falcon_cc.on_repeat g count now
          let from2 ← psn + 1#u64
          falcon.lose_loop bound g1 w2 b2 cause limit now from2) ⦃ g' w' b' =>
        Controls g' c ((pick t (base + n) (ps.drop n)).foldl (fun k p => k.onRepeat c (p.repeats + 1) now.val) kc) ∧ Keeps g g' ∧
        Holds w' k base (change t (·.lose (causeOf cause)) base ps) ∧
        b' = (b || (decide (causeOf cause = .probe) && !(pick t (base + n) (ps.drop n)).isEmpty)) ⦄ := by
      intro count w2 b2 hcount hw2 hb2
      step with on_repeat_spec hg hc.toCcConfig count now as ⟨g1, hg1, hk1⟩
      rw [hcount] at hg1
      step as ⟨from2, hfrom2⟩
      have := lose_loop_spec hc h0 hb cause hT now (n + i + 1) w2 hw2 hg1 hu.2 b2 from2 (by omega)
      apply WP.spec_mono this
      rintro ⟨g', w', b'⟩ ⟨a1, a2, a3, a4⟩
      refine ⟨by rw [hstep]; exact a1, ?_, a3, ?_⟩
      · obtain ⟨k1, k2, k3, k4⟩ := hk1
        obtain ⟨l1, l2, l3, l4⟩ := a2
        exact ⟨l1.trans k1, l2.trans k2, l3.trans k3, l4.trans k4⟩
      · rw [a4, hb2, hstep]
        cases b <;> cases decide (causeOf cause = .probe) <;> simp
    cases cause <;> dsimp only
    · step with hlose true (by rfl) as ⟨count, w2, l1, l2, _⟩
      exact hrest count w2 b l1 l2 (by simp [causeOf])
    · step with hlose false (by rfl) as ⟨count, w2, l1, l2, _⟩
      exact hrest count w2 b l1 l2 (by simp [causeOf])
    · step with hlose false (by rfl) as ⟨count, w2, l1, l2, _⟩
      exact hrest count w2 true l1 l2 (by simp [causeOf])
termination_by ps.length - n
decreasing_by omega

end

end FalconProof
