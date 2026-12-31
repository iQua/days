import Proof.Falcon.Sender

/-!
# The timers of a Falcon sender
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec

variable {T k : Nat} {s : falcon.FalconSender} {c : Config} {m : FalconSpec.Sender}

/-- Time passes. -/
theorem Sends.later (h : Sends T s c k m) {T' : Nat} (h1 : T ≤ T') (h2 : T' ≤ SwiftSpec.maxSwiftTimeNs) : Sends T' s c k m :=
  { h with
    rackOld := by rcases h.rackOld with ho | ho <;> omega
    rackXmitLt := by rcases h.rackXmitLt with ho | ho <;> omega
    sent := fun i p a b => Nat.le_trans (h.sent i p a b) h1
    time := h2 }

/-! ## Packets are found lost -/

theorem lose_nothing {cause : FalconSpec.Cause} {t : Nat → Packet → Bool} {now : Nat}
    (h : ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → ¬ (p.place = .inFlight ∧ t (m.base + i) p = true)) :
    FalconSpec.lose c cause t now m = m := by
  unfold FalconSpec.lose
  rw [pick_none h, change_none h]
  simp

/-- The fields that a search for lost packets leaves as they were. -/
def OnlyLost (s s' : falcon.FalconSender) : Prop :=
  s' = { s with control := s'.control, window := s'.window, probe := s'.probe, failed := s'.failed }

theorem lose_spec (h : Sends T s c k m) (hc : TxConfig c) (cause : falcon.Cause) {t : Nat → Packet → Bool} {limit bound : U64}
    (now : U64) (hb : bound.val < never) (hT : Picks m.base m.packets t limit.val bound.val)
    (hp : causeOf cause = .probe → limit.val ≤ m.base + 1) :
    falcon.lose s cause limit bound now ⦃ s' => Sends T s' c k (FalconSpec.lose c (causeOf cause) t now.val m) ∧ OnlyLost s s' ⦄ := by
  unfold falcon.lose
  have hf := h.failed
  have hbase := h.window.baseEq
  split
  case isTrue hfail =>
    simp only [WP.spec_ok]
    refine ⟨?_, rfl⟩
    unfold FalconSpec.lose
    rw [ite_eq_left (by rw [← hf]; exact hfail)]
    exact h
  case isFalse hfail =>
  have hfail : m.failed = false := by rw [← hf]; simpa using hfail
  step with earliest_departure_spec h.window as ⟨e, he⟩
  split
  case isTrue hgt =>
    have hgt : bound.val < e.val := hgt
    simp only [WP.spec_ok]
    refine ⟨?_, rfl⟩
    rw [lose_nothing]
    · exact h
    · intro i p hp1 hc1
      have h1 := (he m.packets.length (Nat.le_refl _)).1 i p (List.getElem?_eq_some_iff.mp hp1).1 hp1 hc1.1
      have h2 := ((hT i p hp1 hc1.1).mp hc1.2).2
      omega
  case isFalse _ =>
  unfold falcon.used_up
  have hused := used_up_loop_spec (n := 0) h.params h.window hb cause hT s.window.base (by omega)
  simp only [Nat.add_zero, List.drop_zero] at hused
  step with hused as ⟨u, hu⟩
  split
  case isTrue huse =>
    simp only [WP.spec_ok]
    refine ⟨?_, rfl⟩
    unfold FalconSpec.lose
    dsimp only
    rw [ite_eq_right (by rw [hfail]; simp), ite_eq_left (by rw [← hu]; exact huse)]
    exact { h with failed := rfl }
  case isFalse huse =>
    have hun : (pick t m.base m.packets).any (·.usedUp c (causeOf cause)) = false := by rw [← hu]; simpa using huse
    have hloop := lose_loop_spec hc h.window hb cause hT now 0 s.window (by rw [lostBelow_zero]; exact h.window) h.control
      (by simpa using hun) s.probe s.window.base (by omega)
    simp only [Nat.add_zero, List.drop_zero] at hloop
    apply WP.spec_bind hloop
    rintro ⟨g', w', b'⟩ ⟨hg', ⟨k1, k2, k3, k4⟩, hw', hb'⟩
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    refine ⟨?_, rfl⟩
    have hspec : FalconSpec.lose c (causeOf cause) t now.val m =
        { m with
          packets := change t (·.lose (causeOf cause)) m.base m.packets
          control := (pick t m.base m.packets).foldl (fun k p => k.onRepeat c (p.repeats + 1) now.val) m.control } := by
      unfold FalconSpec.lose
      dsimp only
      rw [ite_eq_right (by rw [hfail]; simp), ite_eq_right (by rw [hun]; simp)]
    rw [hspec]
    have hget : ∀ {i : Nat} {q : Packet}, (change t (·.lose (causeOf cause)) m.base m.packets)[i]? = some q →
        ∃ p, m.packets[i]? = some p ∧
          ((p.place = .inFlight ∧ t (m.base + i) p = true ∧ q = p.lose (causeOf cause)) ∨
            (¬ (p.place = .inFlight ∧ t (m.base + i) p = true) ∧ q = p)) := by
      intro i q hq
      rw [change_getElem?] at hq
      rcases hp1 : m.packets[i]? with _ | p
      · rw [hp1] at hq; cases hq
      · rw [hp1] at hq
        simp only [Option.map_some, Option.some.injEq] at hq
        refine ⟨p, rfl, ?_⟩
        split at hq
        case isTrue ht => exact .inl ⟨ht.1, ht.2, hq.symm⟩
        case isFalse ht => exact .inr ⟨ht, hq.symm⟩
    obtain ⟨R, r1, r2⟩ := h.rack
    -- A probe is the base.
    have hzero : causeOf cause = .probe → ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place = .inFlight →
        t (m.base + i) p = true → i = 0 := by
      intro hcp i p hp1 hp2 hp3
      have h1 := ((hT i p hp1 hp2).mp hp3).1
      have h2 := hp hcp
      omega
    have hsome : causeOf cause = .probe → (pick t m.base m.packets).isEmpty = false →
        ∃ p, m.packets[0]? = some p ∧ p.place = .inFlight ∧ t m.base p = true := by
      intro hcp hne
      by_contra hno
      rw [pick_none] at hne
      · simp at hne
      · intro i p hp1 hc1
        have hi := hzero hcp i p hp1 hc1.1 hc1.2
        subst hi
        exact hno ⟨p, hp1, hc1.1, hc1.2⟩
    constructor
    case params => exact h.params
    case packets => exact h.packets
    case control => exact hg'
    case window => exact hw'
    case room => exact h.room
    case next => show m.base + (change _ _ _ _).length ≤ _; rw [change_length]; exact h.next
    case probe =>
      intro i q pr hq hqw
      show pr = (b' && decide (i = 0))
      rw [hb']
      obtain ⟨p, hp1, ⟨a1, a2, rfl⟩ | ⟨a1, rfl⟩⟩ := hget hq
      · have hpr : pr = (causeOf cause == .probe) := by
          have : (p.lose (causeOf cause)).place = .waiting (causeOf cause == .probe) := rfl
          rw [this] at hqw; injection hqw with hqw; exact hqw.symm
        by_cases hcp : causeOf cause = .probe
        · have hi := hzero hcp i p hp1 a1 a2
          have hne : (pick t m.base m.packets).isEmpty = false := by
            subst hi
            rw [pick_step hp1 ⟨a1, a2⟩ (fun j q hj => absurd hj (by omega))]; rfl
          rw [hpr, hcp, hi, hne]; simp
        · have : (s.probe && decide (i = 0)) = false := by
            by_contra hx
            have hx : (s.probe && decide (i = 0)) = true := by simpa using hx
            rw [Bool.and_eq_true] at hx
            obtain ⟨q, q1, q2⟩ := h.probeOff hx.1
            have hi : i = 0 := by simpa using hx.2
            subst hi
            rw [hp1] at q1; injection q1 with q1; subst q1; exact q2 a1
          rw [hpr]
          simp only [hcp, decide_false, Bool.false_and, Bool.or_false, this]
          simpa using hcp
      · have h1 := h.probe i q pr hp1 hqw
        rw [h1]
        by_cases hi : i = 0
        · subst hi
          by_cases hcp : causeOf cause = .probe ∧ (pick t m.base m.packets).isEmpty = false
          · obtain ⟨p, p1, p2, _⟩ := hsome hcp.1 hcp.2
            rw [hp1] at p1; injection p1 with p1; subst p1
            rw [hqw] at p2; cases p2
          · have : (decide (causeOf cause = .probe) && !(pick t m.base m.packets).isEmpty) = false := by
              by_contra hx
              have hx : (decide (causeOf cause = .probe) && !(pick t m.base m.packets).isEmpty) = true := by simpa using hx
              rw [Bool.and_eq_true] at hx
              exact hcp ⟨by simpa using hx.1, by simpa using hx.2⟩
            rw [this, Bool.or_false]
        · simp [hi]
    case probeOff =>
      intro hb1
      have hb1 : b' = true := hb1
      rw [hb', Bool.or_eq_true] at hb1
      show ∃ q, (change _ _ _ _)[0]? = some q ∧ _
      rcases hb1 with hb1 | hb1
      · obtain ⟨p, p1, p2⟩ := h.probeOff hb1
        refine ⟨p, ?_, p2⟩
        rw [change_getElem?, p1]
        simp only [Option.map_some, Option.some.injEq]
        rw [ite_eq_right (fun hx => p2 hx.1)]
      · rw [Bool.and_eq_true] at hb1
        obtain ⟨p, p1, p2, p3⟩ := hsome (by simpa using hb1.1) (by simpa using hb1.2)
        refine ⟨p.lose (causeOf cause), ?_, fun hx => by cases hx⟩
        rw [change_getElem?, p1]
        simp only [Option.map_some, Option.some.injEq]
        rw [ite_eq_left ⟨p2, by simpa using p3⟩]
    case rack =>
      refine ⟨R, r1, fun i q hq ha => ?_⟩
      obtain ⟨p, hp1, ⟨a1, a2, rfl⟩ | ⟨a1, rfl⟩⟩ := hget hq
      · rw [ite_eq_right (fun hx => by cases hx.1)]; rfl
      · exact r2 i q hp1 ha
    case rackLimit => exact h.rackLimit
    case rackSent => exact h.rackSent
    case rackOld => exact h.rackOld
    case rackXmit => exact h.rackXmit
    case rackXmitLt => exact h.rackXmitLt
    case tlp => exact h.tlp
    case lastActivity => exact h.lastActivity
    case sent =>
      intro i q hq hqf
      obtain ⟨p, hp1, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := hget hq
      · cases hqf
      · exact h.sent i q hp1 hqf
    case departures => exact h.departures
    case lastSend => show g'.last_send_ns.val = _; rw [k1]; exact h.lastSend
    case hasSent => show g'.has_sent = _; rw [k2]; exact h.hasSent
    case probed => exact h.probed
    case failed => show s.failed = m.failed; exact hf
    case time => exact h.time

/-- The packets below `limit` that left at `sent` or before, `wait` or more ago. -/
theorem lose_overdue_spec (h : Sends T s c k m) (hc : TxConfig c) (cause : falcon.Cause) {t : Nat → Packet → Bool}
    {limit sent wait : U64} (now : U64) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs)
    (hT : ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place = .inFlight →
      (t (m.base + i) p = true ↔ m.base + i < limit.val ∧ p.sentNs ≤ sent.val ∧ p.sentNs + wait.val ≤ now.val))
    (hp : causeOf cause = .probe → limit.val ≤ m.base + 1) :
    falcon.lose_overdue s cause limit sent wait now ⦃ s' =>
      Sends T s' c k (FalconSpec.lose c (causeOf cause) t now.val m) ∧ OnlyLost s s' ⦄ := by
  unfold falcon.lose_overdue
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  split
  case isTrue hle =>
    have hle : wait.val ≤ now.val := hle
    step as ⟨latest, hlatest⟩
    refine WP.spec_bind (Pₘ := fun b : U64 => b.val = min sent.val (now.val - wait.val)) ?_ ?_
    · split
      case isTrue h1 =>
        have h1 : sent.val < latest.val := h1
        simp only [WP.spec_ok]; omega
      case isFalse h1 =>
        have h1 : ¬ sent.val < latest.val := h1
        simp only [WP.spec_ok]; omega
    intro bound hbound
    apply lose_spec h hc cause now (by unfold never; omega) _ hp
    intro i p hp1 hp2
    rw [hT i p hp1 hp2, hbound]
    omega
  case isFalse hgt =>
    have hgt : ¬ wait.val ≤ now.val := hgt
    simp only [WP.spec_ok]
    refine ⟨?_, rfl⟩
    rw [lose_nothing]
    · exact h
    · intro i p hp1 hc1
      have := ((hT i p hp1 hc1.1).mp hc1.2).2.2
      omega

/-! ## When the probe is due -/

theorem sat_add (a b : U64) : (core.num.U64.saturating_add a b).val = min (a.val + b.val) never := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, UScalar.max]
  unfold never
  rw [Nat.min_comm]
  exact Nat.mod_eq_of_lt (by have := Nat.min_le_left (a.val + b.val) (2 ^ 64 - 1); simp only [UScalar.val] at this; omega)

/-- The time of the probe in 64 bits. -/
theorem probe_due_ns_spec (h : Sends T s c k m) :
    falcon.probe_due_ns s ⦃ r => r.map (·.val) = (tlpDueNs c m).map (min · never) ⦄ := by
  unfold falcon.probe_due_ns tlpDueNs
  have hrec := h.params.recovery
  have h1 := h.control.hasSample
  have h2 := h.probed
  have h3 := h.window.baseEq
  have h4 := h.window.nextEq
  have h5 := h.lastActivity
  have h6 := h.tlp
  rcases hr : c.recovery with _ | _ <;> rw [hr] at hrec <;> rw [hrec]
  · simp
  · simp only [bind_ok, if_true]
    rw [h1, h2]
    by_cases hs : m.control.hasSample = true
    · by_cases hp : m.probed = true
      · simp [hs, hp]
      · have hp : m.probed = false := by simpa using hp
        have hne : (s.window.base < s.window.next) ↔ m.packets ≠ [] := by
          rw [← List.length_pos_iff]
          show s.window.base.val < s.window.next.val ↔ _
          omega
        by_cases hq : m.packets = []
        · have : ¬ (s.window.base < s.window.next) := fun hx => (hne.mp hx) hq
          simp [hs, hp, hq, this]
        · have : s.window.base < s.window.next := hne.mpr hq
          simp only [hs, hp, hr, this, lift, bind_ok, if_true, Bool.false_eq_true, if_false, WP.spec_ok, Bool.not_false, ne_eq, hq,
            not_false_eq_true, and_self, Option.map_some, Option.some.injEq]
          rw [sat_add, h5, h6]
          omega
    · have hs : m.control.hasSample = false := by simpa using hs
      simp [hs]

/-! ## The timers -/

/-- The timers of RACK, as the test of the specification sees them. -/
theorem rack_test (h : Sends T s c k m) {now : Nat} (hnow : now < never) (i : Nat) (p : Packet) (hp : m.packets[i]? = some p)
    (hf : p.place = .inFlight) : p.rackDueNs.any (· ≤ now) = true ↔
      m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val ∧ p.sentNs + s.rack_rto_ns.val ≤ now := by
  obtain ⟨R, r1, r2⟩ := h.rack
  rw [r2 i p hp (by rw [hf]; exact fun hc => by cases hc), r1]
  by_cases hx : p.place = .inFlight ∧ m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val
  · rw [ite_eq_left hx]
    simp only [Option.any_some, decide_eq_true_eq, hx.2.1, hx.2.2, true_and]
    omega
  · rw [ite_eq_right hx]
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    exact fun hy => hx ⟨hf, hy.1, hy.2.1⟩

theorem lose_base {cause : FalconSpec.Cause} {t : Nat → Packet → Bool} {now : Nat} :
    (FalconSpec.lose c cause t now m).base = m.base := by
  unfold FalconSpec.lose
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- **The timers.** -/
theorem on_timer_spec (h : Sends T s c k m) (hc : TxConfig c) (stop : Nat) (now : U64) (hT : T ≤ now.val)
    (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) :
    falcon.on_timer s now ⦃ s' => Sends now.val s' c k (onTimer c m stop now.val) ⦄ := by
  unfold falcon.on_timer
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have hnv : now.val < never := by unfold never; omega
  rw [max_time, bind_ok]
  split
  case isTrue hgt =>
    have : (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < now.val := hgt
    rw [max_time_val] at this; omega
  case isFalse _ =>
  have h := h.later hT hnow
  step with probe_due_ns_spec h as ⟨o, ho⟩
  refine WP.spec_bind (Pₘ := fun b : Bool => b = (tlpDueNs c m).any (· ≤ now.val)) ?_ ?_
  · rcases htlp : tlpDueNs c m with _ | d
    · rw [htlp] at ho
      cases o with
      | none => simp
      | some x => simp at ho
    · rw [htlp] at ho
      cases o with
      | none => simp at ho
      | some x =>
        simp only [Option.map_some, Option.some.injEq] at ho
        simp only [WP.spec_ok, Option.any_some, decide_eq_decide]
        show x.val ≤ now.val ↔ d ≤ now.val
        omega
  intro due hdue
  step with lose_overdue_spec h hc .Early (t := fun _ p => p.rackDueNs.any (· ≤ now.val)) (limit := s.rack_limit)
    (sent := s.rack_sent_ns) (wait := s.rack_rto_ns) now hnow (fun i p hp hf => rack_test h hnv i p hp hf)
    (fun hx => by cases hx) as ⟨s1, h1, o1⟩
  step with lose_overdue_spec h1 hc .Timeout (t := fun _ p => decide (rtoDueNs m p ≤ now.val)) (limit := s1.window.next)
    (sent := now) (wait := s.control.rto_ns) now hnow (by
      intro i p hp hf
      have a1 := h1.sent i p hp hf
      have a2 := h1.window.nextEq
      have a3 := (List.getElem?_eq_some_iff.mp hp).1
      have a4 := h.control.rto
      unfold rtoDueNs
      rw [decide_eq_true_eq, a4]
      omega) (fun hx => by cases hx) as ⟨s2, h2, o2⟩
  unfold onTimer
  dsimp only
  rw [← hdue]
  have hsettle : ∀ {s' : falcon.FalconSender} {m' : FalconSpec.Sender}, Sends now.val s' c k m' →
      Sends now.val s' c k (settle c now.val stop m') := fun h => { h with }
  split
  case isTrue hd =>
    have hbase := h2.window.baseEq
    have hbd := h2.window.bound
    step as ⟨l, hl⟩
    have hb2 : (FalconSpec.lose c (causeOf .Timeout) (fun _ p => decide (rtoDueNs m p ≤ now.val)) now.val
        (FalconSpec.lose c (causeOf .Early) (fun _ p => p.rackDueNs.any (· ≤ now.val)) now.val m)).base = m.base := by
      rw [lose_base, lose_base]
    step with lose_spec h2 hc .Probe (t := fun psn _ => decide (psn = m.base)) (limit := l) (bound := now) now hnv (by
      intro i p hp hf
      have a1 := h2.sent i p hp hf
      rw [decide_eq_true_eq, hb2]
      rw [hb2] at hbase
      omega) (fun _ => by omega) as ⟨s3, h3, o3⟩
    exact hsettle { h3 with probed := rfl }
  case isFalse hd =>
    simp only [WP.spec_ok]
    exact hsettle h2

/-! ## When the timers must run next -/

theorem earliest_mem {l : List Nat} {d : Nat} (h : earliest l = some d) : d ∈ l ∧ ∀ x ∈ l, d ≤ x := by
  cases l with
  | nil => simp [earliest] at h
  | cons a rest =>
    unfold earliest at h
    injection h with h
    have key : ∀ (l : List Nat) (a : Nat), (l.foldl min a ∈ a :: l) ∧ ∀ x ∈ a :: l, l.foldl min a ≤ x := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons b l ih =>
        intro a
        obtain ⟨i1, i2⟩ := ih (min a b)
        simp only [List.foldl_cons]
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.mp i1 with i1 | i1
          · rw [i1]
            rcases Nat.le_total a b with hab | hab
            · rw [Nat.min_eq_left hab]; simp
            · rw [Nat.min_eq_right hab]; simp
          · simp [i1]
        · intro x hx
          have hm := i2 (min a b) (by simp)
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact i2 x (by simp [hx])
    rw [← h]; exact key rest a

theorem earliest_none {l : List Nat} (h : earliest l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a rest => simp [earliest] at h

/-- The times at which something is due. -/
def Due (c : Config) (m : FalconSpec.Sender) (x : Nat) : Prop :=
  (∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧ (x = p.sentNs + m.control.rtoNs ∨ p.rackDueNs = some x)) ∨
    tlpDueNs c m = some x

theorem due_mem (x : Nat) :
    x ∈ (m.packets.filter (·.place == .inFlight)).map (rtoDueNs m) ++ (m.packets.filter (·.place == .inFlight)).filterMap (·.rackDueNs) ++
      (tlpDueNs c m).toList ↔ Due c m x := by
  unfold Due rtoDueNs
  simp only [List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter, Option.mem_toList, beq_iff_eq]
  constructor
  · rintro ((⟨p, ⟨hp, hf⟩, hx⟩ | ⟨p, ⟨hp, hf⟩, hx⟩) | hx)
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      exact .inl ⟨i, p, hi, hf, .inl hx.symm⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      exact .inl ⟨i, p, hi, hf, .inr hx⟩
    · exact .inr hx
  · rintro (⟨i, p, hi, hf, hx | hx⟩ | hx)
    · exact .inl (.inl ⟨p, ⟨List.mem_of_getElem? hi, hf⟩, hx.symm⟩)
    · exact .inl (.inr ⟨p, ⟨List.mem_of_getElem? hi, hf⟩, hx⟩)
    · exact .inr hx

/-- **The next time of the timers.** A time that does not fit in 64 bits never comes. -/
theorem due_ns_spec (h : Sends T s c k m) :
    falcon.due_ns s ⦃ r => r.map (·.val) = (dueNs c m).filter (fun d => decide (d < never)) ⦄ := by
  unfold falcon.due_ns dueNs
  have hf := h.failed
  rw [hf]
  split
  case isTrue => simp
  case isFalse =>
  dsimp only
  have hbase := h.window.baseEq
  have hrto := h.control.rto
  obtain ⟨R, r1, r2⟩ := h.rack
  -- One number that is at most `t` exactly if something is due at `t`.
  have finish : ∀ D : U64, (∀ t, t < never → (D.val ≤ t ↔ ∃ x, Due c m x ∧ x ≤ t)) →
      (if D = core.num.U64.MAX then ok none else ok (some D) : Result (Option U64)) ⦃ r => r.map (·.val) =
        (earliest ((m.packets.filter (·.place == .inFlight)).map (rtoDueNs m) ++
          (m.packets.filter (·.place == .inFlight)).filterMap (·.rackDueNs) ++ (tlpDueNs c m).toList)).filter
            (fun d => decide (d < never)) ⦄ := by
    intro D hD
    have hmax : (core.num.U64.MAX).val = never := rfl
    have hDle : D.val ≤ never := by have := D.hBounds; unfold never; simp at this; omega
    rcases he : earliest _ with _ | d
    · have hl := earliest_none he
      have hnone : ¬ D.val < never := by
        intro hlt
        obtain ⟨x, hx, _⟩ := (hD D.val hlt).mp (Nat.le_refl _)
        rw [← due_mem, hl] at hx
        simp at hx
      rw [ite_eq_left (UScalar.eq_of_val_eq (by omega))]
      simp
    · obtain ⟨e1, e2⟩ := earliest_mem he
      rw [due_mem] at e1
      by_cases hd : d < never
      · have h1 := (hD d hd).mpr ⟨d, e1, Nat.le_refl _⟩
        obtain ⟨x, hx, hxd⟩ := (hD D.val (by omega)).mp (Nat.le_refl _)
        have h2 := e2 x ((due_mem x).mpr hx)
        rw [ite_eq_right (fun hx => by rw [hx] at h1; omega)]
        simp only [WP.spec_ok, Option.map_some, Option.filter_some, hd, decide_true, if_true, Option.some.injEq]
        omega
      · have hnone : ¬ D.val < never := by
          intro hlt
          obtain ⟨x, hx, hxd⟩ := (hD D.val hlt).mp (Nat.le_refl _)
          have h2 := e2 x ((due_mem x).mpr hx)
          omega
        rw [ite_eq_left (UScalar.eq_of_val_eq (by omega))]
        simp [Option.filter, hd]
  step with earliest_departure_spec h.window as ⟨e, he⟩
  obtain ⟨he1, he2⟩ := he _ (Nat.le_refl _)
  have hflying : ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place = .inFlight → e.val ≤ p.sentNs ∧ p.sentNs < never :=
    fun i p a b => ⟨he1 i p (List.getElem?_eq_some_iff.mp a).1 a b, h.window.time i p a b⟩
  have hrackDue : ∀ (i : Nat) (p : Packet) (x : Nat), m.packets[i]? = some p → p.place = .inFlight → (p.rackDueNs = some x ↔
      m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val ∧ x = p.sentNs + R) := by
    intro i p x a b
    rw [r2 i p a (by rw [b]; exact fun hc => by cases hc)]
    by_cases hx : p.place = .inFlight ∧ m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val
    · rw [ite_eq_left hx]; simp only [Option.some.injEq, hx.2.1, hx.2.2, true_and]; exact eq_comm
    · rw [ite_eq_right hx]
      simp only [reduceCtorEq, false_iff]
      exact fun hy => hx ⟨b, hy.1, hy.2.1⟩
  have hnev : (NOT_IN_FLIGHT).val = never := not_in_flight_val
  -- The timeouts and the timers of RACK.
  refine WP.spec_bind (Pₘ := fun r => r.1 = s.control ∧ r.2.1 = s.window ∧ ∀ t, t < never → (r.2.2.val ≤ t ↔
      ∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
        (p.sentNs + m.control.rtoNs ≤ t ∨ ∃ x, p.rackDueNs = some x ∧ x ≤ t))) ?_ ?_
  · split
    case isFalse heq =>
      have heq : e = NOT_IN_FLIGHT := UScalar.eq_of_val_eq (by simpa using heq)
      simp only [WP.spec_ok]
      refine ⟨by simp, by simp, fun t ht => ?_⟩
      have hmax : (core.num.U64.MAX).val = never := rfl
      rw [hmax]
      constructor
      · intro hx; omega
      · rintro ⟨i, p, a, b, _⟩
        have := hflying i p a b
        rw [heq, hnev] at this
        omega
    case isTrue hne =>
      have hne : e.val ≠ never := by
        intro hx
        have : e = NOT_IN_FLIGHT := UScalar.eq_of_val_eq (by rw [hx, hnev])
        simp [this] at hne
      obtain ⟨i0, p0, a0, b0, c0, d0⟩ : ∃ (i : Nat) (p : Packet), i < m.packets.length ∧ m.packets[i]? = some p ∧
          p.place = .inFlight ∧ p.sentNs = e.val := by
        rcases he2 with hx | hx
        · exact absurd hx hne
        · exact hx
      simp only [lift, bind_ok]
      have hd1 : (core.num.U64.saturating_add e s.control.rto_ns).val = min (e.val + m.control.rtoNs) never := by
        rw [sat_add, hrto]
      have hfirst : ∀ t, t < never → ((∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
          p.sentNs + m.control.rtoNs ≤ t) ↔ e.val + m.control.rtoNs ≤ t) := by
        intro t _
        constructor
        · rintro ⟨i, p, a, b, hx⟩; have := (hflying i p a b).1; omega
        · intro hx; exact ⟨i0, p0, b0, c0, by omega⟩
      have hsplit : ∀ t, (∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
          (p.sentNs + m.control.rtoNs ≤ t ∨ ∃ x, p.rackDueNs = some x ∧ x ≤ t)) ↔
          (∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧ p.sentNs + m.control.rtoNs ≤ t) ∨
          (∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧ m.base + i < s.rack_limit.val ∧
            p.sentNs ≤ s.rack_sent_ns.val ∧ p.sentNs + R ≤ t) := by
        intro t
        constructor
        · rintro ⟨i, p, a, b, hx | ⟨x, hx, hxt⟩⟩
          · exact .inl ⟨i, p, a, b, hx⟩
          · obtain ⟨y1, y2, y3⟩ := (hrackDue i p x a b).mp hx
            exact .inr ⟨i, p, a, b, y1, y2, by omega⟩
        · rintro (⟨i, p, a, b, hx⟩ | ⟨i, p, a, b, y1, y2, y3⟩)
          · exact ⟨i, p, a, b, .inl hx⟩
          · exact ⟨i, p, a, b, .inr ⟨_, (hrackDue i p _ a b).mpr ⟨y1, y2, rfl⟩, y3⟩⟩
      -- Without a timer of RACK.
      have hplain : (∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place = .inFlight → m.base + i < s.rack_limit.val →
          ¬ p.sentNs ≤ s.rack_sent_ns.val) → ∀ t, t < never → ((core.num.U64.saturating_add e s.control.rto_ns).val ≤ t ↔
            ∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
              (p.sentNs + m.control.rtoNs ≤ t ∨ ∃ x, p.rackDueNs = some x ∧ x ≤ t)) := by
        intro hno t ht
        rw [hsplit, hfirst t ht, hd1]
        constructor
        · intro hx; left; omega
        · rintro (hx | ⟨i, p, a, b, y1, y2, _⟩)
          · omega
          · exact absurd y2 (hno i p a b y1)
      refine WP.spec_bind (Pₘ := fun r : U64 => ∀ t, t < never → (r.val ≤ t ↔
          ∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
            (p.sentNs + m.control.rtoNs ≤ t ∨ ∃ x, p.rackDueNs = some x ∧ x ≤ t))) ?_ ?_
      · split
        case isFalse h1 =>
          have h1 : ¬ s.window.base.val < s.rack_limit.val := h1
          simp only [WP.spec_ok]
          exact hplain (fun i p _ _ hx => by omega)
        case isTrue h1 =>
          have h1 : s.window.base.val < s.rack_limit.val := h1
          split
          case isFalse h2 =>
            have h2 : ¬ e.val ≤ s.rack_sent_ns.val := h2
            simp only [WP.spec_ok]
            exact hplain (fun i p a b _ => by have := (hflying i p a b).1; omega)
          case isTrue h2 =>
            step with earliest_departure_below_spec h.window s.rack_limit (by omega) as ⟨v, hv⟩
            obtain ⟨v1, v2⟩ := hv
            split
            case isFalse h3 =>
              have h3 : ¬ v.val ≤ s.rack_sent_ns.val := h3
              simp only [WP.spec_ok]
              exact hplain (fun i p a b hx => by have := v1 i p (by omega) a b; omega)
            case isTrue h3 =>
              have h3 : v.val ≤ s.rack_sent_ns.val := h3
              have hsmax : s.rack_sent_ns.val < never := by
                rcases h.rackOld with ho | ho
                · omega
                · have := h.time; have : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl; unfold never; omega
              obtain ⟨i1, p1, a1, b1, c1, d1⟩ : ∃ (i : Nat) (p : Packet), i < s.rack_limit.val - m.base ∧ m.packets[i]? = some p ∧
                  p.place = .inFlight ∧ p.sentNs = v.val := by
                rcases v2 with hx | hx
                · omega
                · exact hx
              clear v2 he2
              have hr1 : (core.num.U64.saturating_add v s.rack_rto_ns).val = min (v.val + R) never := by
                rw [sat_add, r1]; omega
              have hsecond : ∀ t, t < never → ((∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
                  m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val ∧ p.sentNs + R ≤ t) ↔ v.val + R ≤ t) := by
                intro t _
                constructor
                · rintro ⟨i, p, a, b, y1, _, y3⟩; have := v1 i p (by omega) a b; omega
                · intro hx; exact ⟨i1, p1, b1, c1, by omega, by omega, by omega⟩
              split
              case isTrue h4 =>
                have h4 : (core.num.U64.saturating_add v s.rack_rto_ns).val < (core.num.U64.saturating_add e s.control.rto_ns).val := h4
                simp only [WP.spec_ok]
                intro t ht
                rw [hsplit, hfirst t ht, hsecond t ht]
                omega
              case isFalse h4 =>
                have h4 : ¬ (core.num.U64.saturating_add v s.rack_rto_ns).val < (core.num.U64.saturating_add e s.control.rto_ns).val := h4
                simp only [WP.spec_ok]
                intro t ht
                rw [hsplit, hfirst t ht, hsecond t ht]
                omega
      · intro r hr
        simp only [WP.spec_ok]
        exact ⟨by simp, by simp, hr⟩
  rintro ⟨g, w, due⟩ ⟨rfl, rfl, hdue⟩
  dsimp only at hdue ⊢
  apply WP.spec_bind (probe_due_ns_spec h)
  intro o ho
  refine WP.spec_bind (Pₘ := fun D : U64 => ∀ t, t < never → (D.val ≤ t ↔ ∃ x, Due c m x ∧ x ≤ t)) ?_ (fun D hD => finish D hD)
  have hall : ∀ t, (∃ x, Due c m x ∧ x ≤ t) ↔ (∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .inFlight ∧
      (p.sentNs + m.control.rtoNs ≤ t ∨ ∃ x, p.rackDueNs = some x ∧ x ≤ t)) ∨ ∃ x, tlpDueNs c m = some x ∧ x ≤ t := by
    intro t
    unfold Due
    constructor
    · rintro ⟨x, ⟨i, p, a, b, hx | hx⟩ | hx, hxt⟩
      · exact .inl ⟨i, p, a, b, .inl (by omega)⟩
      · exact .inl ⟨i, p, a, b, .inr ⟨x, hx, hxt⟩⟩
      · exact .inr ⟨x, hx, hxt⟩
    · rintro (⟨i, p, a, b, hx | ⟨x, hx, hxt⟩⟩ | ⟨x, hx, hxt⟩)
      · exact ⟨_, .inl ⟨i, p, a, b, .inl rfl⟩, hx⟩
      · exact ⟨x, .inl ⟨i, p, a, b, .inr hx⟩, hxt⟩
      · exact ⟨x, .inr hx, hxt⟩
  cases o with
  | none =>
    have hn : tlpDueNs c m = none := by
      rcases ht : tlpDueNs c m with _ | d
      · rfl
      · rw [ht] at ho; simp at ho
    simp only [WP.spec_ok]
    intro t ht
    rw [hdue t ht, hall, hn]
    simp
  | some x =>
    obtain ⟨d, hd⟩ : ∃ d, tlpDueNs c m = some d := by
      rcases ht : tlpDueNs c m with _ | d
      · rw [ht] at ho; simp at ho
      · exact ⟨d, rfl⟩
    rw [hd] at ho
    simp only [Option.map_some, Option.some.injEq] at ho
    have hlast : ∀ t, t < never → ((∃ y, tlpDueNs c m = some y ∧ y ≤ t) ↔ x.val ≤ t) := by
      intro t ht
      rw [hd]
      constructor
      · rintro ⟨y, hy, hyt⟩; injection hy with hy; omega
      · intro hx; exact ⟨d, rfl, by omega⟩
    dsimp only
    split
    case isTrue h1 =>
      have h1 : x.val < due.val := h1
      simp only [WP.spec_ok]
      intro t ht
      rw [hall, ← hdue t ht, hlast t ht]
      omega
    case isFalse h1 =>
      have h1 : ¬ x.val < due.val := h1
      simp only [WP.spec_ok]
      intro t ht
      rw [hall, ← hdue t ht, hlast t ht]
      omega

end FalconProof
