import Proof.Bbr.Open
import Proof.Tcp.Control

/-!
# The first state of a sender with BBR

The validator compares a sender that has sent nothing with the state from which each run starts. `fresh_opens` says what the comparison
`validate::bbr::fresh` gives: `Opens`, from which `begin` starts, without a timer and without a departure event. It is the same for a flow that starts at once and for a stage
that waits for its start.

`fresh` does not look at `row.state`. The caller compares it, and no theorem needs that: `begin` writes the state anew
(`BbrProof.begin_state`).
-/

namespace BbrProof

open Aeneas Aeneas.Std Result Protocols RustTime
open SackProof (Gen Board controlOf)

/-! ## Comparisons, one after the other -/

private theorem field {p : Prop} [Decidable p] {m : Result Bool} : (if p then m else ok false) = ok true ↔ p ∧ m = ok true := by
  split <;> simp_all

private theorem and_then {x : Result Bool} {m : Result Bool} :
    (do let b ← x; if b then m else ok false) = ok true ↔ x = ok true ∧ m = ok true := by
  constructor
  · intro h
    obtain ⟨b, run, h⟩ := CardProof.ran h
    cases b <;> simp_all
  · rintro ⟨rfl, h⟩; simpa using h

private theorem reno_same {x y : tcp.TcpReno} (h : tcp.TcpReno.Insts.CoreCmpPartialEqTcpReno.eq x y = ok true) : x = y := by
  unfold tcp.TcpReno.Insts.CoreCmpPartialEqTcpReno.eq at h
  simp only [field] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [TcpProof.phase_eq_ok] at h7
  have h7' := (TcpProof.phase_eq_iff _ _).mp (by simpa using h7)
  clear h7
  cases x; cases y
  simp only at h1 h2 h3 h4 h5 h6 h7'
  subst h1 h2 h3 h4 h5 h6 h7'
  rfl

/-- The comparison of two senders, if the second one has no timer and the controller of Reno. -/
private theorem tcp_same {x y : Gen} {r : tcp.TcpReno} (timer : y.active_timer = none) (reno : y.control = .Reno r)
    (h : image.TcpGenerator.Insts.CoreCmpPartialEqTcpGenerator.eq x y = ok true) : x = y := by
  unfold image.TcpGenerator.Insts.CoreCmpPartialEqTcpGenerator.eq at h
  simp only [field, and_then] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have k13 : x.last_attempt = y.last_attempt := by
    simpa [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] using h13
  have k14 : x.active_timer = y.active_timer := by
    rw [timer] at h14 ⊢
    cases e : x.active_timer with
    | none => rfl
    | some _ => rw [e] at h14; simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at h14
  have k15 : x.control = y.control := by
    rw [reno] at h15 ⊢
    cases e : x.control with
    | Reno q =>
      rw [e] at h15
      unfold tcp.TcpCongestionControl.Insts.CoreCmpPartialEqTcpCongestionControl.eq at h15
      simp only [↓reduceIte] at h15
      rw [reno_same h15]
    | Cubic q =>
      rw [e] at h15
      unfold tcp.TcpCongestionControl.Insts.CoreCmpPartialEqTcpCongestionControl.eq at h15
      dsimp only at h15
      split at h15 <;> simp at h15
    | Dctcp q w =>
      rw [e] at h15
      unfold tcp.TcpCongestionControl.Insts.CoreCmpPartialEqTcpCongestionControl.eq at h15
      dsimp only at h15
      split at h15 <;> simp at h15
  clear h13 h14 h15 timer reno
  cases x; cases y
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 k13 k14 k15
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 k13 k14 k15
  rfl

/-! ## The controller of the start -/

/-- `initial_control`: Reno with the first window of BBR, in congestion avoidance, so that Reno never moves the window. -/
theorem initial_control_spec (smss : U64) (least : 1 ≤ smss.val) (most : smss.val ≤ 16777216) :
    ∃ r, sack.bbr.initial_control smss = ok (.Reno r) ∧ controlOf (.Reno r) = .reno { TcpSpec.Reno.initial smss.val with
      phase := .avoidance, cwnd := min (10 * smss.val) (max (2 * smss.val) 14600) } := by
  obtain ⟨c, r1, v1⟩ := TcpProof.reno_refines smss (by omega)
  obtain ⟨w, r2, v2⟩ := success (initial_cwnd_words smss most)
  cases c with
  | Cubic _ => cases v1
  | Dctcp _ _ => cases v1
  | Reno r =>
    have v1 : TcpProof.renoOf r = TcpSpec.Reno.initial smss.val := by injection v1
    refine ⟨{ r with cwnd_bytes := w, phase := .CongestionAvoidance }, ?_, ?_⟩
    · unfold sack.bbr.initial_control sack.set_window sack.bbr.set_phase
      simp only [r1, r2, bind_ok]
    · show SackSpec.Control.reno _ = _
      rw [← v1, ← v2]
      rfl

/-! ## The first state -/

variable {g : Gen} {b : Board} {row : Row}

/-- **A sender that passes the comparison has the first state.** `accepted` is `bbr::accept`, which the validator calls before. `good` says
that the ring buffer of the scoreboard is well-formed. A sender of the compiler has none yet, and a saved one is written by them. -/
theorem fresh_opens (run : validate.bbr.fresh g b row = ok true)
    (accepted : bbr.accept g.mss_bytes g.total_bytes row.initial_rtt_ns = ok (.Ok ()))
    (octets : 0 < g.total_bytes.val) (memory : g.total_bytes.val + 5 ≤ Usize.max)
    (good : SackProof.Ring.Good b.ranges) :
    Opens g b row false ∧ g.active_timer = none ∧ row.armed_ns.val = 0 := by
  obtain ⟨x, call, is⟩ := success (accept_spec g.mss_bytes g.total_bytes row.initial_rtt_ns)
  obtain rfl := CardProof.same (accepted.symm.trans call)
  have admitted := is.mp rfl
  obtain ⟨r, r1, v1⟩ := initial_control_spec g.mss_bytes admitted.1 admitted.2.1
  unfold validate.bbr.fresh at run
  simp only [r1, bind_ok, image.TcpGenerator.new, sack.ring.RangeRing.is_empty, bbr.packets.Packets.capacity, field, and_then] at run
  obtain ⟨armed, first, end_, places, tcp, empty, again, high, rescue, limited, timer, marked⟩ := run
  have tcp := tcp_same rfl rfl tcp
  have marked : b.marked = 0#u64 := by simpa using marked
  have empty : b.ranges.len = 0#usize := by simpa using empty
  refine ⟨⟨admitted, octets, memory, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, good, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, .inl ⟨by have := congrArg (·.val) places; simpa using this, le_rfl⟩⟩, ?_, ?_⟩
  · rw [show g.control = .Reno r by rw [tcp]]; exact v1
  · rw [tcp]; try rfl
  · rw [tcp]; try rfl
  · rw [tcp]; try rfl
  · rw [tcp]; try rfl
  · rw [tcp]; try rfl
  · rw [tcp]; simp [image.TcpGenerator.INITIAL_RTO_NS, TcpSpec.initialRto]
  · exact List.eq_nil_of_length_eq_zero (by rw [SackProof.Ring.view_length, empty]; rfl)
  · rw [high]; rfl
  · rw [rescue]; rfl
  · rw [again]; rfl
  · rw [limited]; rfl
  · rw [timer]; rfl
  · rw [marked]; rfl
  · rw [first]; rfl
  · rw [end_]; rfl
  · rw [tcp]
  · rw [armed]; rfl

/-- **The constructors supply `good` and `store`.** `SackSender::new` and `BbrSender::new` make the rows of each flow of a new image. -/
theorem built {seed key smss : U64} {rtt : Option U64} {token : event.PayloadId} {row : sack.bbr.BbrSender} {b : sack.SackSender}
    (board : sack.SackSender.new = ok b) (run : sack.bbr.BbrSender.new seed key smss rtt token = ok row) :
    SackProof.Ring.Good b.ranges ∧ Ring row.packets 0 0 := by
  constructor
  · unfold sack.SackSender.new at board
    obtain ⟨q, hq, good, -⟩ : ∃ q, sack.ring.RangeRing.new = ok q ∧ SackProof.Ring.Good q ∧ SackProof.Ring.view q = [] :=
      ⟨_, rfl, ⟨.inr ⟨rfl, rfl⟩, le_rfl⟩, rfl⟩
    rw [hq, bind_ok] at board
    cases CardProof.same board
    exact good
  · unfold sack.bbr.BbrSender.new at run
    obtain ⟨x, -, run⟩ := CardProof.ran run
    unfold bbr.packets.Packets.new at run
    rw [bind_ok] at run
    cases CardProof.same run
    exact .inl ⟨rfl, le_rfl⟩

end BbrProof
