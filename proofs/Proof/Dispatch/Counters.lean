import Proof.Dispatch.Opening
import Proof.Card.Decide
import Proof.Dispatch.Settles
import Proof.Roce.State
import Proof.Source.RateToken

/-! # The senders' counters at the start

`HostArm.Counted` says of each sender: it has sent at most its total, and if it is
done, all of it is acknowledged. `validate_generators` asks for this with one pure
function per transport. Here is what a successful return of each one gives. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime HostArm

/-- **The validator found the status of the sender in agreement with what the sender does next.** It asks this of every
    sender that has started, so of each one that is done or waits at the card. -/
def StatusFits (g : image.FlowGeneratorState) (need : Result scalar.card.Need) (armed : Bool) : Prop :=
  Idle g ∨ scalar.card.waits g = ok true →
    ∃ asked stop, need = ok asked ∧ validate.card.status g.next_emission armed asked stop = ok (.Ok ())

/-- **The calls of the validator for one sender returned without a refusal.** The RoCE
    lines name the record that the engine finds for the sender. The last two TCP facts are
    checks in the text of `validate_for`: the packet size is positive, and the congestion
    controller is in its domain. -/
def Asked (selective : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop :=
  match g.kind with
  | .Tcp t => ∃ left, validate.tcp.positive_timeouts t = ok true ∧ validate.tcp.emitted g.bytes_emitted t = ok (.Ok left) ∧
      validate.tcp.consistent t g.feedback = ok true ∧
      validate.tcp.status g.next_emission.status t left = ok (.Ok ()) ∧
      (t.active_timer.isSome → g.next_emission.status = .Blocked → ∃ timer, validate.tcp.armed t = ok (.Ok timer)) ∧
      0 < t.mss_bytes.val ∧ (TcpProof.controlOf t.control).Valid t.mss_bytes.val t.next_sequence.val
  | .Roce r => (∀ back, scalar.selective.find_sender_mut selective g.flow = ok (none, back) →
        validate.qp.state g r = ok (.Ok ()) ∧ StatusFits g (roce.need r) r.pacer_armed) ∧
      ∀ s back, scalar.selective.find_sender_mut selective g.flow = ok (some s, back) →
        validate.selective.state g r s = ok (.Ok ()) ∧
          ∃ (F : Type) (at_deadline : core.ops.function.FnOnce F Unit U64) (count : U64) (f : F),
            validate.selective.timeout at_deadline r s count f = ok (.Ok ())
  | .Hpcc q => (∃ hops history, validate.hpcc.validate_generator_state g q hops history = ok none) ∧
      StatusFits g (scalar.hpcc.need q) q.pacer_armed
  | .Swift q => validate.swift.validate_sender_state g q = ok (.Ok ()) ∧ StatusFits g (swift.need q) q.pacer_armed
  | .Rate r => ∃ left, validate.source.rate_remaining g r = ok (.Ok left)
  | .Dcqcn d => ∃ left, validate.source.rate_remaining g d.rate = ok (.Ok left)
  | .Constant _ => True

/-- **The calls of the validator for a RoCE receiver and the sender of its flow
    returned without a refusal.** Only a RoCE or HPCC sender has such a receiver. -/
def Heard (im : Image) : Prop :=
  ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).roce, ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val,
    g.flow = r.flow → match g.kind with
      | .Roce q => ∃ high, validate.qp.receiver q high r = ok (.Ok ())
      | .Hpcc q => validate.hpcc.validate_receiver r q = ok none
      | _ => False

/-- A check that returned without a refusal passed its condition. -/
theorem passed {α ε : Type} {c : Prop} [Decidable c] {e : ε} {r : α}
    {next : Result (core.result.Result α ε)} (run : (if c then ok (.Err e) else next) = ok (.Ok r)) :
    ¬c ∧ next = ok (.Ok r) := by
  by_cases h : c
  · rw [ite_eq_left h] at run; exact nomatch same run
  · rw [ite_eq_right h] at run; exact ⟨h, run⟩

theorem either {α : Type} {c : Prop} [Decidable c] {m m' : Result α} {r : α}
    (run : (if c then m else m') = ok r) : c ∧ m = ok r ∨ ¬c ∧ m' = ok r := by
  by_cases h : c
  · rw [ite_eq_left h] at run; exact .inl ⟨h, run⟩
  · rw [ite_eq_right h] at run; exact .inr ⟨h, run⟩

/-! ## Packet boundaries -/

theorem remainder {x y z : U64} (run : x % y = ok z) : z.val = x.val % y.val := by
  by_cases zero : y.val = 0
  · change UScalar.rem x y = ok z at run
    simp [UScalar.rem, zero] at run
  · obtain ⟨w, w', v⟩ := Protocols.success (U64.rem_spec x (y := y) zero)
    rw [← same (w'.symm.trans run)]; exact v

theorem roce_edge {psn mtu total : U64} (run : validate.roce_boundary psn mtu total = ok true) :
    Edge mtu.val total.val psn.val := by
  unfold validate.roce_boundary at run
  rcases either run with ⟨eq, _⟩ | ⟨_, run⟩
  · exact .inl (congrArg UScalar.val eq)
  · obtain ⟨b, multiple, run⟩ := bound run
    rcases either run with ⟨yes, _⟩ | ⟨_, run⟩
    · subst yes
      refine .inr ?_
      simpa [core.num.U64.is_multiple_of, UScalar.is_multiple_of] using multiple
    · exact nomatch same run

theorem hpcc_edge {psn mtu total : U64} (within : psn.val ≤ total.val)
    (run : validate.hpcc.is_mtu_aligned psn total mtu = ok true) : Edge mtu.val total.val psn.val := by
  unfold validate.hpcc.is_mtu_aligned at run
  rcases either run with ⟨_, run⟩ | ⟨past, _⟩
  · obtain ⟨i, rem, run⟩ := bound run
    have zero : i.val = 0 := congrArg UScalar.val (of_decide_eq_true (same run))
    exact .inr ((remainder rem).symm.trans zero)
  · refine .inl ?_
    have : ¬ psn.val < total.val := past
    omega

theorem swift_edge {psn mtu total : U64} (run : swift.aligned mtu total psn = ok true) :
    Edge mtu.val total.val psn.val := by
  unfold swift.aligned at run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · rcases either run with ⟨_, run⟩ | ⟨_, run⟩
    · rcases either run with ⟨eq, _⟩ | ⟨_, run⟩
      · exact .inl (congrArg UScalar.val eq)
      · obtain ⟨i, rem, run⟩ := bound run
        have zero : i.val = 0 := congrArg UScalar.val (of_decide_eq_true (same run))
        exact .inr ((remainder rem).symm.trans zero)
    · exact nomatch same run
  · exact nomatch same run

theorem rate_within {g : image.FlowGeneratorState} {r : image.RateGenerator} {left : U64}
    (run : validate.source.rate_remaining g r = ok (.Ok left)) : g.bytes_emitted.val ≤ r.total_bytes.val := by
  unfold validate.source.rate_remaining at run
  exact Nat.le_of_not_lt (passed run).1

theorem rate_edge {g : image.FlowGeneratorState} {r : image.RateGenerator} {left : U64}
    (run : validate.source.rate_remaining g r = ok (.Ok left)) :
    Edge r.packet_size_bytes.val r.total_bytes.val g.bytes_emitted.val := by
  by_cases zero : r.packet_size_bytes.val = 0
  · -- No sender of this size exists: the count of the packets left divides by it.
    exfalso
    unfold validate.source.rate_remaining at run
    obtain ⟨_, run⟩ := passed run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨c, _, run⟩ := bound run
    cases c with
    | Break e =>
      cases e with
      | Ok none => cases none
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Continue v =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, run⟩ := passed run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, divides, _⟩ := bound run
      simp [core.num.U64.div_ceil, UScalar.div_ceil, zero] at divides
  · have := (SourceProof.rate_remaining_ok g r left (Nat.pos_of_ne_zero zero) run).1
    rcases le_total (g.packets_emitted.val * r.packet_size_bytes.val) r.total_bytes.val with le | le
    · rw [min_eq_left le] at this
      exact .inr (by rw [this]; exact Nat.mul_mod_left ..)
    · rw [min_eq_right le] at this
      exact .inl this

/-- A receiver expects a packet boundary. -/
theorem roce_expects {q : image.RoceGenerator} {high : U64} {r : image.RoceReceiverState}
    (run : validate.qp.receiver q high r = ok (.Ok ())) :
    Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val r.expected_psn.val := by
  unfold validate.qp.receiver at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  have last {next : Result (core.result.Result Unit validate.qp.SenderRefusal)} {e : validate.qp.SenderRefusal}
      (run : (do let b ← validate.roce_boundary r.expected_psn q.pacer.mtu_bytes q.pacer.total_bytes
                 if b then next else ok (core.result.Result.Err e)) = ok (.Ok ())) :
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val r.expected_psn.val := by
    obtain ⟨b, boundary, run⟩ := bound run
    cases b with
    | true => exact roce_edge boundary
    | false => exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · exact last run
  · obtain ⟨_, run⟩ := passed run
    exact last run

theorem hpcc_expects {q : hpcc.HpccGenerator} {r : image.RoceReceiverState}
    (run : validate.hpcc.validate_receiver r q = ok none) :
    Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val r.expected_psn.val := by
  unfold validate.hpcc.validate_receiver at run
  rcases either run with ⟨_, run⟩ | ⟨total, run⟩
  · exact nomatch same run
  have total : r.total_bytes.val = q.pacer.total_bytes.val := by simpa using total
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨within, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨past, _⟩
  · obtain ⟨i, rem, run⟩ := bound run
    rcases either run with ⟨_, run⟩ | ⟨zero, _⟩
    · exact nomatch same run
    · exact .inr ((remainder rem).symm.trans (by simpa using zero))
  · refine .inl ?_
    have a : ¬ r.total_bytes.val < r.expected_psn.val := within
    have b : ¬ r.expected_psn.val < r.total_bytes.val := past
    omega

/-- **Each RoCE receiver of the image expects a packet boundary.** -/
theorem Heard.edged {im : Image} (heard : Heard im) {s : image.HostState} (host : s ∈ im.host_states.val)
    {r : image.RoceReceiverState} (mem : r ∈ (receiversOf s).roce) : Edged im r.flow r.expected_psn.val := by
  intro t there g sends flow
  have check := heard s host r mem t there g sends flow
  refine ⟨fun size total grid' => ?_, fun u tcp => by simp only [tcp] at check⟩
  unfold grid at grid'
  cases kind : g.kind with
  | Roce q =>
    simp only [kind] at check grid'
    cases grid'
    obtain ⟨high, run⟩ := check
    exact roce_expects run
  | Hpcc q =>
    simp only [kind] at check grid'
    cases grid'
    exact hpcc_expects check
  | _ => simp only [kind] at check

/-! ## TCP -/

theorem timeouts_positive {t : image.TcpGenerator} (run : validate.tcp.positive_timeouts t = ok true) :
    0 < t.rto_ns.val ∧ ∀ timer, t.active_timer = some timer → 0 < timer.rto_ns.val := by
  unfold validate.tcp.positive_timeouts at run
  split at run
  · simp at run
  next no =>
  refine ⟨Nat.pos_of_ne_zero fun zero => no (UScalar.eq_of_val_eq zero), fun timer armed => ?_⟩
  rw [armed] at run
  refine Nat.pos_of_ne_zero fun zero => ?_
  have := same run
  simp [zero] at this

theorem emitted_all {bytes left : U64} {t : image.TcpGenerator}
    (run : validate.tcp.emitted bytes t = ok (.Ok left)) :
    bytes = t.next_sequence ∧ t.next_sequence.val ≤ t.total_bytes.val := by
  unfold validate.tcp.emitted at run
  split at run
  · simp at run
  split at run
  · simp at run
  next a b =>
  split at run
  · simp at run
  next c =>
  refine ⟨UScalar.eq_of_val_eq (by simpa using c), ?_⟩
  simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at b
  exact b

theorem consistent_flight {t : image.TcpGenerator} {f : image.GeneratorFeedbackState}
    (run : validate.tcp.consistent t f = ok true) :
    t.highest_ack.val + t.bytes_in_flight.val = t.next_sequence.val := by
  unfold validate.tcp.consistent at run
  split at run
  · next le =>
    obtain ⟨flight, sub, run⟩ := bound run
    have le' : t.highest_ack.val ≤ t.next_sequence.val := le
    obtain ⟨z, z', v, _⟩ := Protocols.success (U64.sub_spec le')
    obtain rfl := same (z'.symm.trans sub)
    split at run
    · next eq => rw [eq]; omega
    · simp at run
  · simp at run

theorem status_done {status : image.GeneratorStatus} {t : image.TcpGenerator} {left : U64}
    (run : validate.tcp.status status t left = ok (.Ok ())) :
    (status = .Finished → t.highest_ack = t.total_bytes) ∧ (t.active_timer.isSome → status = .Blocked) := by
  unfold validate.tcp.status at run
  cases status <;> simp only at run
  · split at run <;> [simp at run; skip]
    cases timer : t.active_timer <;> simp_all
  · refine ⟨nofun, fun _ => rfl⟩
  · split at run <;> [simp at run; skip]
    split at run <;> [simp at run; skip]
    split at run <;> [simp at run; skip]
    next _ all _ =>
    refine ⟨fun _ => UScalar.eq_of_val_eq (by simpa using all), fun timer => ?_⟩
    cases is : t.active_timer <;> simp_all
  · simp at run

theorem armed_flight {t : image.TcpGenerator} {timer : image.TcpTimerState}
    (run : validate.tcp.armed t = ok (.Ok timer)) : t.bytes_in_flight.val ≠ 0 := by
  unfold validate.tcp.armed at run
  split at run
  · simp at run
  split at run
  · simp at run
  next no => exact fun zero => no (UScalar.eq_of_val_eq zero)

/-! ## The other transports -/

private theorem finished_eq (s : image.GeneratorStatus) :
    ∃ b, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s .Finished = ok b ∧
      (b = true ↔ s = .Finished) :=
  ⟨_, CardProof.status_eq s .Finished, by cases s <;> simp [CardProof.statusOf]⟩

/-- A status that differs is refused. -/
private theorem status_eq {s t : image.GeneratorStatus}
    (run : core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s t =
      ok false) : s = t := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, CardProof.status_eq] at run
  obtain ⟨b, is, run⟩ := bound run
  have := same is
  have := same run
  cases s <;> cases t <;> simp_all [CardProof.statusOf]

theorem swift_done {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (run : validate.swift.validate_sender_status g q = ok (.Ok ())) :
    Idle g ↔ q.snd_una = q.total_bytes := by
  unfold validate.swift.validate_sender_status at run
  obtain ⟨b, is, done⟩ := finished_eq g.next_emission.status
  simp only [is, bind_ok] at run
  by_cases agree : (b != decide (q.snd_una = q.total_bytes)) = true
  · exfalso
    simp only [agree, ite_true] at run
    repeat' split at run
    all_goals exact nomatch same run
  · unfold Idle
    rw [← done, UScalar.eq_equiv]
    cases b <;> simpa using agree

theorem swift_sent {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (run : validate.swift.validate_sender_sequences g q = ok (.Ok ())) :
    g.bytes_emitted.val ≤ q.total_bytes.val ∧ Edge q.mtu_bytes.val q.total_bytes.val q.snd_una.val ∧
      Edge q.mtu_bytes.val q.total_bytes.val q.next_psn.val := by
  unfold validate.swift.validate_sender_sequences at run
  obtain ⟨within, run⟩ := passed run
  refine ⟨by simpa only [gt_iff_lt, UScalar.lt_equiv, not_lt] using within, ?_⟩
  iterate 6 (replace run := bound run; obtain ⟨_, _, run⟩ := run)
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨b, one, run⟩ := bound run
  rcases either run with ⟨yes, run⟩ | ⟨_, run⟩
  · obtain ⟨c, two, run⟩ := bound run
    rcases either run with ⟨yes', run⟩ | ⟨_, run⟩
    · exact ⟨swift_edge (yes ▸ one), swift_edge (yes' ▸ two)⟩
    · exact nomatch same run
  · exact nomatch same run

theorem swift_counts {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (run : validate.swift.validate_sender_state g q = ok (.Ok ())) :
    Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val ∧
      Edge q.mtu_bytes.val q.total_bytes.val q.snd_una.val ∧
      Edge q.mtu_bytes.val q.total_bytes.val q.next_psn.val := by
  unfold validate.swift.validate_sender_state at run
  obtain ⟨r, sequences, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    obtain ⟨within, edges⟩ := swift_sent sequences
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      simp only [bind_ok] at run
      exact ⟨⟨within, fun idle => ((swift_done run).mp idle ▸ le_rfl)⟩, edges⟩

/-- **A sender that waits at the card in the first state has a frame to send.** -/
theorem StatusFits.sends {g : image.FlowGeneratorState} {ask : Result scalar.card.Need} {armed : Bool} (A : StatusFits g ask armed)
    (waits : scalar.card.waits g = ok true) (own : armed = false) : ask = ok .Send := by
  obtain ⟨need, stop, asks, run⟩ := A (.inr waits)
  have status := (waits_free waits).1
  rw [asks]
  unfold validate.card.status at run
  cases need <;> simp [status, own, CardProof.status_eq, CardProof.statusOf] at run ⊢

theorem hpcc_done {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {need : scalar.card.Need} {stop : U64}
    (asks : scalar.hpcc.need q = ok need) (run : validate.card.status g.next_emission q.pacer_armed need stop = ok (.Ok ()))
    (idle : Idle g) : q.pacer.total_bytes.val ≤ q.snd_una.val := by
  have done : need = .Finished := by
    have idle : g.next_emission.status = .Finished := idle
    unfold validate.card.status at run
    cases need <;> cases armed : q.pacer_armed <;> simp [idle, armed, CardProof.status_eq, CardProof.statusOf] at run ⊢
  subst done
  unfold scalar.hpcc.need at asks
  rcases either asks with ⟨all, _⟩ | ⟨_, asks⟩
  · simpa [UScalar.le_equiv] using all
  · rcases either asks with ⟨_, asks⟩ | ⟨_, asks⟩
    · cases same asks
    · obtain ⟨_, _, asks⟩ := bound asks
      split at asks <;> cases same asks

theorem hpcc_sent {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator}
    (run : validate.hpcc.validate_generator_counters g q = ok none) :
    g.bytes_emitted.val ≤ q.pacer.total_bytes.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.snd_una.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val ∧ q.snd_una.val ≤ q.next_psn.val := by
  unfold validate.hpcc.validate_generator_counters at run
  rcases either run with ⟨_, run⟩ | ⟨sent, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨acked, run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨next', run⟩
  · exact nomatch same run
  rcases either run with ⟨_, run⟩ | ⟨order, run⟩
  · exact nomatch same run
  simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at sent acked next' order
  obtain ⟨b, one, run⟩ := bound run
  rcases either run with ⟨yes, run⟩ | ⟨_, run⟩
  · obtain ⟨c, two, run⟩ := bound run
    rcases either run with ⟨yes', run⟩ | ⟨_, run⟩
    · exact ⟨sent, hpcc_edge (acked.trans sent) (yes ▸ one), hpcc_edge next' (yes' ▸ two), by omega⟩
    · exact nomatch same run
  · exact nomatch same run

theorem hpcc_counts {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {hops : Usize}
    {history : Slice hpcc.HpccHistoryEntry}
    (run : validate.hpcc.validate_generator_state g q hops history = ok none)
    (starts : StatusFits g (scalar.hpcc.need q) q.pacer_armed) :
    Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.pacer.total_bytes.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.snd_una.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val ∧ q.snd_una.val ≤ q.next_psn.val := by
  unfold validate.hpcc.validate_generator_state at run
  obtain ⟨o, counters, run⟩ := bound run
  cases o with
  | some _ => exact nomatch same run
  | none =>
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  rcases either run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨within, edges⟩ := hpcc_sent counters
    exact ⟨⟨within, fun idle => have ⟨_, _, asks, status⟩ := starts (.inl idle); hpcc_done asks status idle⟩, edges⟩
  · exact nomatch same run

theorem selective_done {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {total : U64}
    (run : validate.selective.state_status g r s total = ok (.Ok ())) : Idle g ↔ s.una_ord = total := by
  unfold validate.selective.state_status at run
  obtain ⟨b, is, done⟩ := finished_eq g.next_emission.status
  obtain ⟨b', is', run⟩ := bound run
  obtain rfl := same (is.symm.trans is')
  obtain ⟨agree, _⟩ := passed run
  unfold Idle
  rw [← done, UScalar.eq_equiv]
  cases b <;> simpa using agree

theorem selective_counts {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} (run : validate.selective.state g r s = ok (.Ok ())) :
    ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total ∧
      Counts (Idle g) s.high_ord.val s.una_ord.val total.val ∧ s.una_ord.val ≤ s.high_ord.val ∧ 0 < r.rto_ns.val := by
  unfold validate.selective.state at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨positive, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨total, count, run⟩ := bound run
  refine ⟨total, count, ?_, ?_, Nat.pos_of_ne_zero fun zero => positive (UScalar.eq_of_val_eq zero)⟩
  rotate_left
  · obtain ⟨order, _⟩ := passed run
    simpa only [gt_iff_lt, UScalar.lt_equiv, not_lt] using order
  obtain ⟨_, run⟩ := passed run
  obtain ⟨within, run⟩ := passed run
  have done : Idle g ↔ s.una_ord = total := by
    clear within count
    repeat' with_reducible first
      | exact selective_done run
      | exact nomatch same run
      | (replace run := either run; rcases run with ⟨_, run⟩ | ⟨_, run⟩)
      | (replace run := bound run; obtain ⟨_, _, run⟩ := run)
  refine ⟨?_, fun idle => (done.mp idle ▸ le_rfl)⟩
  simpa only [gt_iff_lt, UScalar.lt_equiv, not_lt] using within

/-- The check of the timer passes only if a timer exists exactly while data is in flight. -/
theorem selective_timed {F : Type} {at_deadline : core.ops.function.FnOnce F Unit U64} {count : U64} {f : F}
    {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    (run : validate.selective.timeout at_deadline r s count f = ok (.Ok ())) (going : s.exhausted = false) :
    s.active_timer_generation.val ≠ 0 ↔ s.una_ord.val < s.high_ord.val := by
  unfold validate.selective.timeout at run
  rw [going, ite_eq_right (by simp)] at run
  rcases either run with ⟨all, run⟩ | ⟨open', run⟩
  · obtain ⟨_, run⟩ := passed run
    obtain ⟨_, run⟩ := passed run
    obtain ⟨none', _⟩ := passed run
    have all : s.high_ord.val ≤ s.una_ord.val := all
    simp only [bne_iff_ne, ne_eq, not_not] at none'
    rw [none']
    exact ⟨fun no => absurd rfl no, fun less => absurd less (Nat.not_lt.mpr all)⟩
  · obtain ⟨some', _⟩ := passed run
    have less : ¬s.high_ord.val ≤ s.una_ord.val := open'
    exact ⟨fun _ => Nat.lt_of_not_le less, fun _ zero => some' (UScalar.eq_of_val_eq zero)⟩

/-! ## All transports -/

/-- **An image that passes these checks starts with counted senders.** -/
theorem Asked.counted {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    (asked : Asked selective g) : Counted selective g := by
  unfold Asked at asked
  unfold Counted
  cases kind : g.kind with
  | Constant _ => trivial
  | Rate r =>
    simp only [kind] at asked ⊢
    obtain ⟨left, run⟩ := asked
    exact rate_edge run
  | Dcqcn d =>
    simp only [kind] at asked ⊢
    obtain ⟨left, run⟩ := asked
    exact rate_edge run
  | Tcp t =>
    simp only [kind] at asked ⊢
    obtain ⟨left, timeouts, emitted, consistent, status, armed, mss, control⟩ := asked
    obtain ⟨sent, within⟩ := emitted_all emitted
    have flight := consistent_flight consistent
    obtain ⟨finished, blocked⟩ := status_done status
    obtain ⟨positive, timed⟩ := timeouts_positive timeouts
    refine ⟨⟨within, fun idle => (finished idle ▸ le_rfl)⟩, sent, flight, positive, fun timer is =>
      ⟨?_, timed timer is⟩, TcpProof.Host.valid_of_checks t _ consistent within mss control⟩
    have some' : t.active_timer.isSome := by rw [is]; rfl
    obtain ⟨_, run⟩ := armed some' (blocked some')
    have := armed_flight run
    omega
  | Roce r =>
    simp only [kind] at asked ⊢
    refine ⟨fun back none => ?_, fun s back some => ?_⟩
    rotate_left
    · obtain ⟨state, _, _, _, _, timer⟩ := asked.2 s back some
      obtain ⟨total, count, counts, order, positive⟩ := selective_counts state
      exact ⟨total, count, counts, order, positive, selective_timed timer⟩
    have ok := RoceProof.state_spec (asked.1 back none).1
    obtain ⟨_, low, high, most, first, next', _, _⟩ := ok.order
    simp only [LeanGuard.Days.Roce.boundary, RoceProof.senderConfig, RoceProof.senderState, Bool.or_eq_true] at first next'
    refine ⟨⟨most, fun idle => ?_⟩, first.symm.imp of_decide_eq_true of_decide_eq_true,
      next'.symm.imp of_decide_eq_true of_decide_eq_true, low, fun waits =>
        roce_more ((asked.1 back none).2.sends waits ((waits_free waits).2.1 _ kind)) rfl⟩
    rw [ok.completion.mp idle]
  | Hpcc q =>
    simp only [kind] at asked ⊢
    obtain ⟨⟨hops, history, run⟩, starts⟩ := asked
    obtain ⟨counts, una, next, order⟩ := hpcc_counts run starts
    exact ⟨counts, una, next, order, fun waits => hpcc_more (starts.sends waits ((waits_free waits).2.2.1 _ kind)) rfl⟩
  | Swift q =>
    simp only [kind] at asked ⊢
    obtain ⟨counts, una, next⟩ := swift_counts asked.1
    exact ⟨counts, una, next, fun waits => swift_more (asked.2.sends waits ((waits_free waits).2.2.2 _ kind)) rfl⟩

end DispatchProof.Start
