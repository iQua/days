import Proof.Tcp.Image
import Proof.Tcp.Admit
import Proof.Source.Constant

/-! The checks that surround the per-flow receiver and ledger checks.
`sequences` covers every wire copy, including ones absent from the
normalized ledger. `unreleased` isolates the sole additional rejection. -/

namespace TcpProof.Admit

open Aeneas Aeneas.Std Result RustTime Ledger Bank TcpHost

set_option maxHeartbeats 800000

def Balanced (s : image.TcpGenerator) (f : image.GeneratorFeedbackState) : Prop :=
  s.highest_ack.val ≤ s.next_sequence.val ∧
  s.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val ∧
  f.outstanding_bytes = s.bytes_in_flight ∧ f.unacknowledged_bytes = s.bytes_in_flight

theorem consistent (s : image.TcpGenerator) (f : image.GeneratorFeedbackState) :
    ∃ b, validate.tcp.consistent s f = ok b ∧ (b = true ↔ Balanced s f) := by
  unfold validate.tcp.consistent Balanced
  by_cases le : s.highest_ack.val ≤ s.next_sequence.val
  · obtain ⟨i, sub, iv⟩ := Protocols.success
      (U64.sub_spec (x := s.next_sequence) (y := s.highest_ack) le)
    simp only [UScalar.le_equiv, le, ↓reduceIte, sub, bind_ok, UScalar.eq_equiv, iv.1, true_and]
    split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> simp_all
  · exact ⟨false, by simp [UScalar.le_equiv, le], by simp [le]⟩

def Pristine (g : Generator) (s : image.TcpGenerator) : Prop :=
  g.next_emission.status = .Blocked ∧ g.packets_emitted = 0#u64 ∧ g.bytes_emitted = 0#u64 ∧
  s.next_sequence = 0#u64 ∧ s.highest_ack = 0#u64 ∧ s.bytes_in_flight = 0#u64 ∧
  s.duplicate_acks = 0#u64 ∧ s.recovery_high_sequence = 0#u64 ∧ s.last_attempt = 0#u64 ∧
  s.timer_generation = 0#u64 ∧ s.active_timer = none ∧
  g.next_emission.departure_time_ns = 0#u64 ∧ g.next_emission.payload = 0#u64

theorem unreleased (g : Generator) (s : image.TcpGenerator) (a : validate.PreloadedTcpAcks) :
    ∃ r, validate.tcp.unreleased g s a = ok r ∧
      (r = .Ok () ↔ Pristine g s ∧ a.total = 0#u64) ∧
      (r = .Err .PendingAck ↔ Pristine g s ∧ a.total ≠ 0#u64) := by
  let Answer := core.result.Result Unit validate.tcp.StageRefusal
  have pull (p : Prop) [Decidable p] (x y : Answer) :
      (if p then ok x else ok y) = ok (if p then x else y) := by split <;> rfl
  have skip (p : Prop) [Decidable p] (x y : Answer) (ne : y ≠ .Err .SendingState) :
      ((if p then (.Err .SendingState : Answer) else x) = y) ↔ ¬ p ∧ x = y := by
    split
    · rename_i h; simp only [h, not_true_eq_false, false_and, iff_false]; exact Ne.symm ne
    · rename_i h; simp [h]
  have ok_ne : (.Ok () : Answer) ≠ .Err .SendingState := by intro h; cases h
  have ack_ne : (.Err .PendingAck : Answer) ≠ .Err .SendingState := by intro h; cases h
  simp only [validate.tcp.unreleased, SourceProof.ne_status, SourceProof.ne_payload, bind_ok, bne_iff_ne,
    decide_eq_true_eq, core.option.Option.is_some, Pristine]
  simp only [pull]
  refine ⟨_, rfl, ?_⟩
  simp only [skip _ _ _ ok_ne, skip _ _ _ ack_ne, not_ne_iff, Option.isSome_iff_ne_none,
    and_assoc]
  have blocked : SourceProof.status g.next_emission.status = SourceProof.status .Blocked ↔
      g.next_emission.status = .Blocked := by
    cases g.next_emission.status <;> simp [SourceProof.status]
  by_cases a0 : a.total = 0#u64 <;> simp [a0, blocked]

theorem scheduled_eq (s : image.GeneratorStatus) :
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s .Scheduled = ok (scheduled s) := by
  cases s <;> rfl

variable {P : Type} {pk : Next P D}

theorem beyond (pk : Next P D) (s : image.TcpGenerator) (x y : U64) :
    core.option.Option.is_none_or
      (validate.tcp.sequences.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool pk)
      (U64.checked_add x y) s = ok (decide (s.total_bytes.val < x.val + y.val)) := by
  have cap : s.total_bytes.val ≤ TcpStream.word := by
    have := s.total_bytes.hBounds; simp [TcpStream.word] at *; omega
  have h := add_opt x y
  cases sum : U64.checked_add x y <;> rw [sum] at h
  · have lt : s.total_bytes.val < x.val + y.val := by
      split at h
      · cases h
      · omega
    simp only [core.option.Option.is_none_or, lt, decide_true]
  · split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      simp only [core.option.Option.is_none_or,
        validate.tcp.sequences.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        gt_iff_lt, UScalar.lt_equiv, h]
    · cases h

def Allowed (s : image.TcpGenerator) (e : image.ScheduledEmission) (p : D) : Prop :=
  match p.kind with
  | .TcpData h => PacketAllowed (scheduled e.status) e.payload.val s.next_sequence.val
      s.total_bytes.val p.id.val h.sequence.val p.size_bytes.val
  | _ => True

theorem sequences_loop (s : image.TcpGenerator) (e : image.ScheduledEmission)
    {p : P} {ps : List D} (it : Reads pk p ps) :
    ∃ r, validate.tcp.sequences_loop pk s e p = ok r ∧
      (r = .Ok () ↔ ∀ d ∈ ps, Allowed s e d) := by
  induction it with
  | nil last =>
    rw [validate.tcp.sequences_loop]
    exact ⟨.Ok (), by simp only [last, bind_ok, uncurry], by simp⟩
  | @cons p p' d ds next tail ih =>
    obtain ⟨r, run, iff⟩ := ih
    rw [validate.tcp.sequences_loop]
    simp only [next, bind_ok, uncurry, List.forall_mem_cons]
    simp only [Allowed, PacketAllowed] at *
    cases d.kind <;> try exact ⟨r, run, by simpa only [true_and] using iff⟩
    rename_i h
    simp only [lift, beyond, bind_ok, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv,
      scheduled_eq, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv,
      run]
    split_ifs <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [iff, reduceCtorEq, false_iff] <;> grind only

theorem sequences (s : image.TcpGenerator) (e : image.ScheduledEmission)
    {p : P} {ps : List D} (it : Reads pk p ps) :
    ∃ r, validate.tcp.sequences pk s e p = ok r ∧
      (r = .Ok () ↔ ∀ d ∈ ps, Allowed s e d) :=
  sequences_loop s e it

theorem cover {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
    {read : L → Flow → Option S} (c : Contract ops view read)
    (l : L) (f : Flow) (s : image.TcpGenerator) (le : s.highest_ack.val ≤ s.next_sequence.val)
    (norm : ∀ e ∈ content view read l f, s.highest_ack.val ≤ e.1) :
    ∃ r, validate.tcp.cover ops l f s = ok r ∧
      (r = .Ok () ↔ TcpStream.QueueAdmitted size s.highest_ack.val s.next_sequence.val
        (content view read l f)) := by
  have eq : viewOf view (read l f) = content view read l f := by
    unfold content
    cases read l f <;> rfl
  simp only [validate.tcp.cover, c.get, bind_ok, ← eq]
  exact ledger_cover_admitted c.inner _ _ _ le (by rwa [eq])

end TcpProof.Admit
