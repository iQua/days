import Proof.DcqcnHost.Record

namespace DcqcnHostProof
open Aeneas Aeneas.Std Result RustDcqcnHost RustDcqcnHost.dcqcn
open LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog

/-- Independent metadata bounds. The phase, time, controller and even all
    three count widths follow from the checker and the extracted transition. -/
def widths (w : Row) : Prop :=
  w.boundNs ≤ maxU64 ∧ w.key.originNode ≤ maxU64 ∧ w.key.originSeq ≤ maxU64 ∧
    w.nodeId ≤ maxU64 ∧ w.flowId ≤ maxU64

def machineRow (w : Row) : Prop :=
  ∃ r, view r w.srcLine = w ∧ accepted r

private def word (n : Nat) (h : n ≤ maxU64) : U64 :=
  UScalar.ofNatCore n (by rw [UScalarTy.U64_numBits_eq]; unfold maxU64 at h; omega)

private def small (n : Nat) (h : n < 2 ^ 32) : U32 :=
  UScalar.ofNatCore n (by rw [UScalarTy.U32_numBits_eq]; exact h)

private def phase (n : Nat) (h : n ≤ 1) : U16 :=
  UScalar.ofNatCore n (by rw [UScalarTy.U16_numBits_eq]; omega)

theorem config_word (c : Config) (h : validConfig c) :
    ∃ raw, cfg raw = c := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  have bound : alphaOne ≤ maxU64 := by decide
  refine ⟨⟨word c.initialRateBps (by omega), word c.minimumRateBps (by omega),
    word c.maximumRateBps (by omega), word c.additiveRateBps (by omega),
    word c.hyperRateBps (by omega), word c.gQ63 (by omega),
    word c.alphaIntervalNs (by omega), word c.decreaseIntervalNs (by omega),
    word c.increaseIntervalNs (by omega), small c.fastRecoverySteps (by omega),
    c.clampTargetRate⟩, ?_⟩
  simp only [cfg, word, small, UScalar.ofNatCore_val_eq]

theorem controller_word (c : Config) (x : State) (hc : validConfig c) (hx : validState c x) :
    ∃ s, cfg s.config = c ∧ state s = x := by
  obtain ⟨raw, eq⟩ := config_word c hc
  simp only [validConfig, validState, Bool.and_eq_true, decide_eq_true_eq] at hc hx
  have bound : alphaOne ≤ maxU64 := by decide
  refine ⟨⟨raw, word x.alphaQ63 (by omega), word x.currentRateBps (by omega),
    word x.targetRateBps (by omega), word x.nextAlphaNs (by omega),
    word x.nextDecreaseNs (by omega), word x.nextIncreaseNs (by omega),
    small x.stage (by omega), x.armed, x.alphaPending, x.decreasePending, x.increaseArmed⟩,
    eq, ?_⟩
  simp only [state, word, small, UScalar.ofNatCore_val_eq]

private theorem checked_fields (w : Row) (checked : checkRow w = .ok ()) :
    validConfig w.config ∧ validState w.config w.before ∧ w.key.phase ≤ 1 ∧
    w.boundNs = w.key.timeNs + w.key.phase ∧ (w.after, w.counts) = expected w := by
  unfold checkRow at checked
  generalize expected w = result at checked ⊢
  obtain ⟨out, diag⟩ := result
  cases hk : w.kind <;>
    simp only [hk, require_then, decide_eq_true_eq, Prod.mk.injEq] at checked ⊢ <;>
    tauto

private def rawKind : Kind → DcqcnTransitionKind
  | .feedback => .Feedback
  | .tick => .Tick
  | .advance => .Advance

private theorem raw_kind (k : Kind) : kind (rawKind k) = k := by cases k <;> rfl

theorem row_iff (w : Row) : checkRow w = .ok () ∧ widths w ↔ machineRow w := by
  constructor
  · rintro ⟨check, bound, origin, seq, node, flow⟩
    obtain ⟨hc, hs, hp, hb, outputs⟩ := checked_fields w check
    obtain ⟨s, hcfg, hstate⟩ := controller_word w.config w.before hc hs
    have valid : imageAccepted s := by
      rw [image_accepted_iff, hcfg, hstate]
      exact ⟨hc, hs⟩
    let k : event.EventKey :=
      ⟨word w.key.timeNs (by omega), phase w.key.phase hp,
        word w.key.originNode origin, word w.key.originSeq seq⟩
    have hk : key k = w.key := by simp only [key, k, phase, word, UScalar.ofNatCore_val_eq]
    -- Supply only the inputs. The controller returns the remaining fields.
    let input : DcqcnTransitionRecord :=
      ⟨k, word w.nodeId node, word w.flowId flow, rawKind w.kind, word w.boundNs bound,
        zeroAdvance, w.frozen, s, s⟩
    have same : expected (view input w.srcLine) = expected w := by
      simp only [expected, view, input, hk, raw_kind, hcfg, hstate, word, UScalar.ofNatCore_val_eq]
    obtain ⟨a, t, _, fixed, result, _⟩ := host_refines input w.srcLine valid
    rw [same, ← outputs] at result
    obtain ⟨after, diag⟩ := Prod.mk.inj result
    let raw := {input with after := t, advance := a}
    have hv : view raw w.srcLine = w := by
      simp only [view, raw, input, hk, raw_kind, hcfg, hstate, after, diag, word,
        UScalar.ofNatCore_val_eq]
    exact ⟨raw, hv, (check_record_iff raw w.srcLine).mp ⟨by rw [hv]; exact check, fixed⟩⟩
  · rintro ⟨r, hv, good⟩
    have check := ((check_record_iff r w.srcLine).mpr good).1
    rw [← hv]
    exact ⟨check, u64_le r.bound_ns, u64_le r.key.origin_node, u64_le r.key.origin_seq,
      u64_le r.node, u64_le r.flow⟩

end DcqcnHostProof
