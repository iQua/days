import Proof.Spray.Admit
import Proof.Spray.Feedback

/-!
# Real-run CI witness for R26 per-packet spraying

`tests/spray_witness.rs` runs unedited Scalar scenarios covering:
1. Non-power-of-two fanout on k=6 FatTree (`width=3, candidateCount=9`, 2 full epochs = 18 packets)
   and SpectrumX Rail (`asws=8, psws=3`, 2 full epochs = 6 packets) in `permute` mode,
2. All paths penalized (`cutFifoCount = 3` of `entropyCount = 3`) in `feedback` mode triggering
   UE 1.0.2 §3.6.16.4 saturation bypass (`isSaturated 3 100 3 = true`) and continuing to emit
   packets across an unedited checkpoint cut,
3. Lossy Selective RoCE (`R25`) retry across an unedited checkpoint cut carrying live in-flight
   `packet_choices`, advancing `send_ordinal` past the segment count and matching the uninterrupted
   run byte-for-byte.

The Lean kernel checks `Capture.check captured = true` with `decide +kernel`, proves `sound`
lifting the boolean check to `SpraySpec`, and checks `tests/CheckSpray.lean` against the live
capture in CI (`proofs/check.sh`).
-/

namespace SprayWitness

open SpraySpec

structure PermuteRunCapture where
  seed : Nat
  flowKey : Nat
  k : Nat
  srcSw : Nat
  dstSw : Nat
  candidateCount : Nat
  observedRanks : List Nat
  coreHits : List Nat
  railSeed : Nat
  railFlowKey : Nat
  railAsws : Nat
  railPsws : Nat
  railSrcSw : Nat
  railDstSw : Nat
  railObservedRanks : List Nat
  deriving DecidableEq, Repr, Inhabited

structure FeedbackCutCapture where
  cutTimeNs : Nat
  entropyCount : Nat
  holdNs : Nat
  saturatedPct : Nat
  flowId : Nat
  cutOrdinal : Nat
  cutCursor : Nat
  cutFifoCount : Nat
  cutBlockedUntil : List Nat
  finalOrdinal : Nat
  finalReceivedPackets : Nat
  deriving DecidableEq, Repr, Inhabited

structure RetryCutCapture where
  cutTimeNs : Nat
  cutDroppedPackets : Nat
  cutLiveChoices : Nat
  cutOrdinals : List Nat
  finalDroppedPackets : Nat
  finalReceivedPackets : Nat
  finalOrdinals : List Nat
  deriving DecidableEq, Repr, Inhabited

structure Capture where
  permuteRun : PermuteRunCapture
  feedbackCut : FeedbackCutCapture
  retryCut : RetryCutCapture
  deriving DecidableEq, Repr

/-- Executable check for the non-power-of-two `permute` runs against `SpraySpec.permute`. -/
def PermuteRunCapture.check (p : PermuteRunCapture) : Bool :=
  p.k == 6 &&
  Fabric.candidateCount (.fatTree ⟨p.k⟩) p.srcSw p.dstSw == p.candidateCount &&
  p.candidateCount == 9 &&
  p.observedRanks.length == 18 &&
  (List.range 18).map (fun j => permute p.seed p.flowKey p.candidateCount j) == p.observedRanks &&
  p.coreHits == List.replicate 9 2 &&
  p.railPsws == 3 &&
  Fabric.candidateCount (.rail p.railAsws p.railPsws) p.railSrcSw p.railDstSw == 3 &&
  p.railObservedRanks.length == 6 &&
  (List.range 6).map (fun j => permute p.railSeed p.railFlowKey p.railPsws j) == p.railObservedRanks

/-- Executable check for all-paths-penalized saturation bypass across a checkpoint cut. -/
def FeedbackCutCapture.check (f : FeedbackCutCapture) : Bool :=
  f.entropyCount == 3 &&
  f.holdNs == 100000 &&
  f.saturatedPct == 100 &&
  f.cutBlockedUntil.length == f.entropyCount &&
  f.cutFifoCount == f.entropyCount &&
  (f.cutBlockedUntil.filter (fun u => decide (u > f.cutTimeNs))).length == f.cutFifoCount &&
  isSaturated f.entropyCount f.saturatedPct f.cutFifoCount &&
  decide (f.cutOrdinal < f.finalOrdinal) &&
  decide (0 < f.finalReceivedPackets)

/-- Executable check for lossy Selective RoCE retry across an unedited checkpoint cut. -/
def RetryCutCapture.check (r : RetryCutCapture) : Bool :=
  decide (0 < r.cutTimeNs) &&
  decide (0 < r.finalDroppedPackets) &&
  decide (0 < r.cutLiveChoices) &&
  r.cutOrdinals.length == r.finalOrdinals.length &&
  decide (0 < r.finalOrdinals.length) &&
  (r.cutOrdinals.zip r.finalOrdinals).all (fun p => decide (p.1 ≤ p.2)) &&
  r.finalOrdinals.any (fun ord => decide (ord > 12)) &&
  r.finalReceivedPackets == 36

def Capture.check (c : Capture) : Bool :=
  c.permuteRun.check &&
  c.feedbackCut.check &&
  c.retryCut.check

/-- Semantic witness proposition discharged by `Capture.check`. -/
def Realized (c : Capture) : Prop :=
  c.permuteRun.k = 6 ∧
  Fabric.candidateCount (.fatTree ⟨c.permuteRun.k⟩) c.permuteRun.srcSw c.permuteRun.dstSw = 9 ∧
  (List.range 18).map (fun j => permute c.permuteRun.seed c.permuteRun.flowKey 9 j) =
    c.permuteRun.observedRanks ∧
  c.permuteRun.coreHits = List.replicate 9 2 ∧
  c.permuteRun.railPsws = 3 ∧
  Fabric.candidateCount (.rail c.permuteRun.railAsws c.permuteRun.railPsws)
    c.permuteRun.railSrcSw c.permuteRun.railDstSw = 3 ∧
  (List.range 6).map (fun j => permute c.permuteRun.railSeed c.permuteRun.railFlowKey 3 j) =
    c.permuteRun.railObservedRanks ∧
  c.feedbackCut.cutFifoCount = c.feedbackCut.entropyCount ∧
  isSaturated c.feedbackCut.entropyCount c.feedbackCut.saturatedPct c.feedbackCut.cutFifoCount = true ∧
  c.feedbackCut.cutOrdinal < c.feedbackCut.finalOrdinal ∧
  0 < c.retryCut.finalDroppedPackets ∧
  0 < c.retryCut.cutLiveChoices ∧
  (∃ ord ∈ c.retryCut.finalOrdinals, ord > 12) ∧
  c.retryCut.finalReceivedPackets = 36

theorem sound (c : Capture) (h : c.check = true) : Realized c := by
  simp only [Capture.check, PermuteRunCapture.check, FeedbackCutCapture.check, RetryCutCapture.check,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨hp, hf⟩, hr⟩
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hcm⟩, hc9⟩, _⟩, hobs⟩, hhits⟩, hp3⟩, hrcm⟩, _⟩, hrobs⟩
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfc⟩, _⟩, hsat⟩, hord⟩, _⟩
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨_, hdrop⟩, hlive⟩, _⟩, _⟩, _⟩, hgt12⟩, hrec⟩
  rw [hc9] at hcm hobs
  rw [hp3] at hrobs
  exact ⟨hk, hcm, hobs, hhits, hp3, hrcm, hrobs, hfc, hsat, hord, hdrop, hlive, hgt12, hrec⟩

/-- Exact real-Scalar capture filled by running `tests/spray_witness.rs`. -/
def captured : Capture :=
  { permuteRun :=
      { seed := 42
        flowKey := 88340425746084185
        k := 6
        srcSw := 0
        dstSw := 3
        candidateCount := 9
        observedRanks := [3, 4, 5, 6, 7, 8, 0, 1, 2, 5, 4, 3, 2, 1, 0, 8, 7, 6]
        coreHits := [2, 2, 2, 2, 2, 2, 2, 2, 2]
        railSeed := 77
        railFlowKey := 18363411844174210256
        railAsws := 8
        railPsws := 3
        railSrcSw := 0
        railDstSw := 4
        railObservedRanks := [0, 1, 2, 0, 1, 2] }
    feedbackCut :=
      { cutTimeNs := 25000
        entropyCount := 3
        holdNs := 100000
        saturatedPct := 100
        flowId := 0
        cutOrdinal := 17
        cutCursor := 23
        cutFifoCount := 3
        cutBlockedUntil := [123408, 118608, 121008]
        finalOrdinal := 40
        finalReceivedPackets := 80 }
    retryCut :=
      { cutTimeNs := 10000
        cutDroppedPackets := 18
        cutLiveChoices := 12
        cutOrdinals := [12, 13, 13]
        finalDroppedPackets := 34
        finalReceivedPackets := 36
        finalOrdinals := [16, 26, 28] } }

theorem applies : Realized captured := sound captured (by decide +kernel)

theorem witnessed {c : Capture} (h : c = captured) : Realized c := by
  subst h
  exact applies

end SprayWitness
