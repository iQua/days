import Proof.Spray.Admit
import Proof.Spray.Premises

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
   run byte-for-byte,
4. Eight data packets and the eight replies paired by the trigger in the ACK.
   The capture lists the switch queues actually visited in both directions.

The capture also holds the lowered link tables of both permute runs, with the endpoints of every
image link, and the penalty queue at the feedback cut. `premises` derives from them `FabricWired`
and `ConcreteFifoInv`, the assumptions of the path, channel and feedback theorems.

The Lean kernel checks `Capture.check captured = true` with `decide +kernel`, proves `sound`
lifting the boolean check to `SpraySpec`, and checks `tests/CheckSpray.lean` against the live
capture in CI (`proofs/check.sh`).
-/

namespace SprayWitness

open SpraySpec SprayProof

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
  cutPrev : List Nat
  cutNext : List Nat
  cutHead : Nat
  cutTail : Nat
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
  finalAckedBytes : List Nat
  deriving DecidableEq, Repr, Inhabited

structure ReplyRunCapture where
  seed : Nat
  flowKey : Nat
  choices : List Nat
  echoes : List Nat
  sendPaths : List (List Nat)
  replyPaths : List (List Nat)
  deriving DecidableEq, Repr

structure Capture where
  fatTree : FabricCapture
  rail : FabricCapture
  permuteRun : PermuteRunCapture
  feedbackCut : FeedbackCutCapture
  retryCut : RetryCutCapture
  replyRun : ReplyRunCapture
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
  f.holdNs == 10000 &&
  f.saturatedPct == 100 &&
  f.cutBlockedUntil.length == f.entropyCount &&
  f.cutFifoCount == f.entropyCount &&
  (f.cutBlockedUntil.filter (fun u => decide (u > f.cutTimeNs))).length == f.cutFifoCount &&
  isSaturated f.entropyCount f.saturatedPct f.cutFifoCount &&
  decide (f.cutOrdinal < f.finalOrdinal) &&
  decide (0 < f.finalReceivedPackets)

/-- Executable check for lossy Selective RoCE retry across an unedited checkpoint cut. All data of the three senders is
acknowledged, and each frame is either dropped or received. A repeated packet would count twice. -/
def RetryCutCapture.check (r : RetryCutCapture) : Bool :=
  decide (0 < r.cutTimeNs) &&
  decide (0 < r.finalDroppedPackets) &&
  decide (0 < r.cutLiveChoices) &&
  r.cutOrdinals.length == r.finalOrdinals.length &&
  decide (0 < r.finalOrdinals.length) &&
  (r.cutOrdinals.zip r.finalOrdinals).all (fun p => decide (p.1 ≤ p.2)) &&
  r.finalOrdinals.any (fun ord => decide (ord > 12)) &&
  r.finalAckedBytes == [12000, 12000, 12000] &&
  r.finalOrdinals.sum == r.finalDroppedPackets + r.finalReceivedPackets

/-- The penalty queue at the feedback cut. -/
def FeedbackCutCapture.fifo (f : FeedbackCutCapture) : FifoCapture where
  cursor := f.cutCursor
  blockedUntil := f.cutBlockedUntil
  prev := f.cutPrev
  next := f.cutNext
  head := f.cutHead
  tail := f.cutTail
  count := f.cutFifoCount

/-- The theorems' assumptions hold for the captured tables and the captured queue. -/
def Premises (c : Capture) : Prop :=
  (FabricWired c.fatTree.rust c.fatTree.ends ∧ 0 < c.fatTree.rust.host_switch.length) ∧
  (FabricWired c.rail.rust c.rail.ends ∧ 0 < c.rail.rust.host_switch.length) ∧
  ConcreteFifoInv c.feedbackCut.entropyCount c.feedbackCut.fifo.rust c.feedbackCut.fifo.queue ∧
  c.feedbackCut.fifo.queue.length = c.feedbackCut.entropyCount

def Capture.premisesCheck (c : Capture) : Bool :=
  c.fatTree.check && c.rail.check &&
  decide (FifoLinked c.feedbackCut.entropyCount c.feedbackCut.fifo.rust c.feedbackCut.fifo.queue) &&
  c.feedbackCut.fifo.queue.length == c.feedbackCut.entropyCount

theorem premises_sound (c : Capture) (h : c.premisesCheck = true) : Premises c := by
  simp only [Capture.premisesCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨FabricCapture.wired h.1.1.1, FabricCapture.wired h.1.1.2, fifo_linked h.1.2, h.2⟩

/-- Eight sends on a four-way path from edge 0 to edge 3. Each reply echoes
the triggering choice, and both paths are read from enqueue events. -/
def ReplyRunCapture.check (r : ReplyRunCapture) : Bool :=
  let f := Fabric.fatTree ⟨4⟩
  r.choices == (List.range 8).map (permute r.seed r.flowKey 4) &&
  r.echoes == r.choices &&
  r.choices.map (f.switchPath 0 3) == r.sendPaths.map some &&
  r.echoes.map (f.feedbackSwitchPath .permute r.seed r.flowKey 0 3) == r.replyPaths.map some

def Capture.check (c : Capture) : Bool :=
  c.permuteRun.check &&
  c.feedbackCut.check &&
  c.retryCut.check &&
  c.replyRun.check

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
  c.retryCut.finalAckedBytes = [12000, 12000, 12000] ∧
  c.retryCut.finalOrdinals.sum = c.retryCut.finalDroppedPackets + c.retryCut.finalReceivedPackets ∧
  c.replyRun.choices = (List.range 8).map (permute c.replyRun.seed c.replyRun.flowKey 4) ∧
  c.replyRun.echoes = c.replyRun.choices ∧
  c.replyRun.choices.map ((Fabric.fatTree ⟨4⟩).switchPath 0 3) = c.replyRun.sendPaths.map some ∧
  c.replyRun.echoes.map ((Fabric.fatTree ⟨4⟩).feedbackSwitchPath .permute
    c.replyRun.seed c.replyRun.flowKey 0 3) = c.replyRun.replyPaths.map some

theorem sound (c : Capture) (h : c.check = true) : Realized c := by
  simp only [Capture.check, PermuteRunCapture.check, FeedbackCutCapture.check, RetryCutCapture.check,
    ReplyRunCapture.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨⟨hp, hf⟩, hr⟩, ⟨⟨⟨choices, echoes⟩, sends⟩, replies⟩⟩
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hcm⟩, hc9⟩, _⟩, hobs⟩, hhits⟩, hp3⟩, hrcm⟩, _⟩, hrobs⟩
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfc⟩, _⟩, hsat⟩, hord⟩, _⟩
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨_, hdrop⟩, hlive⟩, _⟩, _⟩, _⟩, hgt12⟩, hacked⟩, hsent⟩
  rw [hc9] at hcm hobs
  rw [hp3] at hrobs
  exact ⟨hk, hcm, hobs, hhits, hp3, hrcm, hrobs, hfc, hsat, hord, hdrop, hlive, hgt12, hacked, hsent,
    choices, echoes, sends, replies⟩

/-- Lowered link table of the `k=6` FatTree run. -/
def capturedFatTree : FabricCapture where
  rail := false
  paramA := 18
  paramB := 3
  hostSwitch := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  hostUplink := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  hostDownlink := [18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78, 82, 86]
  linkA := [19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 35, 36, 37, 39, 40, 41, 43, 44, 45,
    47, 48, 49, 51, 52, 53, 55, 56, 57, 59, 60, 61, 63, 64, 65, 67, 68, 69, 71, 72, 73, 75, 76,
    77, 79, 80, 81, 83, 84, 85, 87, 88, 89]
  linkB := [90, 91, 92, 96, 97, 98, 102, 103, 104, 108, 109, 110, 114, 115, 116, 120, 121, 122,
    126, 127, 128, 132, 133, 134, 138, 139, 140, 144, 145, 146, 150, 151, 152, 156, 157, 158,
    162, 163, 164, 168, 169, 170, 174, 175, 176, 180, 181, 182, 186, 187, 188, 192, 193, 194]
  linkC := [93, 94, 95, 99, 100, 101, 105, 106, 107, 111, 112, 113, 117, 118, 119, 123, 124,
    125, 129, 130, 131, 135, 136, 137, 141, 142, 143, 147, 148, 149, 153, 154, 155, 159, 160,
    161, 165, 166, 167, 171, 172, 173, 177, 178, 179, 183, 184, 185, 189, 190, 191, 195, 196,
    197]
  linkD := [198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214,
    215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232,
    233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250,
    251]
  endpoints := [[0, 0, 1, 0], [0, 1, 1, 1], [0, 2, 1, 2], [0, 3, 1, 3], [0, 4, 1, 4], [0, 5, 1,
    5], [0, 6, 1, 6], [0, 7, 1, 7], [0, 8, 1, 8], [0, 9, 1, 9], [0, 10, 1, 10], [0, 11, 1, 11],
    [0, 12, 1, 12], [0, 13, 1, 13], [0, 14, 1, 14], [0, 15, 1, 15], [0, 16, 1, 16], [0, 17, 1,
    17], [1, 0, 0, 0], [1, 0, 1, 18], [1, 0, 1, 19], [1, 0, 1, 20], [1, 1, 0, 1], [1, 1, 1, 18],
    [1, 1, 1, 19], [1, 1, 1, 20], [1, 2, 0, 2], [1, 2, 1, 18], [1, 2, 1, 19], [1, 2, 1, 20], [1,
    3, 0, 3], [1, 3, 1, 21], [1, 3, 1, 22], [1, 3, 1, 23], [1, 4, 0, 4], [1, 4, 1, 21], [1, 4,
    1, 22], [1, 4, 1, 23], [1, 5, 0, 5], [1, 5, 1, 21], [1, 5, 1, 22], [1, 5, 1, 23], [1, 6, 0,
    6], [1, 6, 1, 24], [1, 6, 1, 25], [1, 6, 1, 26], [1, 7, 0, 7], [1, 7, 1, 24], [1, 7, 1, 25],
    [1, 7, 1, 26], [1, 8, 0, 8], [1, 8, 1, 24], [1, 8, 1, 25], [1, 8, 1, 26], [1, 9, 0, 9], [1,
    9, 1, 27], [1, 9, 1, 28], [1, 9, 1, 29], [1, 10, 0, 10], [1, 10, 1, 27], [1, 10, 1, 28], [1,
    10, 1, 29], [1, 11, 0, 11], [1, 11, 1, 27], [1, 11, 1, 28], [1, 11, 1, 29], [1, 12, 0, 12],
    [1, 12, 1, 30], [1, 12, 1, 31], [1, 12, 1, 32], [1, 13, 0, 13], [1, 13, 1, 30], [1, 13, 1,
    31], [1, 13, 1, 32], [1, 14, 0, 14], [1, 14, 1, 30], [1, 14, 1, 31], [1, 14, 1, 32], [1, 15,
    0, 15], [1, 15, 1, 33], [1, 15, 1, 34], [1, 15, 1, 35], [1, 16, 0, 16], [1, 16, 1, 33], [1,
    16, 1, 34], [1, 16, 1, 35], [1, 17, 0, 17], [1, 17, 1, 33], [1, 17, 1, 34], [1, 17, 1, 35],
    [1, 18, 1, 0], [1, 18, 1, 1], [1, 18, 1, 2], [1, 18, 1, 36], [1, 18, 1, 37], [1, 18, 1, 38],
    [1, 19, 1, 0], [1, 19, 1, 1], [1, 19, 1, 2], [1, 19, 1, 39], [1, 19, 1, 40], [1, 19, 1, 41],
    [1, 20, 1, 0], [1, 20, 1, 1], [1, 20, 1, 2], [1, 20, 1, 42], [1, 20, 1, 43], [1, 20, 1, 44],
    [1, 21, 1, 3], [1, 21, 1, 4], [1, 21, 1, 5], [1, 21, 1, 36], [1, 21, 1, 37], [1, 21, 1, 38],
    [1, 22, 1, 3], [1, 22, 1, 4], [1, 22, 1, 5], [1, 22, 1, 39], [1, 22, 1, 40], [1, 22, 1, 41],
    [1, 23, 1, 3], [1, 23, 1, 4], [1, 23, 1, 5], [1, 23, 1, 42], [1, 23, 1, 43], [1, 23, 1, 44],
    [1, 24, 1, 6], [1, 24, 1, 7], [1, 24, 1, 8], [1, 24, 1, 36], [1, 24, 1, 37], [1, 24, 1, 38],
    [1, 25, 1, 6], [1, 25, 1, 7], [1, 25, 1, 8], [1, 25, 1, 39], [1, 25, 1, 40], [1, 25, 1, 41],
    [1, 26, 1, 6], [1, 26, 1, 7], [1, 26, 1, 8], [1, 26, 1, 42], [1, 26, 1, 43], [1, 26, 1, 44],
    [1, 27, 1, 9], [1, 27, 1, 10], [1, 27, 1, 11], [1, 27, 1, 36], [1, 27, 1, 37], [1, 27, 1,
    38], [1, 28, 1, 9], [1, 28, 1, 10], [1, 28, 1, 11], [1, 28, 1, 39], [1, 28, 1, 40], [1, 28,
    1, 41], [1, 29, 1, 9], [1, 29, 1, 10], [1, 29, 1, 11], [1, 29, 1, 42], [1, 29, 1, 43], [1,
    29, 1, 44], [1, 30, 1, 12], [1, 30, 1, 13], [1, 30, 1, 14], [1, 30, 1, 36], [1, 30, 1, 37],
    [1, 30, 1, 38], [1, 31, 1, 12], [1, 31, 1, 13], [1, 31, 1, 14], [1, 31, 1, 39], [1, 31, 1,
    40], [1, 31, 1, 41], [1, 32, 1, 12], [1, 32, 1, 13], [1, 32, 1, 14], [1, 32, 1, 42], [1, 32,
    1, 43], [1, 32, 1, 44], [1, 33, 1, 15], [1, 33, 1, 16], [1, 33, 1, 17], [1, 33, 1, 36], [1,
    33, 1, 37], [1, 33, 1, 38], [1, 34, 1, 15], [1, 34, 1, 16], [1, 34, 1, 17], [1, 34, 1, 39],
    [1, 34, 1, 40], [1, 34, 1, 41], [1, 35, 1, 15], [1, 35, 1, 16], [1, 35, 1, 17], [1, 35, 1,
    42], [1, 35, 1, 43], [1, 35, 1, 44], [1, 36, 1, 18], [1, 36, 1, 21], [1, 36, 1, 24], [1, 36,
    1, 27], [1, 36, 1, 30], [1, 36, 1, 33], [1, 37, 1, 18], [1, 37, 1, 21], [1, 37, 1, 24], [1,
    37, 1, 27], [1, 37, 1, 30], [1, 37, 1, 33], [1, 38, 1, 18], [1, 38, 1, 21], [1, 38, 1, 24],
    [1, 38, 1, 27], [1, 38, 1, 30], [1, 38, 1, 33], [1, 39, 1, 19], [1, 39, 1, 22], [1, 39, 1,
    25], [1, 39, 1, 28], [1, 39, 1, 31], [1, 39, 1, 34], [1, 40, 1, 19], [1, 40, 1, 22], [1, 40,
    1, 25], [1, 40, 1, 28], [1, 40, 1, 31], [1, 40, 1, 34], [1, 41, 1, 19], [1, 41, 1, 22], [1,
    41, 1, 25], [1, 41, 1, 28], [1, 41, 1, 31], [1, 41, 1, 34], [1, 42, 1, 20], [1, 42, 1, 23],
    [1, 42, 1, 26], [1, 42, 1, 29], [1, 42, 1, 32], [1, 42, 1, 35], [1, 43, 1, 20], [1, 43, 1,
    23], [1, 43, 1, 26], [1, 43, 1, 29], [1, 43, 1, 32], [1, 43, 1, 35], [1, 44, 1, 20], [1, 44,
    1, 23], [1, 44, 1, 26], [1, 44, 1, 29], [1, 44, 1, 32], [1, 44, 1, 35]]

/-- Lowered link table of the `psws=3` Rail run. -/
def capturedRail : FabricCapture where
  rail := true
  paramA := 8
  paramB := 3
  hostSwitch := [0, 1, 2, 3, 4, 5, 6, 7]
  hostUplink := [0, 1, 2, 3, 4, 5, 6, 7]
  hostDownlink := [8, 12, 16, 20, 24, 28, 32, 36]
  linkA := [9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35,
    37, 38, 39]
  linkB := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
    61, 62, 63]
  linkC := []
  linkD := []
  endpoints := [[0, 0, 1, 0], [0, 1, 1, 1], [0, 2, 1, 2], [0, 3, 1, 3], [0, 4, 1, 4], [0, 5, 1,
    5], [0, 6, 1, 6], [0, 7, 1, 7], [1, 0, 0, 0], [1, 0, 1, 8], [1, 0, 1, 9], [1, 0, 1, 10], [1,
    1, 0, 1], [1, 1, 1, 8], [1, 1, 1, 9], [1, 1, 1, 10], [1, 2, 0, 2], [1, 2, 1, 8], [1, 2, 1,
    9], [1, 2, 1, 10], [1, 3, 0, 3], [1, 3, 1, 8], [1, 3, 1, 9], [1, 3, 1, 10], [1, 4, 0, 4],
    [1, 4, 1, 8], [1, 4, 1, 9], [1, 4, 1, 10], [1, 5, 0, 5], [1, 5, 1, 8], [1, 5, 1, 9], [1, 5,
    1, 10], [1, 6, 0, 6], [1, 6, 1, 8], [1, 6, 1, 9], [1, 6, 1, 10], [1, 7, 0, 7], [1, 7, 1, 8],
    [1, 7, 1, 9], [1, 7, 1, 10], [1, 8, 1, 0], [1, 8, 1, 1], [1, 8, 1, 2], [1, 8, 1, 3], [1, 8,
    1, 4], [1, 8, 1, 5], [1, 8, 1, 6], [1, 8, 1, 7], [1, 9, 1, 0], [1, 9, 1, 1], [1, 9, 1, 2],
    [1, 9, 1, 3], [1, 9, 1, 4], [1, 9, 1, 5], [1, 9, 1, 6], [1, 9, 1, 7], [1, 10, 1, 0], [1, 10,
    1, 1], [1, 10, 1, 2], [1, 10, 1, 3], [1, 10, 1, 4], [1, 10, 1, 5], [1, 10, 1, 6], [1, 10, 1,
    7]]

/-- Exact real-Scalar capture filled by running `tests/spray_witness.rs`. -/
def captured : Capture :=
  { fatTree := capturedFatTree
    rail := capturedRail
    permuteRun :=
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
      { cutTimeNs := 15000
        entropyCount := 3
        holdNs := 10000
        saturatedPct := 100
        flowId := 0
        cutOrdinal := 15
        cutCursor := 19
        cutFifoCount := 3
        cutBlockedUntil := [22208, 23008, 19008]
        cutPrev := [2, 0, 4294967295]
        cutNext := [1, 4294967295, 0]
        cutHead := 2
        cutTail := 1
        finalOrdinal := 40
        finalReceivedPackets := 80 }
    retryCut :=
      { cutTimeNs := 10000
        cutDroppedPackets := 18
        cutLiveChoices := 12
        cutOrdinals := [12, 13, 13]
        finalDroppedPackets := 33
        finalReceivedPackets := 36
        finalOrdinals := [15, 24, 30]
        finalAckedBytes := [12000, 12000, 12000] }
    replyRun :=
      { seed := 26
        flowKey := 14268184967481459833
        choices := [2, 3, 0, 1, 1, 0, 3, 2]
        echoes := [2, 3, 0, 1, 1, 0, 3, 2]
        sendPaths := [[0, 9, 18, 11, 3],
          [0, 9, 19, 11, 3],
          [0, 8, 16, 10, 3],
          [0, 8, 17, 10, 3],
          [0, 8, 17, 10, 3],
          [0, 8, 16, 10, 3],
          [0, 9, 19, 11, 3],
          [0, 9, 18, 11, 3]]
        replyPaths := [[3, 11, 18, 9, 0],
          [3, 11, 19, 9, 0],
          [3, 10, 16, 8, 0],
          [3, 10, 17, 8, 0],
          [3, 10, 17, 8, 0],
          [3, 10, 16, 8, 0],
          [3, 11, 19, 9, 0],
          [3, 11, 18, 9, 0]] } }

theorem applies : Realized captured := sound captured (by decide +kernel)

/-- The assumptions of the path, channel and feedback theorems hold in the captured runs. -/
theorem premises : Premises captured := premises_sound captured (by decide +kernel)

theorem witnessed {c : Capture} (h : c = captured) : Realized c ∧ Premises c := by
  subst h
  exact ⟨applies, premises⟩

end SprayWitness
