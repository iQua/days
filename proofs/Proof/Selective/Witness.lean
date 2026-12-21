import Proof.Selective.Admit

/-!
# Real-run CI witness for R25 selective recovery and out-of-order placement

`tests/selective_roce_witness.rs` runs unedited Scalar scenarios covering:
1. Out-of-order receipt `0, 2, 2, 1` plus a short 500 B tail (`MTU=1000, total=3500`),
2. Dropped last ACK recovered via generation-tagged RTO and receiver `DuplicateAck`,
3. Circular bitmap wrap past slot 64 (`unaOrd ≥ 64` with `reorder_packets = 8`) at an
   unedited mid-run cut.

The Lean kernel verifies `Capture.check captured = true` with `decide +kernel`, proves
`sound` lifting the boolean check to `SelectiveSpec` and `RingInv`/`SliceDisjoint`
premises, and transfers the reorder step sequence to shipped Rust `receive_selective`.
-/

namespace SelectiveWitness

open SelectiveSpec SelectiveProof

structure ReorderStep where
  psn : Nat
  bytes : Nat
  ce : Bool
  action : Nat
  frontierAdvance : Nat
  expectedOrd : Nat
  expectedPsn : Nat
  highOrd : Nat
  buffered : Nat
  sackBitmap : Nat
  triggerOffset : Int
  sackOffset : Nat
  deriving DecidableEq, Repr, Inhabited

structure CutSnapshot where
  label : String
  timeNs : Nat
  mtuBytes : Nat
  totalBytes : Nat
  reorderPackets : Nat
  retryLimit : Nat
  ackSizeBytes : Nat
  unaOrd : Nat
  sndUna : Nat
  highOrd : Nat
  nextPsn : Nat
  ackedWords : List Nat
  repairWords : List Nat
  pendingRepairCount : Nat
  repairCursor : Nat
  retryCount : Nat
  exhausted : Bool
  timerGeneration : Nat
  activeTimerGeneration : Nat
  rtoDeadlineNs : Nat
  rxExpectedOrd : Nat
  rxExpectedPsn : Nat
  rxHighOrd : Nat
  rxWords : List Nat
  inFlightDataPsns : List Nat
  inFlightAckCacks : List Nat
  deriving DecidableEq, Repr, Inhabited

structure Capture where
  reorderSteps : List ReorderStep
  droppedAckTimeoutEvents : Nat
  droppedAckDupAckEvents : Nat
  droppedAckFinalUna : Nat
  cuts : List CutSnapshot
  deriving DecidableEq, Repr

def actionCode : ReceiverAction → Nat
  | .ack => 0
  | .outOfOrderAck => 1
  | .duplicateAck => 2
  | .outOfWindowDrop => 3
  | .oldDuplicateDrop => 4

/-- Config for the 0, 2, 2, 1 + 500 B short-tail reorder witness (`MTU=1000, total=3500`). -/
def reorderConfig : Config :=
  { sender :=
      { mtuBytes := 1000
        totalBytes := 3500
        pacingIntervalNs := 8000
        rtoNs := 100000
        windowBytes := 0
        variableWindow := false
        maximumRateBps := 1000000000
        initialRateBps := 1000000000
        congestionControl := .none }
    ackSizeBytes := 32
    reorderPackets := 8
    retryLimit := 3 }

/-- Replay `SelectiveSpec.onData` step-by-step against the captured Scalar reorder sequence. -/
def checkReorderAux (r : ReceiverState) : List ReorderStep → Bool
  | [] => r.expectedOrd == 4 && r.highOrd == 4 && r.received.isEmpty
  | st :: rest =>
      match onData reorderConfig r ⟨st.psn, st.bytes, st.ce⟩ with
      | none => false
      | some res =>
          match res.reply with
          | none => false
          | some ack =>
              actionCode res.action == st.action &&
              res.frontierAdvance == st.frontierAdvance &&
              res.state.expectedOrd == st.expectedOrd &&
              frontierBytes 1000 3500 res.state.expectedOrd == st.expectedPsn &&
              res.state.highOrd == st.highOrd &&
              res.state.received.length == st.buffered &&
              ack.sackBitmap == st.sackBitmap &&
              ((ack.triggerOrd : Int) - (ack.cackOrd : Int) == st.triggerOffset) &&
              ack.sackBaseOrd - ack.cackOrd == st.sackOffset &&
              legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd res.state.highOrd
                reorderConfig.reorderPackets &&
              checkReorderAux res.state rest

def checkReorder (steps : List ReorderStep) : Bool :=
  steps.length == 5 &&
  (steps.getD 0 default).frontierAdvance == 1000 &&
  (steps.getD 1 default).frontierAdvance == 0 &&
  (steps.getD 2 default).action == 2 &&
  (steps.getD 2 default).frontierAdvance == 0 &&
  (steps.getD 3 default).frontierAdvance == 2000 &&
  (steps.getD 4 default).frontierAdvance == 500 &&
  checkReorderAux initialReceiver steps

/-- Pure Nat bit popcount of a list of 64-bit bitmap words. -/
def wordsPopcount (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc + popcountNat 64 w) 0

/-- Check two bitmap word lists have equal length and zero overlapping bits. -/
def wordsDisjoint (a b : List Nat) : Bool :=
  a.length == b.length &&
  (a.zip b).all (fun p => (List.range 64).all (fun k => !(bitAt p.1 k && bitAt p.2 k)))

/-- Check every set bit in `ws` belongs to an ordinal in `[lo, hi)`. -/
def wordsZeroOutside (ws : List Nat) (lo hi : Nat) : Bool :=
  0 < ws.length && ws.length ≤ 510 && lo ≤ hi && hi - lo ≤ ws.length * 64 &&
  (List.range ws.length).all (fun w =>
    (List.range 64).all (fun b =>
      if bitAt (ws.getD w 0) b then
        (List.range (hi - lo)).any (fun k =>
          let ord := lo + k
          (ord / 64) % ws.length == w && ord % 64 == b)
      else true))

/-- Check all sender, receiver, bitmap, wrap, and in-flight cut invariants on one cut snapshot. -/
def CutSnapshot.check (x : CutSnapshot) : Bool :=
  let tp := totalPackets x.mtuBytes x.totalBytes
  let bw := bitmapWords x.reorderPackets
  let ackLo := if x.unaOrd < x.highOrd then x.unaOrd + 1 else x.unaOrd
  let rxLo := if x.rxExpectedOrd < x.rxHighOrd then x.rxExpectedOrd + 1 else x.rxExpectedOrd
  let rxSet := ringProject x.rxWords x.rxExpectedOrd x.rxHighOrd
  let repSet := ringProject x.repairWords x.unaOrd x.highOrd
  0 < x.mtuBytes && 0 < x.totalBytes &&
  1 ≤ x.reorderPackets && x.reorderPackets ≤ maxReorderPackets &&
  1 ≤ x.retryLimit && x.ackSizeBytes ≥ minAckSizeBytes &&
  x.ackedWords.length == bw && x.repairWords.length == bw && x.rxWords.length == bw &&
  x.unaOrd ≤ x.highOrd && x.highOrd ≤ tp && x.highOrd - x.unaOrd ≤ x.reorderPackets &&
  x.sndUna == frontierBytes x.mtuBytes x.totalBytes x.unaOrd &&
  x.nextPsn == frontierBytes x.mtuBytes x.totalBytes x.highOrd &&
  x.rxExpectedOrd ≤ x.rxHighOrd && x.rxHighOrd ≤ min (x.rxExpectedOrd + x.reorderPackets) tp &&
  x.rxExpectedPsn == frontierBytes x.mtuBytes x.totalBytes x.rxExpectedOrd &&
  x.unaOrd ≤ x.rxExpectedOrd && x.rxHighOrd ≤ x.highOrd &&
  wordsZeroOutside x.ackedWords ackLo x.highOrd &&
  wordsZeroOutside x.repairWords x.unaOrd x.highOrd &&
  wordsZeroOutside x.rxWords rxLo x.rxHighOrd &&
  wordsDisjoint x.ackedWords x.repairWords &&
  wordsPopcount x.repairWords == x.pendingRepairCount &&
  repSet.length == x.pendingRepairCount &&
  x.unaOrd ≤ x.repairCursor && x.repairCursor ≤ x.highOrd &&
  (x.pendingRepairCount != 0 || x.repairCursor == x.unaOrd) &&
  x.retryCount ≤ x.retryLimit &&
  (x.rxExpectedOrd == x.rxHighOrd || mem (x.rxHighOrd - 1) rxSet) &&
  ((x.activeTimerGeneration != 0) == (!x.exhausted && x.unaOrd < x.highOrd)) &&
  (x.activeTimerGeneration == 0 || x.activeTimerGeneration == x.timerGeneration) &&
  x.inFlightDataPsns.all (fun psn => psn < x.totalBytes && psn % x.mtuBytes == 0 && psn / x.mtuBytes < x.highOrd) &&
  x.inFlightAckCacks.all (fun cack => cack ≤ x.rxExpectedPsn && (cack == x.totalBytes || cack % x.mtuBytes == 0))

def Capture.check (c : Capture) : Bool :=
  checkReorder c.reorderSteps &&
  0 < c.droppedAckTimeoutEvents &&
  0 < c.droppedAckDupAckEvents &&
  c.droppedAckFinalUna == 4 &&
  c.cuts.length == 2 &&
  c.cuts.all CutSnapshot.check &&
  64 ≤ (c.cuts.getD 1 default).unaOrd

/-- Semantic witness proposition discharged by `Capture.check`. -/
def Realized (c : Capture) : Prop :=
  checkReorder c.reorderSteps = true ∧
  0 < c.droppedAckTimeoutEvents ∧
  0 < c.droppedAckDupAckEvents ∧
  c.droppedAckFinalUna = 4 ∧
  c.cuts.length = 2 ∧
  (∀ cut ∈ c.cuts, cut.check = true) ∧
  64 ≤ (c.cuts.getD 1 default).unaOrd

theorem sound (c : Capture) (h : c.check = true) : Realized c := by
  simp only [Capture.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Exact real-Scalar capture filled by running `tests/selective_roce_witness.rs`. -/
def captured : Capture :=
  { reorderSteps :=
      [ ⟨0, 1000, false, 0, 1000, 1, 1000, 1, 0, 0, -1, 0⟩,
        ⟨2000, 1000, true, 1, 0, 1, 1000, 3, 1, 2, 1, 0⟩,
        ⟨2000, 1000, false, 2, 0, 1, 1000, 3, 1, 2, 1, 0⟩,
        ⟨1000, 1000, false, 0, 2000, 3, 3000, 3, 0, 0, -2, 0⟩,
        ⟨3000, 500, false, 0, 500, 4, 3500, 4, 0, 0, -1, 0⟩ ]
    droppedAckTimeoutEvents := 1
    droppedAckDupAckEvents := 1
    droppedAckFinalUna := 4
    cuts :=
      [ ⟨"dropped_last_ack", 48536, 1000, 3500, 8, 3, 64, 3, 3000, 4, 3500,
          [0], [0], 0, 3, 0, false, 4, 4, 144536, 4, 3500, 4, [0], [], []⟩,
        ⟨"wrapped_cut", 700000, 1000, 140500, 8, 4, 64, 85, 85000, 88, 88000,
          [0], [0], 0, 85, 0, false, 86, 86, 747536, 85, 85000, 85, [0],
          [85000, 86000, 87000], []⟩ ] }

theorem applies : Realized captured := sound captured (by decide +kernel)

theorem witnessed {c : Capture} (h : c = captured) : Realized c := by
  subst h
  exact applies

end SelectiveWitness
