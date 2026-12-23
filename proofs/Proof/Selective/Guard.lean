import Proof.Selective.Spec
import LeanGuard.Days.RoceSelective.Semantics
import LeanGuard.Days.RoceSelectiveEventLog

/-!
# LeanGuard bridge for selective recovery (R25, decision 1110)

Proves that LeanGuard's executable selective-recovery replay
(`LeanGuard.Days.RoceSelective`, used by `days_roce_check selective-receiver`
and `days_roce_check selective-trace`) computes exactly the independently
committed Tier-1 specification `SelectiveSpec` on every receiver arrival,
pacing tick, selective ACK, targeted NACK, generation-tagged timeout, and
host RESUME.
-/

namespace SelectiveProof.Guard

open SelectiveSpec
open LeanGuard.Days.Roce (DataArrival Emission Pacer Status)

def cfgToGuard (c : SelectiveSpec.Config) : LeanGuard.Days.RoceSelective.Config :=
  ⟨c.sender, c.ackSizeBytes, c.reorderPackets, c.retryLimit⟩

def ackToGuard (a : SelectiveSpec.SelectiveAck) : LeanGuard.Days.RoceSelective.SelectiveAck :=
  ⟨a.cackOrd, a.cackPsn, a.triggerOrd, a.sackBaseOrd, a.sackBitmap, a.ceEcho⟩

def nackToGuard (n : SelectiveSpec.SelectiveNack) : LeanGuard.Days.RoceSelective.SelectiveNack :=
  ⟨n.targetOrd, n.targetPsn, n.ceEcho⟩

def actionToGuard : SelectiveSpec.ReceiverAction → LeanGuard.Days.RoceSelective.ReceiverAction
  | .ack => .ack
  | .outOfOrderAck => .outOfOrderAck
  | .duplicateAck => .duplicateAck
  | .outOfWindowDrop => .outOfWindowDrop
  | .oldDuplicateDrop => .oldDuplicateDrop

def rxToGuard (r : SelectiveSpec.ReceiverState) : LeanGuard.Days.RoceSelective.ReceiverState :=
  ⟨r.expectedOrd, r.highOrd, r.received⟩

def rxResToGuard (r : SelectiveSpec.ReceiverResult) :
    LeanGuard.Days.RoceSelective.ReceiverResult :=
  ⟨rxToGuard r.state, actionToGuard r.action, r.frontierAdvance, r.reply.map ackToGuard⟩

def timerToGuard (t : SelectiveSpec.ActiveTimer) : LeanGuard.Days.RoceSelective.ActiveTimer :=
  ⟨t.deadlineNs, t.generation⟩

def txToGuard (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.SelectiveSenderState :=
  ⟨s.unaOrd, s.highOrd, s.acked, s.pendingRepairs, s.timerGeneration,
    s.activeTimer.map timerToGuard, s.retryCount, s.exhausted, s.creditQuanta,
    s.pacer, s.nextTickNs, s.status, s.gridAnchorNs, s.firstSendTimeNs⟩

def timerChangeToGuard (tc : SelectiveSpec.TimerChange) :
    LeanGuard.Days.RoceSelective.TimerChange :=
  ⟨tc.cancelledDeadlineNs, tc.armedDeadlineNs⟩

def txResToGuard (r : SelectiveSpec.SelectiveSenderResult) :
    LeanGuard.Days.RoceSelective.SelectiveSenderResult :=
  ⟨txToGuard r.state, r.emission, timerChangeToGuard r.timerChange, r.stopQuery⟩

private theorem mem_eq (x : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.mem x s = SelectiveSpec.mem x s := rfl

private theorem insertOrd_eq (x : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.insertOrd x s = SelectiveSpec.insertOrd x s := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    unfold LeanGuard.Days.RoceSelective.insertOrd SelectiveSpec.insertOrd
    split
    · rfl
    · split
      · rfl
      · rw [ih]

private theorem eraseOrd_eq (x : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.eraseOrd x s = SelectiveSpec.eraseOrd x s := by
  induction s with
  | nil => rfl
  | cons y ys ih =>
    unfold LeanGuard.Days.RoceSelective.eraseOrd SelectiveSpec.eraseOrd
    split
    · rfl
    · split
      · rfl
      · rw [ih]

private theorem unionOrd_eq (a b : List Nat) :
    LeanGuard.Days.RoceSelective.unionOrd a b = SelectiveSpec.unionOrd a b := by
  induction a generalizing b with
  | nil => simp [LeanGuard.Days.RoceSelective.unionOrd, SelectiveSpec.unionOrd]
  | cons x xs ih =>
    induction b with
    | nil => simp [LeanGuard.Days.RoceSelective.unionOrd, SelectiveSpec.unionOrd]
    | cons y ys ihy =>
      unfold LeanGuard.Days.RoceSelective.unionOrd SelectiveSpec.unionOrd
      split
      · rw [ih]
      · split
        · rw [ih]
        · rw [ihy]

private theorem diffOrd_eq (a b : List Nat) :
    LeanGuard.Days.RoceSelective.diffOrd a b = SelectiveSpec.diffOrd a b := by
  induction a generalizing b with
  | nil => simp [LeanGuard.Days.RoceSelective.diffOrd, SelectiveSpec.diffOrd]
  | cons x xs ih =>
    induction b with
    | nil => simp [LeanGuard.Days.RoceSelective.diffOrd, SelectiveSpec.diffOrd]
    | cons y ys ihy =>
      unfold LeanGuard.Days.RoceSelective.diffOrd SelectiveSpec.diffOrd
      split
      · rw [ih]
      · split
        · rw [ih]
        · rw [ihy]

private theorem closePrefixAux_eq (fuel base : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.closePrefixAux fuel base s =
      SelectiveSpec.closePrefixAux fuel base s := by
  induction fuel generalizing base s with
  | zero => rfl
  | succ n ih =>
    unfold LeanGuard.Days.RoceSelective.closePrefixAux SelectiveSpec.closePrefixAux
    rw [mem_eq, eraseOrd_eq]
    split
    · exact ih _ _
    · rfl

private theorem closePrefix_eq (base limit : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.closePrefix base limit s =
      SelectiveSpec.closePrefix base limit s :=
  closePrefixAux_eq _ _ _

private theorem encodeSackBits_eq (s : List Nat) (sackBase limit : Nat) :
    LeanGuard.Days.RoceSelective.encodeSackBits s sackBase limit =
      SelectiveSpec.encodeSackBits s sackBase limit := rfl

private theorem filterGe_eq (lo : Nat) (s : List Nat) :
    LeanGuard.Days.RoceSelective.filterGe lo s = SelectiveSpec.filterGe lo s := rfl

private theorem rangeOrd_eq (lo hi : Nat) :
    LeanGuard.Days.RoceSelective.rangeOrd lo hi = SelectiveSpec.rangeOrd lo hi := rfl

private theorem decodeSackBits_eq (sackBase sackBitmap : Nat) :
    LeanGuard.Days.RoceSelective.decodeSackBits sackBase sackBitmap =
      SelectiveSpec.decodeSackBits sackBase sackBitmap := by
  unfold LeanGuard.Days.RoceSelective.decodeSackBits SelectiveSpec.decodeSackBits
  simp only [insertOrd_eq]

private theorem isComplete_eq (c : SelectiveSpec.Config) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard s) =
      SelectiveSpec.isComplete c s := rfl

private theorem hasSendWork_eq (c : SelectiveSpec.Config) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.hasSendWork (cfgToGuard c) (txToGuard s) =
      SelectiveSpec.hasSendWork c s := rfl

private theorem nextOrdinal_eq (c : SelectiveSpec.Config) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.nextOrdinal (cfgToGuard c) (txToGuard s) =
      SelectiveSpec.nextOrdinal c s := by
  unfold LeanGuard.Days.RoceSelective.nextOrdinal SelectiveSpec.nextOrdinal
  dsimp only [txToGuard, cfgToGuard]
  cases s.pendingRepairs <;> rfl

private theorem selectiveWindowBound_eq (c : SelectiveSpec.Config) (r : Nat)
    (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.selectiveWindowBound (cfgToGuard c) r (txToGuard s) =
      SelectiveSpec.selectiveWindowBound c r s := rfl

private theorem selectiveArmedStatus_eq (c : SelectiveSpec.Config) (r : Nat)
    (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.selectiveArmedStatus (cfgToGuard c) r (txToGuard s) =
      SelectiveSpec.selectiveArmedStatus c r s := by
  unfold LeanGuard.Days.RoceSelective.selectiveArmedStatus SelectiveSpec.selectiveArmedStatus
  rw [nextOrdinal_eq]
  cases SelectiveSpec.nextOrdinal c s <;> rfl

private theorem settleSelective_eq (c : SelectiveSpec.Config) (r : Nat)
    (s : SelectiveSpec.SelectiveSenderState) (p : Status) :
    LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) r (txToGuard s) p =
      txToGuard (SelectiveSpec.settleSelective c r s p) := by
  unfold LeanGuard.Days.RoceSelective.settleSelective SelectiveSpec.settleSelective
  rw [selectiveArmedStatus_eq]
  rfl

private theorem restartSelective_eq (c : SelectiveSpec.Config) (now : Nat)
    (ws ac : Bool) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) now ws ac (txToGuard s) =
      let r := SelectiveSpec.restartSelective c now ws ac s
      (txToGuard r.1, r.2) := by
  unfold LeanGuard.Days.RoceSelective.restartSelective SelectiveSpec.restartSelective
  dsimp only
  rw [hasSendWork_eq]
  have hp : (txToGuard s).pacer = s.pacer := rfl
  rw [hp]
  by_cases h1 : (decide (s.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c s) = true
  · simp [h1]
  · have h1f : (decide (s.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c s) = false :=
      Bool.eq_false_iff.mpr h1
    cases ws <;> simp [h1f, txToGuard, cfgToGuard]

private theorem exhaustSender_eq (c : SelectiveSpec.Config) (r : Nat) (ca : Bool)
    (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.exhaustSender (cfgToGuard c) r ca (txToGuard s) =
      txResToGuard (SelectiveSpec.exhaustSender c r ca s) := by
  unfold LeanGuard.Days.RoceSelective.exhaustSender SelectiveSpec.exhaustSender
  have hst := settleSelective_eq c r
    { s with
      pendingRepairs := []
      timerGeneration := s.timerGeneration + 1
      activeTimer := none
      exhausted := true }
    .stopped
  have hmap : Option.map (fun x => x.deadlineNs) (txToGuard s).activeTimer =
      Option.map (fun x => x.deadlineNs) s.activeTimer := by
    dsimp only [txToGuard]; cases s.activeTimer <;> rfl
  simp only [txResToGuard, timerChangeToGuard, hmap]
  change ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) r
              (txToGuard { s with
                pendingRepairs := []
                timerGeneration := s.timerGeneration + 1
                activeTimer := none
                exhausted := true })
              .stopped
            emission := none
            timerChange := _
            stopQuery := none } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
  rw [hst]

theorem validConfig_eq (c : SelectiveSpec.Config) :
    LeanGuard.Days.RoceSelective.validConfig (cfgToGuard c) = SelectiveSpec.validConfig c := rfl

theorem onData_agrees (c : SelectiveSpec.Config) (r : SelectiveSpec.ReceiverState)
    (pkt : DataArrival) :
    LeanGuard.Days.RoceSelective.onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets
      (rxToGuard r) pkt =
      (SelectiveSpec.onData c r pkt).map rxResToGuard := by
  unfold LeanGuard.Days.RoceSelective.onData SelectiveSpec.onData
  dsimp only [rxToGuard]
  by_cases hval : SelectiveSpec.validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = true
  · have hval' : LeanGuard.Days.RoceSelective.validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = true := hval
    simp only [hval, hval', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : r.expectedOrd + c.reorderPackets ≤ pkt.psn / c.sender.mtuBytes
    · simp [rxToGuard, rxResToGuard, actionToGuard, h1]
    · by_cases h2 : pkt.psn / c.sender.mtuBytes + c.reorderPackets < r.expectedOrd
      · simp [rxToGuard, rxResToGuard, actionToGuard, h1, h2]
      · by_cases h3 : pkt.psn / c.sender.mtuBytes < r.expectedOrd
        · simp [rxToGuard, rxResToGuard, actionToGuard, ackToGuard, h1, h2, h3,
            LeanGuard.Days.RoceSelective.frontierBytes, SelectiveSpec.frontierBytes,
            LeanGuard.Days.RoceSelective.sackAnchor, SelectiveSpec.sackAnchor,
            LeanGuard.Days.RoceSelective.totalPackets, SelectiveSpec.totalPackets,
            encodeSackBits_eq]
        · by_cases h4 : SelectiveSpec.mem (pkt.psn / c.sender.mtuBytes) r.received = true
          · have h4' : LeanGuard.Days.RoceSelective.mem (pkt.psn / c.sender.mtuBytes) r.received = true := h4
            simp [rxToGuard, rxResToGuard, actionToGuard, ackToGuard, h1, h2, h3, h4, h4',
              LeanGuard.Days.RoceSelective.frontierBytes, SelectiveSpec.frontierBytes,
              LeanGuard.Days.RoceSelective.sackAnchor, SelectiveSpec.sackAnchor,
              LeanGuard.Days.RoceSelective.totalPackets, SelectiveSpec.totalPackets,
              encodeSackBits_eq]
          · have h4f : SelectiveSpec.mem (pkt.psn / c.sender.mtuBytes) r.received = false := Bool.eq_false_iff.mpr h4
            have h4f' : LeanGuard.Days.RoceSelective.mem (pkt.psn / c.sender.mtuBytes) r.received = false := h4f
            simp only [h1, h2, h3, h4f, h4f', Bool.false_eq_true, ↓reduceIte, Option.map_some]
            by_cases h5 : pkt.psn / c.sender.mtuBytes = r.expectedOrd
            · simp [rxToGuard, rxResToGuard, actionToGuard, ackToGuard, h5,
                insertOrd_eq, closePrefix_eq, encodeSackBits_eq,
                LeanGuard.Days.RoceSelective.frontierBytes, SelectiveSpec.frontierBytes,
                LeanGuard.Days.RoceSelective.sackAnchor, SelectiveSpec.sackAnchor,
                LeanGuard.Days.RoceSelective.totalPackets, SelectiveSpec.totalPackets]
            · simp [rxToGuard, rxResToGuard, actionToGuard, ackToGuard, h5,
                insertOrd_eq, encodeSackBits_eq,
                LeanGuard.Days.RoceSelective.frontierBytes, SelectiveSpec.frontierBytes,
                LeanGuard.Days.RoceSelective.sackAnchor, SelectiveSpec.sackAnchor,
                LeanGuard.Days.RoceSelective.totalPackets, SelectiveSpec.totalPackets]
  · have hvalf : SelectiveSpec.validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = false :=
      Bool.eq_false_iff.mpr hval
    have hvalf' : LeanGuard.Days.RoceSelective.validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = false :=
      hvalf
    simp [hvalf, hvalf']

theorem initialSender_agrees (c : SelectiveSpec.Config) (startNs : Nat) (gated : Bool) :
    LeanGuard.Days.RoceSelective.initialSender (cfgToGuard c) startNs gated =
      txToGuard (SelectiveSpec.initialSender c startNs gated) := by
  unfold LeanGuard.Days.RoceSelective.initialSender SelectiveSpec.initialSender
  cases gated
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    let b : SelectiveSpec.SelectiveSenderState :=
      { unaOrd := 0, highOrd := 0, acked := [], pendingRepairs := [], timerGeneration := 0,
        activeTimer := none, retryCount := 0, exhausted := false, creditQuanta := 0,
        pacer := .armed, nextTickNs := some startNs, status := .blocked,
        gridAnchorNs := startNs, firstSendTimeNs := none }
    have h := selectiveArmedStatus_eq c c.sender.initialRateBps b
    change ({ txToGuard b with status := LeanGuard.Days.RoceSelective.selectiveArmedStatus (cfgToGuard c) c.sender.initialRateBps (txToGuard b) } : LeanGuard.Days.RoceSelective.SelectiveSenderState) =
      { txToGuard b with status := SelectiveSpec.selectiveArmedStatus c c.sender.initialRateBps b }
    rw [h]
  · simp [txToGuard]

private theorem map_deadline_tx (s : SelectiveSpec.SelectiveSenderState) :
    Option.map LeanGuard.Days.RoceSelective.ActiveTimer.deadlineNs (txToGuard s).activeTimer =
      Option.map SelectiveSpec.ActiveTimer.deadlineNs s.activeTimer := by
  dsimp only [txToGuard]; cases s.activeTimer <;> rfl

private theorem onTick_tail (c : SelectiveSpec.Config) (rateBps nowNs controllerDueNs : Nat)
    (withinStop : Bool) (sent : SelectiveSpec.SelectiveSenderState)
    (em : Option Emission) (arm : Option Nat) :
    let (schL, qL, psL) :=
      if LeanGuard.Days.RoceSelective.hasSendWork (cfgToGuard c) (txToGuard sent) then
        let tick := nowNs + (cfgToGuard c).sender.pacingIntervalNs
        if withinStop then
          let closePark := em.isSome &&
            LeanGuard.Days.RoceSelective.selectiveWindowBound (cfgToGuard c) rateBps (txToGuard sent) &&
            !((cfgToGuard c).sender.variableWindow && controllerDueNs ≤ tick) &&
            ((txToGuard sent).activeTimer.map LeanGuard.Days.RoceSelective.ActiveTimer.deadlineNs != some tick)
          if closePark then ({ txToGuard sent with pacer := .parked, nextTickNs := none }, some tick, Status.blocked)
          else ({ txToGuard sent with pacer := .armed, nextTickNs := some tick }, some tick, Status.blocked)
        else ({ txToGuard sent with pacer := .stopped, nextTickNs := some tick }, some tick, Status.stopped)
      else ({ txToGuard sent with pacer := .parked, nextTickNs := none }, none, Status.blocked)
    let (schR, qR, psR) :=
      if SelectiveSpec.hasSendWork c sent then
        let tick := nowNs + c.sender.pacingIntervalNs
        if withinStop then
          let closePark := em.isSome &&
            SelectiveSpec.selectiveWindowBound c rateBps sent &&
            !(c.sender.variableWindow && controllerDueNs ≤ tick) &&
            (sent.activeTimer.map SelectiveSpec.ActiveTimer.deadlineNs != some tick)
          if closePark then ({ sent with pacer := .parked, nextTickNs := none }, some tick, Status.blocked)
          else ({ sent with pacer := .armed, nextTickNs := some tick }, some tick, Status.blocked)
        else ({ sent with pacer := .stopped, nextTickNs := some tick }, some tick, Status.stopped)
      else ({ sent with pacer := .parked, nextTickNs := none }, none, Status.blocked)
    ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps schL psL
       emission := em, timerChange := ⟨none, arm⟩, stopQuery := qL } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
    txResToGuard { state := SelectiveSpec.settleSelective c rateBps schR psR
                   emission := em, timerChange := ⟨none, arm⟩, stopQuery := qR } := by
  dsimp only
  rw [hasSendWork_eq, selectiveWindowBound_eq, map_deadline_tx]
  have hfin : ∀ (u : SelectiveSpec.SelectiveSenderState) (q : Option Nat) (ps : Status),
      ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps (txToGuard u) ps
         emission := em, timerChange := ⟨none, arm⟩, stopQuery := q } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
      txResToGuard { state := SelectiveSpec.settleSelective c rateBps u ps
                     emission := em, timerChange := ⟨none, arm⟩, stopQuery := q } := by
    intro u q ps; rw [settleSelective_eq]; rfl
  by_cases hw : SelectiveSpec.hasSendWork c sent = true
  · simp only [hw, ↓reduceIte]
    cases withinStop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hfin { sent with pacer := .stopped, nextTickNs := some (nowNs + c.sender.pacingIntervalNs) }
        (some (nowNs + c.sender.pacingIntervalNs)) .stopped
    · simp only [↓reduceIte]
      by_cases hcp : (em.isSome && SelectiveSpec.selectiveWindowBound c rateBps sent &&
          !(c.sender.variableWindow && decide (controllerDueNs ≤ nowNs + c.sender.pacingIntervalNs)) &&
          (Option.map SelectiveSpec.ActiveTimer.deadlineNs sent.activeTimer != some (nowNs + c.sender.pacingIntervalNs))) = true
      · have hcpL : (em.isSome && SelectiveSpec.selectiveWindowBound c rateBps sent &&
            !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ nowNs + (cfgToGuard c).sender.pacingIntervalNs)) &&
            (Option.map SelectiveSpec.ActiveTimer.deadlineNs sent.activeTimer != some (nowNs + (cfgToGuard c).sender.pacingIntervalNs))) = true := hcp
        simp only [hcp, hcpL, ↓reduceIte]
        exact hfin { sent with pacer := .parked, nextTickNs := none }
          (some (nowNs + c.sender.pacingIntervalNs)) .blocked
      · have hcpf : (em.isSome && SelectiveSpec.selectiveWindowBound c rateBps sent &&
            !(c.sender.variableWindow && decide (controllerDueNs ≤ nowNs + c.sender.pacingIntervalNs)) &&
            (Option.map SelectiveSpec.ActiveTimer.deadlineNs sent.activeTimer != some (nowNs + c.sender.pacingIntervalNs))) = false :=
          Bool.eq_false_iff.mpr hcp
        have hcpfL : (em.isSome && SelectiveSpec.selectiveWindowBound c rateBps sent &&
            !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ nowNs + (cfgToGuard c).sender.pacingIntervalNs)) &&
            (Option.map SelectiveSpec.ActiveTimer.deadlineNs sent.activeTimer != some (nowNs + (cfgToGuard c).sender.pacingIntervalNs))) = false := hcpf
        simp only [hcpf, hcpfL, Bool.false_eq_true, ↓reduceIte]
        exact hfin { sent with pacer := .armed, nextTickNs := some (nowNs + c.sender.pacingIntervalNs) }
          (some (nowNs + c.sender.pacingIntervalNs)) .blocked
  · have hwf : SelectiveSpec.hasSendWork c sent = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    exact hfin { sent with pacer := .parked, nextTickNs := none } none .blocked

theorem onTick_agrees (c : SelectiveSpec.Config) (rateBps nowNs controllerDueNs : Nat)
    (withinStop : Bool) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.onTick (cfgToGuard c) rateBps nowNs controllerDueNs withinStop
      (txToGuard s) =
      txResToGuard (SelectiveSpec.onTick c rateBps nowNs controllerDueNs withinStop s) := by
  unfold LeanGuard.Days.RoceSelective.onTick SelectiveSpec.onTick
  dsimp only
  have hce : (LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard s) || (txToGuard s).exhausted) =
      (SelectiveSpec.isComplete c s || s.exhausted) := rfl
  rw [hce]
  by_cases h1 : (SelectiveSpec.isComplete c s || s.exhausted) = true
  · simp only [h1, ↓reduceIte]
    have hst := settleSelective_eq c rateBps { s with pacer := .parked, nextTickNs := none }
      (if s.exhausted then .stopped else .blocked)
    simpa [txResToGuard, timerChangeToGuard, txToGuard, ← hst]
  · have h1f : (SelectiveSpec.isComplete c s || s.exhausted) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    rw [selectiveWindowBound_eq]
    by_cases h2 : SelectiveSpec.selectiveWindowBound c rateBps s = true
    · simp only [h2, ↓reduceIte]
      have hst := settleSelective_eq c rateBps { s with pacer := .parked, nextTickNs := none } .blocked
      simpa [txResToGuard, timerChangeToGuard, txToGuard, ← hst]
    · have h2f : SelectiveSpec.selectiveWindowBound c rateBps s = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      rw [nextOrdinal_eq]
      cases SelectiveSpec.nextOrdinal c s with
      | none => exact onTick_tail c rateBps nowNs controllerDueNs withinStop s none none
      | some ord =>
        dsimp only
        by_cases hcov : LeanGuard.Days.Roce.packetCost (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord) ≤
            s.creditQuanta + LeanGuard.Days.Roce.tickCredit c.sender rateBps
        · have hcovL : LeanGuard.Days.Roce.packetCost
              (LeanGuard.Days.RoceSelective.sizeOfOrd (cfgToGuard c).sender.mtuBytes (cfgToGuard c).sender.totalBytes ord) ≤
              (txToGuard s).creditQuanta + LeanGuard.Days.Roce.tickCredit (cfgToGuard c).sender rateBps := hcov
          simp only [hcov, hcovL, ↓reduceIte]
          by_cases hrep : (!s.pendingRepairs.isEmpty) = true
          · have hrepL : (!(txToGuard s).pendingRepairs.isEmpty) = true := hrep
            simp only [hrep, hrepL, ↓reduceIte, eraseOrd_eq]
            exact onTick_tail c rateBps nowNs controllerDueNs withinStop
              { s with
                creditQuanta := s.creditQuanta + LeanGuard.Days.Roce.tickCredit c.sender rateBps -
                  LeanGuard.Days.Roce.packetCost (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord)
                pendingRepairs := eraseOrd ord s.pendingRepairs } _ none
          · have hrepf : (!s.pendingRepairs.isEmpty) = false := Bool.eq_false_iff.mpr hrep
            have hrepfL : (!(txToGuard s).pendingRepairs.isEmpty) = false := hrepf
            simp only [hrepf, hrepfL, Bool.false_eq_true, ↓reduceIte]
            by_cases hout : (!decide (s.unaOrd < s.highOrd)) = true
            · have houtL : (!decide ((txToGuard s).unaOrd < (txToGuard s).highOrd)) = true := hout
              simp only [hout, houtL, ↓reduceIte]
              exact onTick_tail c rateBps nowNs controllerDueNs withinStop
                { s with
                  creditQuanta := s.creditQuanta + LeanGuard.Days.Roce.tickCredit c.sender rateBps -
                    LeanGuard.Days.Roce.packetCost (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord)
                  highOrd := s.highOrd + 1
                  timerGeneration := s.timerGeneration + 1
                  activeTimer := some ⟨nowNs + c.sender.rtoNs, s.timerGeneration + 1⟩
                  firstSendTimeNs := s.firstSendTimeNs.orElse (fun () => some nowNs) }
                _ (some (nowNs + c.sender.rtoNs))
            · have houtf : (!decide (s.unaOrd < s.highOrd)) = false := Bool.eq_false_iff.mpr hout
              have houtfL : (!decide ((txToGuard s).unaOrd < (txToGuard s).highOrd)) = false := houtf
              simp only [houtf, houtfL, Bool.false_eq_true, ↓reduceIte]
              exact onTick_tail c rateBps nowNs controllerDueNs withinStop
                { s with
                  creditQuanta := s.creditQuanta + LeanGuard.Days.Roce.tickCredit c.sender rateBps -
                    LeanGuard.Days.Roce.packetCost (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord)
                  highOrd := s.highOrd + 1
                  firstSendTimeNs := s.firstSendTimeNs.orElse (fun () => some nowNs) }
                _ none
        · have hcovL : ¬ LeanGuard.Days.Roce.packetCost
              (LeanGuard.Days.RoceSelective.sizeOfOrd (cfgToGuard c).sender.mtuBytes (cfgToGuard c).sender.totalBytes ord) ≤
              (txToGuard s).creditQuanta + LeanGuard.Days.Roce.tickCredit (cfgToGuard c).sender rateBps := hcov
          simp only [hcov, hcovL, ↓reduceIte]
          exact onTick_tail c rateBps nowNs controllerDueNs withinStop
            { s with creditQuanta := s.creditQuanta + LeanGuard.Days.Roce.tickCredit c.sender rateBps }
            none none

/-- The class-paused tick of LeanGuard's replay is the blocked tick. -/
theorem onBlockedTick_agrees (row : LeanGuard.Days.RoceSelectiveEventLog.SenderRow)
    (c : SelectiveSpec.Config) (rateBps : Nat) (floor : Option Nat)
    (s : SelectiveSpec.SelectiveSenderState) (tick : row.kind = .tick) (paused : row.classPaused = true)
    (config : row.config = cfgToGuard c) :
    LeanGuard.Days.RoceSelectiveEventLog.replaySenderStep row rateBps floor (txToGuard s) =
      some (txResToGuard (SelectiveSpec.onBlockedTick c rateBps s)) := by
  unfold LeanGuard.Days.RoceSelectiveEventLog.replaySenderStep SelectiveSpec.onBlockedTick
  simp only [tick, paused, ite_true, config]
  exact congrArg some (congrArg (fun x => (⟨x, none, ⟨none, none⟩, none⟩ :
    LeanGuard.Days.RoceSelective.SelectiveSenderResult))
    (settleSelective_eq c rateBps { s with pacer := .parked, nextTickNs := none } _))

theorem onAck_agrees (c : SelectiveSpec.Config) (rateBps nowNs controllerDueNs : Nat)
    (ack : SelectiveSpec.SelectiveAck) (withinStop : Bool) (windowParkFloor : Option Nat)
    (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.onAck (cfgToGuard c) rateBps nowNs controllerDueNs
      (ackToGuard ack) withinStop windowParkFloor (txToGuard s) =
      (SelectiveSpec.onAck c rateBps nowNs controllerDueNs ack withinStop windowParkFloor s).map
        txResToGuard := by
  unfold LeanGuard.Days.RoceSelective.onAck SelectiveSpec.onAck
  dsimp only
  by_cases hbad : (ack.cackPsn != SelectiveSpec.frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd ||
      !SelectiveSpec.legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets) = true
  · have hbadL : ((ackToGuard ack).cackPsn != LeanGuard.Days.RoceSelective.frontierBytes (cfgToGuard c).sender.mtuBytes
          (cfgToGuard c).sender.totalBytes (ackToGuard ack).cackOrd ||
        !LeanGuard.Days.RoceSelective.legalAckAnchor (ackToGuard ack).cackOrd (ackToGuard ack).triggerOrd
          (ackToGuard ack).sackBaseOrd (txToGuard s).highOrd (cfgToGuard c).reorderPackets) = true := hbad
    simp [hbad, hbadL]
  · have hbadf : (ack.cackPsn != SelectiveSpec.frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd ||
        !SelectiveSpec.legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets) = false :=
      Bool.eq_false_iff.mpr hbad
    have hbadfL : ((ackToGuard ack).cackPsn != LeanGuard.Days.RoceSelective.frontierBytes (cfgToGuard c).sender.mtuBytes
          (cfgToGuard c).sender.totalBytes (ackToGuard ack).cackOrd ||
        !LeanGuard.Days.RoceSelective.legalAckAnchor (ackToGuard ack).cackOrd (ackToGuard ack).triggerOrd
          (ackToGuard ack).sackBaseOrd (txToGuard s).highOrd (cfgToGuard c).reorderPackets) = false := hbadf
    simp only [hbadf, hbadfL, Bool.false_eq_true, ↓reduceIte]
    by_cases hexh : s.exhausted = true
    · have hexhL : (txToGuard s).exhausted = true := hexh
      simp only [hexh, hexhL, ↓reduceIte]
      have hst := settleSelective_eq c rateBps s s.status
      simpa [txResToGuard, timerChangeToGuard, txToGuard, ← hst]
    · have hexhf : s.exhausted = false := Bool.eq_false_iff.mpr hexh
      have hexhfL : (txToGuard s).exhausted = false := hexhf
      simp only [hexhf, hexhfL, Bool.false_eq_true, ↓reduceIte, decodeSackBits_eq, insertOrd_eq,
        unionOrd_eq, closePrefix_eq, diffOrd_eq, filterGe_eq]
      let baseUna := max s.unaOrd ack.cackOrd
      let rawEv := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
      let inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
      let merged := unionOrd (filterGe baseUna s.acked) inFlight
      let cp := closePrefix baseUna s.highOrd merged
      let updated : SelectiveSpec.SelectiveSenderState :=
        { s with
          unaOrd := cp.1
          acked := cp.2
          pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
          timerGeneration := if cp.1 > s.unaOrd then s.timerGeneration + 1 else s.timerGeneration
          activeTimer := if cp.1 > s.unaOrd then
            if cp.1 < s.highOrd then some ⟨nowNs + c.sender.rtoNs, s.timerGeneration + 1⟩ else none
            else s.activeTimer
          retryCount := if cp.1 > s.unaOrd then 0 else s.retryCount }
      have hmap : Option.map (fun x => x.deadlineNs) (txToGuard s).activeTimer =
          Option.map (fun x => x.deadlineNs) s.activeTimer := by
        dsimp only [txToGuard]; cases s.activeTimer <;> rfl
      have hfin : ∀ (u : SelectiveSpec.SelectiveSenderState) (q : Option Nat) (tc : SelectiveSpec.TimerChange),
          some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps (txToGuard u) (txToGuard u).status
                  emission := none
                  timerChange := timerChangeToGuard tc
                  stopQuery := q } :
                LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
          some (txResToGuard { state := SelectiveSpec.settleSelective c rateBps u u.status
                               emission := none
                               timerChange := tc
                               stopQuery := q }) := by
        intro u q tc
        change some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps (txToGuard u) u.status
                       emission := none
                       timerChange := timerChangeToGuard tc
                       stopQuery := q } :
                     LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
        rw [settleSelective_eq]; rfl
      have hbase : max (txToGuard s).unaOrd (ackToGuard ack).cackOrd = baseUna := rfl
      have hraw : insertOrd (ackToGuard ack).triggerOrd (decodeSackBits (ackToGuard ack).sackBaseOrd (ackToGuard ack).sackBitmap) = rawEv := rfl
      have hcpL : closePrefix baseUna (txToGuard s).highOrd (unionOrd (filterGe baseUna (txToGuard s).acked) inFlight) = cp := rfl
      have hcpR : closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
          (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
            (List.filter (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))
              (insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)))) = cp := rfl
      rw [hbase, hraw]
      have hinL : List.filter (fun x => decide (baseUna ≤ x ∧ x < (txToGuard s).highOrd)) rawEv = inFlight := rfl
      rw [hinL, hcpL, hcpR]
      have hbranchAdv : ∀ (u : SelectiveSpec.SelectiveSenderState) (tc : SelectiveSpec.TimerChange),
          some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
                    (if (decide ((txToGuard u).pacer = Pacer.armed) || !LeanGuard.Days.RoceSelective.hasSendWork (cfgToGuard c) (txToGuard u)) = true then
                       (txToGuard u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (LeanGuard.Days.RoceSelective.selectiveWindowBound (cfgToGuard c) rateBps (txToGuard u) &&
                                 !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (txToGuard u, none)
                             else if withinStop = true then
                               ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else
                               ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard u)
                       | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard u)).1
                    (if (decide ((txToGuard u).pacer = Pacer.armed) || !LeanGuard.Days.RoceSelective.hasSendWork (cfgToGuard c) (txToGuard u)) = true then
                       (txToGuard u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (LeanGuard.Days.RoceSelective.selectiveWindowBound (cfgToGuard c) rateBps (txToGuard u) &&
                                 !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (txToGuard u, none)
                             else if withinStop = true then
                               ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else
                               ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard u)
                       | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard u)).1.status
                  emission := none
                  timerChange := timerChangeToGuard tc
                  stopQuery := (if (decide ((txToGuard u).pacer = Pacer.armed) || !LeanGuard.Days.RoceSelective.hasSendWork (cfgToGuard c) (txToGuard u)) = true then
                       (txToGuard u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (LeanGuard.Days.RoceSelective.selectiveWindowBound (cfgToGuard c) rateBps (txToGuard u) &&
                                 !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (txToGuard u, none)
                             else if withinStop = true then
                               ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else
                               ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard u)
                       | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard u)).2 } :
                LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
          Option.map txResToGuard (some {
                  state := SelectiveSpec.settleSelective c rateBps
                    (if (decide (u.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c u) = true then (u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (SelectiveSpec.selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (u, none)
                             else if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else SelectiveSpec.restartSelective c nowNs withinStop true u
                       | none => SelectiveSpec.restartSelective c nowNs withinStop false u).1
                    (if (decide (u.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c u) = true then (u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (SelectiveSpec.selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (u, none)
                             else if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else SelectiveSpec.restartSelective c nowNs withinStop true u
                       | none => SelectiveSpec.restartSelective c nowNs withinStop false u).1.status
                  emission := none
                  timerChange := tc
                  stopQuery := (if (decide (u.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c u) = true then (u, none)
                     else
                       match windowParkFloor with
                       | some fl =>
                           if nowNs ≤ fl then
                             if (SelectiveSpec.selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (controllerDueNs ≤ fl))) = true then
                               (u, none)
                             else if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else SelectiveSpec.restartSelective c nowNs withinStop true u
                       | none => SelectiveSpec.restartSelective c nowNs withinStop false u).2 }) := by
        intro u tc
        rw [hasSendWork_eq, selectiveWindowBound_eq]
        have hp : (txToGuard u).pacer = u.pacer := rfl
        rw [hp]
        by_cases hskip : (decide (u.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c u) = true
        · simp only [hskip, ↓reduceIte]; exact hfin u none tc
        · have hskipf : (decide (u.pacer = Pacer.armed) || !SelectiveSpec.hasSendWork c u) = false :=
            Bool.eq_false_iff.mpr hskip
          simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
          cases windowParkFloor with
          | none =>
            dsimp only; rw [restartSelective_eq]; exact hfin _ _ tc
          | some fl =>
            dsimp only
            by_cases hle : nowNs ≤ fl
            · simp only [hle, ↓reduceIte]
              by_cases hwb : (SelectiveSpec.selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (controllerDueNs ≤ fl))) = true
              · have hwbL : (SelectiveSpec.selectiveWindowBound c rateBps u && !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ fl))) = true := hwb
                simp only [hwb, hwbL, ↓reduceIte]; exact hfin u none tc
              · have hwbf : (SelectiveSpec.selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (controllerDueNs ≤ fl))) = false :=
                  Bool.eq_false_iff.mpr hwb
                have hwbfL : (SelectiveSpec.selectiveWindowBound c rateBps u && !((cfgToGuard c).sender.variableWindow && decide (controllerDueNs ≤ fl))) = false := hwbf
                simp only [hwbf, hwbfL, Bool.false_eq_true, ↓reduceIte]
                cases withinStop
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hfin { u with pacer := .stopped, nextTickNs := some fl, status := .stopped } (some fl) tc
                · simp only [↓reduceIte]
                  exact hfin { u with pacer := .armed, nextTickNs := some fl } (some fl) tc
            · simp only [hle, ↓reduceIte]
              rw [restartSelective_eq]; exact hfin _ _ tc
      by_cases hadv : cp.1 > s.unaOrd
      · have hadvL : cp.1 > (txToGuard s).unaOrd := hadv
        simp only [hadv, hadvL, ↓reduceIte]
        by_cases hlt : cp.1 < s.highOrd
        · have hltL : cp.1 < (txToGuard s).highOrd := hlt
          simp only [hlt, hltL, ↓reduceIte, hmap]
          exact hbranchAdv
            { s with
              unaOrd := cp.1, acked := cp.2
              pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
              timerGeneration := s.timerGeneration + 1
              activeTimer := some ⟨nowNs + c.sender.rtoNs, s.timerGeneration + 1⟩
              retryCount := 0
              exhausted := false }
            ⟨Option.map (fun x => x.deadlineNs) s.activeTimer, some (nowNs + c.sender.rtoNs)⟩
        · have hltL : ¬ cp.1 < (txToGuard s).highOrd := hlt
          simp only [hlt, hltL, ↓reduceIte, hmap]
          exact hbranchAdv
            { s with
              unaOrd := cp.1, acked := cp.2
              pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
              timerGeneration := s.timerGeneration + 1
              activeTimer := none
              retryCount := 0
              exhausted := false }
            ⟨Option.map (fun x => x.deadlineNs) s.activeTimer, none⟩
      · have hadvL : ¬ cp.1 > (txToGuard s).unaOrd := hadv
        simp only [hadv, hadvL, ↓reduceIte]
        have hbranchNoAdv : ∀ (u : SelectiveSpec.SelectiveSenderState),
            some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
                      (match windowParkFloor with
                       | some fl =>
                           if (((ackToGuard ack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard u) && (cfgToGuard c).sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (txToGuard u, none)
                       | none => (txToGuard u, none)).1
                      (match windowParkFloor with
                       | some fl =>
                           if (((ackToGuard ack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard u) && (cfgToGuard c).sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (txToGuard u, none)
                       | none => (txToGuard u, none)).1.status
                    emission := none
                    timerChange := ⟨none, none⟩
                    stopQuery := (match windowParkFloor with
                       | some fl =>
                           if (((ackToGuard ack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard u) && (cfgToGuard c).sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ txToGuard u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ txToGuard u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (txToGuard u, none)
                       | none => (txToGuard u, none)).2 } :
                  LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
            Option.map txResToGuard (some {
                    state := SelectiveSpec.settleSelective c rateBps
                      (match windowParkFloor with
                       | some fl =>
                           if ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !SelectiveSpec.isComplete c u && c.sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (u, none)
                       | none => (u, none)).1
                      (match windowParkFloor with
                       | some fl =>
                           if ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !SelectiveSpec.isComplete c u && c.sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (u, none)
                       | none => (u, none)).1.status
                    emission := none
                    timerChange := ⟨none, none⟩
                    stopQuery := (match windowParkFloor with
                       | some fl =>
                           if ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                               !SelectiveSpec.isComplete c u && c.sender.variableWindow &&
                               decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true then
                             if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                             else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                           else (u, none)
                       | none => (u, none)).2 }) := by
          intro u
          rw [isComplete_eq]
          cases windowParkFloor with
          | none => dsimp only; exact hfin u none ⟨none, none⟩
          | some fl =>
            dsimp only
            by_cases hre : ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                !SelectiveSpec.isComplete c u && c.sender.variableWindow &&
                decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true
            · have hreL : (((ackToGuard ack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                  !SelectiveSpec.isComplete c u && (cfgToGuard c).sender.variableWindow &&
                  decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true := hre
              simp only [hre, hreL, ↓reduceIte]
              cases withinStop
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact hfin { u with pacer := .stopped, nextTickNs := some fl, status := .stopped } (some fl) ⟨none, none⟩
              · simp only [↓reduceIte]
                exact hfin { u with pacer := .armed, nextTickNs := some fl } (some fl) ⟨none, none⟩
            · have href : ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                  !SelectiveSpec.isComplete c u && c.sender.variableWindow &&
                  decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = false := Bool.eq_false_iff.mpr hre
              have hrefL : (((ackToGuard ack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                  !SelectiveSpec.isComplete c u && (cfgToGuard c).sender.variableWindow &&
                  decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = false := href
              simp only [href, hrefL, Bool.false_eq_true, ↓reduceIte]
              exact hfin u none ⟨none, none⟩
        exact hbranchNoAdv
          { s with
            unaOrd := cp.1, acked := cp.2
            pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
            exhausted := false }

theorem onNack_agrees (c : SelectiveSpec.Config) (rateBps nowNs controllerDueNs : Nat)
    (nack : SelectiveSpec.SelectiveNack) (withinStop : Bool) (windowParkFloor : Option Nat)
    (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.onNack (cfgToGuard c) rateBps nowNs controllerDueNs
      (nackToGuard nack) withinStop windowParkFloor (txToGuard s) =
      (SelectiveSpec.onNack c rateBps nowNs controllerDueNs nack withinStop windowParkFloor s).map
        txResToGuard := by
  unfold LeanGuard.Days.RoceSelective.onNack SelectiveSpec.onNack
  dsimp only
  have hfin : ∀ (u : SelectiveSpec.SelectiveSenderState) (q : Option Nat) (tc : SelectiveSpec.TimerChange),
      some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps (txToGuard u) (txToGuard u).status
              emission := none
              timerChange := timerChangeToGuard tc
              stopQuery := q } :
            LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
      some (txResToGuard { state := SelectiveSpec.settleSelective c rateBps u u.status
                           emission := none
                           timerChange := tc
                           stopQuery := q }) := by
    intro u q tc
    change some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps (txToGuard u) u.status
                   emission := none
                   timerChange := timerChangeToGuard tc
                   stopQuery := q } :
                 LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
    rw [settleSelective_eq]; rfl
  by_cases hbad : (decide (nack.targetOrd ≥ s.highOrd) ||
      nack.targetPsn != SelectiveSpec.psnOfOrd c.sender.mtuBytes nack.targetOrd) = true
  · have hbadL : (decide ((nackToGuard nack).targetOrd ≥ (txToGuard s).highOrd) ||
        (nackToGuard nack).targetPsn != LeanGuard.Days.RoceSelective.psnOfOrd (cfgToGuard c).sender.mtuBytes (nackToGuard nack).targetOrd) = true := hbad
    simp [hbad, hbadL]
  · have hbadf : (decide (nack.targetOrd ≥ s.highOrd) ||
        nack.targetPsn != SelectiveSpec.psnOfOrd c.sender.mtuBytes nack.targetOrd) = false := Bool.eq_false_iff.mpr hbad
    have hbadfL : (decide ((nackToGuard nack).targetOrd ≥ (txToGuard s).highOrd) ||
        (nackToGuard nack).targetPsn != LeanGuard.Days.RoceSelective.psnOfOrd (cfgToGuard c).sender.mtuBytes (nackToGuard nack).targetOrd) = false := hbadf
    simp only [hbadf, hbadfL, Bool.false_eq_true, ↓reduceIte]
    by_cases hdone : (s.exhausted || SelectiveSpec.isComplete c s) = true
    · have hdoneL : ((txToGuard s).exhausted || LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard s)) = true := hdone
      simp only [hdone, hdoneL, ↓reduceIte]
      exact hfin s none ⟨none, none⟩
    · have hdonef : (s.exhausted || SelectiveSpec.isComplete c s) = false := Bool.eq_false_iff.mpr hdone
      have hdonefL : ((txToGuard s).exhausted || LeanGuard.Days.RoceSelective.isComplete (cfgToGuard c) (txToGuard s)) = false := hdonef
      simp only [hdonef, hdonefL, Bool.false_eq_true, ↓reduceIte]
      by_cases hstale : (decide (nack.targetOrd < s.unaOrd) ||
          SelectiveSpec.mem nack.targetOrd s.acked || SelectiveSpec.mem nack.targetOrd s.pendingRepairs) = true
      · have hstaleL : (decide ((nackToGuard nack).targetOrd < (txToGuard s).unaOrd) ||
            LeanGuard.Days.RoceSelective.mem (nackToGuard nack).targetOrd (txToGuard s).acked ||
            LeanGuard.Days.RoceSelective.mem (nackToGuard nack).targetOrd (txToGuard s).pendingRepairs) = true := hstale
        simp only [hstale, hstaleL, ↓reduceIte]
        cases windowParkFloor with
        | none => exact hfin s none ⟨none, none⟩
        | some fl =>
          by_cases hre : ((nack.ceEcho && decide (c.sender.congestionControl = .dcqcn)) &&
              c.sender.variableWindow && decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true
          · have hreL : (((nackToGuard nack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = .dcqcn)) &&
                (cfgToGuard c).sender.variableWindow && decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = true := hre
            simp only [hre, hreL, ↓reduceIte]
            cases withinStop
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hfin { s with pacer := .stopped, nextTickNs := some fl, status := .stopped } (some fl) ⟨none, none⟩
            · simp only [↓reduceIte]
              exact hfin { s with pacer := .armed, nextTickNs := some fl } (some fl) ⟨none, none⟩
          · have href : ((nack.ceEcho && decide (c.sender.congestionControl = .dcqcn)) &&
                c.sender.variableWindow && decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = false :=
              Bool.eq_false_iff.mpr hre
            have hrefL : (((nackToGuard nack).ceEcho && decide ((cfgToGuard c).sender.congestionControl = .dcqcn)) &&
                (cfgToGuard c).sender.variableWindow && decide (nowNs ≤ fl) && decide (controllerDueNs ≤ fl)) = false := href
            simp only [href, hrefL, Bool.false_eq_true, ↓reduceIte]
            exact hfin s none ⟨none, none⟩
      · have hstalef : (decide (nack.targetOrd < s.unaOrd) ||
            SelectiveSpec.mem nack.targetOrd s.acked || SelectiveSpec.mem nack.targetOrd s.pendingRepairs) = false :=
          Bool.eq_false_iff.mpr hstale
        have hstalefL : (decide ((nackToGuard nack).targetOrd < (txToGuard s).unaOrd) ||
            LeanGuard.Days.RoceSelective.mem (nackToGuard nack).targetOrd (txToGuard s).acked ||
            LeanGuard.Days.RoceSelective.mem (nackToGuard nack).targetOrd (txToGuard s).pendingRepairs) = false := hstalef
        simp only [hstalef, hstalefL, Bool.false_eq_true, ↓reduceIte]
        by_cases hexh : (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = true
        · have hexhL : (decide ((nackToGuard nack).targetOrd = (txToGuard s).unaOrd) &&
              decide ((txToGuard s).retryCount ≥ (cfgToGuard c).retryLimit)) = true := hexh
          simp only [hexh, hexhL, ↓reduceIte, exhaustSender_eq]; rfl
        · have hexhf : (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = false :=
            Bool.eq_false_iff.mpr hexh
          have hexhfL : (decide ((nackToGuard nack).targetOrd = (txToGuard s).unaOrd) &&
              decide ((txToGuard s).retryCount ≥ (cfgToGuard c).retryLimit)) = false := hexhf
          simp only [hexhf, hexhfL, Bool.false_eq_true, ↓reduceIte, insertOrd_eq]
          have hmap : Option.map (fun x => x.deadlineNs) (txToGuard s).activeTimer =
              Option.map (fun x => x.deadlineNs) s.activeTimer := by
            dsimp only [txToGuard]; cases s.activeTimer <;> rfl
          let updated : SelectiveSpec.SelectiveSenderState :=
            { s with
              pendingRepairs := insertOrd nack.targetOrd s.pendingRepairs
              timerGeneration := s.timerGeneration + 1
              activeTimer := some ⟨nowNs + c.sender.rtoNs, s.timerGeneration + 1⟩
              retryCount := if nack.targetOrd = s.unaOrd then s.retryCount + 1 else s.retryCount }
          let tc : SelectiveSpec.TimerChange := ⟨Option.map (fun x => x.deadlineNs) s.activeTimer, some (nowNs + c.sender.rtoNs)⟩
          have hbranchNack :
              some ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
                        (if (txToGuard updated).pacer = Pacer.armed then (txToGuard updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ txToGuard updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ txToGuard updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard updated)
                           | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).1
                        (if (txToGuard updated).pacer = Pacer.armed then (txToGuard updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ txToGuard updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ txToGuard updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard updated)
                           | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).1.status
                      emission := none
                      timerChange := timerChangeToGuard tc
                      stopQuery := (if (txToGuard updated).pacer = Pacer.armed then (txToGuard updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ txToGuard updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ txToGuard updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop true (txToGuard updated)
                           | none => LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).2 } :
                    LeanGuard.Days.RoceSelective.SelectiveSenderResult) =
              Option.map txResToGuard (some {
                      state := SelectiveSpec.settleSelective c rateBps
                        (if updated.pacer = Pacer.armed then (updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else SelectiveSpec.restartSelective c nowNs withinStop true updated
                           | none => SelectiveSpec.restartSelective c nowNs withinStop false updated).1
                        (if updated.pacer = Pacer.armed then (updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else SelectiveSpec.restartSelective c nowNs withinStop true updated
                           | none => SelectiveSpec.restartSelective c nowNs withinStop false updated).1.status
                      emission := none
                      timerChange := tc
                      stopQuery := (if updated.pacer = Pacer.armed then (updated, none)
                         else
                           match windowParkFloor with
                           | some fl =>
                               if nowNs ≤ fl then
                                 if withinStop = true then ({ updated with pacer := .armed, nextTickNs := some fl }, some fl)
                                 else ({ updated with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                               else SelectiveSpec.restartSelective c nowNs withinStop true updated
                           | none => SelectiveSpec.restartSelective c nowNs withinStop false updated).2 }) := by
            have hp : (txToGuard updated).pacer = updated.pacer := rfl
            rw [hp]
            by_cases harm : updated.pacer = Pacer.armed
            · simp only [harm, ↓reduceIte]; exact hfin updated none tc
            · simp only [harm, ↓reduceIte]
              cases windowParkFloor with
              | none => dsimp only; rw [restartSelective_eq]; exact hfin _ _ tc
              | some fl =>
                dsimp only
                by_cases hle : nowNs ≤ fl
                · simp only [hle, ↓reduceIte]
                  cases withinStop
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hfin { updated with pacer := .stopped, nextTickNs := some fl, status := .stopped } (some fl) tc
                  · simp only [↓reduceIte]
                    exact hfin { updated with pacer := .armed, nextTickNs := some fl } (some fl) tc
                · simp only [hle, ↓reduceIte]
                  rw [restartSelective_eq]; exact hfin _ _ tc
          rw [hmap]
          exact hbranchNack

theorem onTimeout_agrees (c : SelectiveSpec.Config) (rateBps nowNs generation : Nat)
    (withinStop : Bool) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.onTimeout (cfgToGuard c) rateBps nowNs generation withinStop
      (txToGuard s) =
      txResToGuard (SelectiveSpec.onTimeout c rateBps nowNs generation withinStop s) := by
  unfold LeanGuard.Days.RoceSelective.onTimeout SelectiveSpec.onTimeout
  have hlive : LeanGuard.Days.RoceSelective.liveTimeout (txToGuard s) nowNs generation =
      SelectiveSpec.liveTimeout s nowNs generation := by
    unfold LeanGuard.Days.RoceSelective.liveTimeout SelectiveSpec.liveTimeout txToGuard
    cases s.activeTimer with
    | none => rfl
    | some t =>
      cases t
      simp only [Option.map_some, timerToGuard]
      congr 1; congr 1
      rw [Bool.eq_iff_iff]; simp
  rw [hlive]
  by_cases hl : (!SelectiveSpec.liveTimeout s nowNs generation) = true
  · simp [hl, txResToGuard, timerChangeToGuard]
  · have hlf : (!SelectiveSpec.liveTimeout s nowNs generation) = false := Bool.eq_false_iff.mpr hl
    simp only [hlf, Bool.false_eq_true, ↓reduceIte]
    by_cases hlim : s.retryCount ≥ c.retryLimit
    · have hlimL : (txToGuard s).retryCount ≥ (cfgToGuard c).retryLimit := hlim
      simp only [hlim, hlimL, ↓reduceIte, exhaustSender_eq]
    · have hlimL : ¬ (txToGuard s).retryCount ≥ (cfgToGuard c).retryLimit := hlim
      simp only [hlim, hlimL, ↓reduceIte, diffOrd_eq, rangeOrd_eq]
      let updated : SelectiveSpec.SelectiveSenderState :=
        { s with
          pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
          timerGeneration := s.timerGeneration + 1
          activeTimer := some ⟨nowNs + c.sender.rtoNs, s.timerGeneration + 1⟩
          retryCount := s.retryCount + 1 }
      have hr := restartSelective_eq c nowNs withinStop false updated
      have hst := settleSelective_eq c rateBps
        (SelectiveSpec.restartSelective c nowNs withinStop false updated).1
        (SelectiveSpec.restartSelective c nowNs withinStop false updated).1.status
      simp only [txResToGuard, timerChangeToGuard]
      change ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
                  (LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).1
                  (LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).1.status
                emission := none
                timerChange := ⟨none, some (nowNs + c.sender.rtoNs)⟩
                stopQuery := (LeanGuard.Days.RoceSelective.restartSelective (cfgToGuard c) nowNs withinStop false (txToGuard updated)).2 } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
      rw [hr]
      change ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
                  (txToGuard (SelectiveSpec.restartSelective c nowNs withinStop false updated).1)
                  (SelectiveSpec.restartSelective c nowNs withinStop false updated).1.status
                emission := none
                timerChange := ⟨none, some (nowNs + c.sender.rtoNs)⟩
                stopQuery := (SelectiveSpec.restartSelective c nowNs withinStop false updated).2 } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
      rw [hst]

theorem onResume_agrees (c : SelectiveSpec.Config) (rateBps nowNs : Nat)
    (withinStop : Bool) (s : SelectiveSpec.SelectiveSenderState) :
    LeanGuard.Days.RoceSelective.onResume (cfgToGuard c) rateBps nowNs withinStop (txToGuard s) =
      txResToGuard (SelectiveSpec.onResume c rateBps nowNs withinStop s) := by
  unfold LeanGuard.Days.RoceSelective.onResume SelectiveSpec.onResume
  rw [restartSelective_eq]
  have hst := settleSelective_eq c rateBps (SelectiveSpec.restartSelective c nowNs withinStop false s).1
    (SelectiveSpec.restartSelective c nowNs withinStop false s).1.status
  simp only [txResToGuard, timerChangeToGuard]
  change ({ state := LeanGuard.Days.RoceSelective.settleSelective (cfgToGuard c) rateBps
              (txToGuard (SelectiveSpec.restartSelective c nowNs withinStop false s).1)
              (SelectiveSpec.restartSelective c nowNs withinStop false s).1.status
            emission := none
            timerChange := _
            stopQuery := _ } : LeanGuard.Days.RoceSelective.SelectiveSenderResult) = _
  rw [hst]

end SelectiveProof.Guard
