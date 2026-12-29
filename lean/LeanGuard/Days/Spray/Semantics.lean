import LeanGuard.Days.SplitMix

/-!
Executable per-packet spraying semantics (R26, Ultra Ethernet 1.0.2 §§3.5.10.1,
3.5.12.2, 3.5.12.7, 3.6.16.1, 3.6.16.3–3.6.16.4) used by `LeanGuard.Days.SprayEventLog`.

`Proof.Spray.Guard` proves exact step-for-step equality between these replay
definitions and the separate specification
`Proof.Spray.Spec` (`SpraySpec`).
-/

namespace LeanGuard.Days.Spray

open LeanGuard.Days.SplitMix (modulus mix)

def word : Nat := modulus
def maxEntropyCount : Nat := 65536

def tagFlowKey : Nat := 0x53505241595f4b45
def tagRandom : Nat := 0x53505241595f524e
def tagOffset : Nat := 0x53505241595f4f46
def tagStride : Nat := 0x53505241595f5354
def tagHop : Nat := 0x53505241595f4850
def dirForward : Nat := 0

def hashWords (seed tag : Nat) (words : List Nat) : Nat :=
  words.foldl (fun x w => mix (x ^^^ (w % word))) (mix ((seed % word) ^^^ (tag % word)))

def flowKey (seed semanticSeed direction srcHost dstHost : Nat) : Nat :=
  hashWords seed tagFlowKey [semanticSeed, direction, srcHost, dstHost]

def epochParams (seed key d epoch : Nat) : Nat × Bool :=
  if d ≤ 1 then
    (0, false)
  else
    let b := hashWords seed tagOffset [key, epoch] % d
    let desc := (hashWords seed tagStride [key, epoch] &&& 1) ≠ 0
    (b, desc)

def epochStride (d : Nat) (desc : Bool) : Nat :=
  if d ≤ 1 then 0 else if desc then d - 1 else 1

def permuteInEpoch (d b : Nat) (desc : Bool) (i : Nat) : Nat :=
  if d ≤ 1 then
    0
  else
    ((epochStride d desc) * (i % d) + (b % d)) % d

def permute (seed key d j : Nat) : Nat :=
  if d ≤ 1 then
    0
  else
    let epoch := j / d
    let i := j % d
    let (b, desc) := epochParams seed key d epoch
    permuteInEpoch d b desc i

inductive SprayMode where
  | random
  | permute
  | ecmp
  | feedback
  deriving DecidableEq, Repr

structure Config where
  mode : SprayMode
  entropyCount : Nat
  holdNs : Nat
  saturatedPct : Nat
  deriving DecidableEq, Repr

def validConfig (c : Config) : Bool :=
  match c.mode with
  | .random | .permute =>
      c.entropyCount == 0 && c.holdNs == 0 && c.saturatedPct == 0
  | .ecmp =>
      1 ≤ c.entropyCount && c.entropyCount ≤ maxEntropyCount &&
      c.holdNs == 0 && c.saturatedPct == 0
  | .feedback =>
      1 ≤ c.entropyCount && c.entropyCount ≤ maxEntropyCount &&
      1 ≤ c.holdNs && 1 ≤ c.saturatedPct && c.saturatedPct ≤ 100

inductive Fabric where
  | fatTree (k : Nat)
  | rail (asws psws : Nat)
  deriving DecidableEq, Repr

def Fabric.validBool : Fabric → Bool
  | .fatTree k => 2 ≤ k && k % 2 == 0
  | .rail asws psws => 1 ≤ asws && 1 ≤ psws

def Fabric.width : Fabric → Nat
  | .fatTree k => k / 2
  | .rail _ psws => psws

def Fabric.leaves : Fabric → Nat
  | .fatTree k => k * (k / 2)
  | .rail asws _ => asws

def Fabric.candidateCount : Fabric → Nat → Nat → Nat
  | .fatTree k, srcSw, dstSw =>
      let w := k / 2
      let leaves := k * w
      if srcSw < leaves && dstSw < leaves then
        if srcSw == dstSw then 1
        else if srcSw / w == dstSw / w then w
        else w * w
      else 0
  | .rail asws psws, srcSw, dstSw =>
      if srcSw < asws && dstSw < asws then
        if srcSw == dstSw then 1 else psws
      else 0

def Fabric.switchPath : Fabric → Nat → Nat → Nat → Option (List Nat)
  | .fatTree k, srcSw, dstSw, rank =>
      let w := k / 2
      let leaves := k * w
      if srcSw < leaves && dstSw < leaves then
        if srcSw == dstSw then
          if rank == 0 then some [srcSw] else none
        else if srcSw / w == dstSw / w then
          if rank < w then some [srcSw, leaves + (srcSw / w) * w + rank, dstSw] else none
        else
          if rank < w * w then
            let g := rank / w
            let c := rank % w
            some
              [ srcSw
              , leaves + (srcSw / w) * w + g
              , 2 * leaves + g * w + c
              , leaves + (dstSw / w) * w + g
              , dstSw ]
          else none
      else none
  | .rail asws psws, srcSw, dstSw, rank =>
      if srcSw < asws && dstSw < asws then
        if srcSw == dstSw then
          if rank == 0 then some [srcSw] else none
        else
          if rank < psws then some [srcSw, asws + rank, dstSw] else none
      else none

def Fabric.ecmpRank (f : Fabric) (seed key srcSw dstSw ev : Nat) : Option Nat :=
  match f with
  | .fatTree k =>
      let w := k / 2
      let leaves := k * w
      if srcSw < leaves && dstSw < leaves then
        if srcSw == dstSw then
          some 0
        else if srcSw / w == dstSw / w then
          if w == 0 then none
          else some (hashWords seed tagHop [key, ev, srcSw, 0] % w)
        else
          if w == 0 then none
          else
            let g := hashWords seed tagHop [key, ev, srcSw, 0] % w
            let aSrc := leaves + (srcSw / w) * w + g
            let c := hashWords seed tagHop [key, ev, aSrc, 1] % w
            some (g * w + c)
      else none
  | .rail asws psws =>
      if srcSw < asws && dstSw < asws then
        if srcSw == dstSw then
          some 0
        else if psws == 0 then none
        else some (hashWords seed tagHop [key, ev, srcSw, 0] % psws)
      else none

def Fabric.choiceToRank (f : Fabric) (mode : SprayMode) (seed key srcSw dstSw choice : Nat) :
    Option Nat :=
  match mode with
  | .random | .permute =>
      if choice < f.candidateCount srcSw dstSw then some choice else none
  | .ecmp | .feedback =>
      f.ecmpRank seed key srcSw dstSw choice

/-- Switches of the ACK or NACK of a packet that carried `choice`: those of the packet, in reverse order
(UE 1.0.2 §§3.5.12.2, 3.5.12.7). `key`, `srcSw` and `dstSw` are those of the data. -/
def Fabric.feedbackSwitchPath (f : Fabric) (mode : SprayMode) (seed key srcSw dstSw choice : Nat) :
    Option (List Nat) :=
  ((f.choiceToRank mode seed key srcSw dstSw choice).bind (f.switchPath srcSw dstSw)).map List.reverse

def selectRandom (seed key m j : Nat) : Option (Nat × Nat) :=
  if m == 0 || j + 1 ≥ word then none
  else
    let rank := if m == 1 then 0 else hashWords seed tagRandom [key, j] % m
    some (rank, j + 1)

def selectPermute (seed key m j : Nat) : Option (Nat × Nat) :=
  if m == 0 || j + 1 ≥ word then none
  else some (permute seed key m j, j + 1)

def selectEcmp (seed key E j : Nat) : Option (Nat × Nat) :=
  if E == 0 || j + 1 ≥ word then none
  else some (permute seed key E j, j + 1)

structure FeedbackState where
  sendOrdinal : Nat
  cursor : Nat
  blockedUntil : Nat → Nat

def FeedbackState.init : FeedbackState :=
  { sendOrdinal := 0, cursor := 0, blockedUntil := fun _ => 0 }

def expirePenalties (now : Nat) (f : Nat → Nat) : Nat → Nat :=
  fun ev => if f ev ≤ now then 0 else f ev

def activePenalized (E now : Nat) (f : Nat → Nat) : List Nat :=
  (List.range E).filter (fun ev => f ev > now)

def blockedCount (E now : Nat) (f : Nat → Nat) : Nat :=
  (activePenalized E now f).length

def isSaturated (E saturatedPct count : Nat) : Bool :=
  decide (count * 100 ≥ E * saturatedPct)

def onMarkedFeedback (E holdNs now ev : Nat) (st : FeedbackState) : Option FeedbackState :=
  if ev ≥ E || holdNs == 0 || now + holdNs ≥ word then
    none
  else
    let expired := expirePenalties now st.blockedUntil
    let untilNs := now + holdNs
    let updated : Nat → Nat := fun x =>
      if x == ev then max (expired x) untilNs else expired x
    some { st with blockedUntil := updated }

def findEligibleAux (E b : Nat) (desc : Bool) (startI now : Nat)
    (blockedUntil : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, step =>
      let idx := (startI + step) % E
      let ev := permuteInEpoch E b desc idx
      if blockedUntil ev ≤ now then
        some (ev, step)
      else
        findEligibleAux E b desc startI now blockedUntil fuel (step + 1)

def selectFeedback (seed key E saturatedPct now : Nat) (st : FeedbackState) :
    Option (Nat × FeedbackState) :=
  if E == 0 || saturatedPct == 0 || saturatedPct > 100 || st.sendOrdinal + 1 ≥ word then
    none
  else
    let expired := expirePenalties now st.blockedUntil
    let epoch := st.cursor / E
    let startI := st.cursor % E
    let (b, desc) := epochParams seed key E epoch
    let cnt := blockedCount E now expired
    if isSaturated E saturatedPct cnt then
      if st.cursor + 1 ≥ word then none
      else
        let ev := permuteInEpoch E b desc startI
        some (ev, {
          sendOrdinal := st.sendOrdinal + 1
          cursor := st.cursor + 1
          blockedUntil := expired
        })
    else
      match findEligibleAux E b desc startI now expired E 0 with
      | none => none
      | some (ev, step) =>
          if st.cursor + step + 1 ≥ word then none
          else
            some (ev, {
              sendOrdinal := st.sendOrdinal + 1
              cursor := st.cursor + step + 1
              blockedUntil := expired
            })

def choiceDomain (cfg : Config) (m : Nat) : Nat :=
  match cfg.mode with
  | .random | .permute => m
  | .ecmp | .feedback => cfg.entropyCount

inductive FlowTransport where
  | constant
  | tcp
  | roceGoBackN
  | roceSelective
  deriving DecidableEq, Repr

def transportAllowedForSpray : FlowTransport → Bool
  | .roceGoBackN => false
  | _ => true

end LeanGuard.Days.Spray
