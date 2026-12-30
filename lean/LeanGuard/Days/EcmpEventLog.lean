import DaysExecutor.Event
import LeanGuard.Shared.Witness
import LeanGuard.Days.SplitMix

namespace LeanGuard.Days.MechanismEventLog.EcmpLog

open LeanGuard.Shared
open LeanGuard.Days

def u64Bound : Nat := 2 ^ 64

inductive Policy
  | shortestPath
  | fatTreeEcmp
  | simAiEcmp
  deriving DecidableEq, Repr

inductive Endpoint
  | host (id : Nat)
  | switch (id : Nat)
  deriving DecidableEq, BEq, Hashable, Repr

def Endpoint.label : Endpoint → String
  | .host id => s!"H:{id}"
  | .switch id => s!"S:{id}"

def parseEndpoint (s : String) : Except String Endpoint :=
  if let some rest := s.dropPrefix? "H:" then
    .host <$> parseNat rest.toString
  else if let some rest := s.dropPrefix? "S:" then
    .switch <$> parseNat rest.toString
  else
    throw s!"invalid physical endpoint: '{s}'"

inductive TopologyParams
  | graph (switches : Nat)
  | fatTree (k : Nat)
  | spectrumX (gpus gpusPerServer nicsPerAsw asws psws : Nat)
  deriving DecidableEq, Repr

inductive Pairing
  | random
  | switchOffsetHalf
  | sameSwitchNext
  deriving DecidableEq, Repr

inductive FlowKeyInputs
  | nonRouted
  | explicit (priority duplicateOrdinal : Nat)
  | setMember (flowCount priority : Nat) (pairing : Pairing) (duplicateOrdinal memberOrdinal : Nat)
  | collectiveStage (flowCount duplicateOrdinal phase channel rank step : Nat)
  deriving DecidableEq, Repr

inductive TerminationInputs
  | bytes (amount : Nat)
  | durationNs (ns : Nat)
  deriving DecidableEq, Repr

structure DcqcnInputs where
  initialRateBps : Nat
  minimumRateBps : Nat
  maximumRateBps : Nat
  additiveRateBps : Nat
  hyperRateBps : Nat
  gQ63 : Nat
  alphaIntervalNs : Nat
  decreaseIntervalNs : Nat
  increaseIntervalNs : Nat
  fastRecoverySteps : Nat
  clampTargetRate : Nat
  pacingIntervalNs : Nat
  feedbackPriority : Nat
  deriving DecidableEq, Repr

/-- The 14-word DCQCN hash input uses 13 named fields. Word 12 is reserved and always zero. -/
def DcqcnInputs.seedWords (d : DcqcnInputs) : List Nat :=
  [ d.initialRateBps
  , d.minimumRateBps
  , d.maximumRateBps
  , d.additiveRateBps
  , d.hyperRateBps
  , d.gQ63
  , d.alphaIntervalNs
  , d.decreaseIntervalNs
  , d.increaseIntervalNs
  , d.fastRecoverySteps
  , d.clampTargetRate
  , 0
  , d.pacingIntervalNs
  , d.feedbackPriority
  ]

structure SwiftInputs where
  baseTargetNs : Nat
  hopNs : Nat
  flowScaleNs : Nat
  minCwndQ16 : Nat
  maxCwndPackets : Nat
  initialCwndQ16 : Nat
  rxPackets : Nat
  rxBytes : Nat
  rxServiceBps : Nat
  aiQ16 : Nat
  betaQ16 : Nat
  maxCutQ16 : Nat
  emaQ16 : Nat
  rxTarget : Nat
  feedbackPriority : Nat
  deriving DecidableEq, Repr

/-- The fixed-route manifest uses Swift's 15 base words for hashing and ordering.
Flows with PLB have no fixed-route manifest, so their extra seed words do not occur here. -/
def SwiftInputs.seedWords (s : SwiftInputs) : List Nat :=
  [ s.baseTargetNs
  , s.hopNs
  , s.flowScaleNs
  , s.minCwndQ16
  , s.maxCwndPackets
  , s.initialCwndQ16
  , s.rxPackets
  , s.rxBytes
  , s.rxServiceBps
  , s.aiQ16
  , s.betaQ16
  , s.maxCutQ16
  , s.emaQ16
  , s.rxTarget
  , s.feedbackPriority
  ]

structure HpccInputs where
  baseRttNs : Nat
  targetPpm : Nat
  aiBytes : Nat
  maxStage : Nat
  minRateBps : Nat
  maxRateBps : Nat
  intBytesPerHop : Nat
  feedbackPriority : Nat
  deriving DecidableEq, Repr

def HpccInputs.seedWords (h : HpccInputs) : List Nat :=
  [ h.baseRttNs
  , h.targetPpm
  , h.aiBytes
  , h.maxStage
  , h.minRateBps
  , h.maxRateBps
  , h.intBytesPerHop
  , h.feedbackPriority
  ]

def HpccInputs.ordWords (h : HpccInputs) : List Nat :=
  [ h.baseRttNs
  , h.aiBytes
  , h.minRateBps
  , h.maxRateBps
  , h.intBytesPerHop
  , h.targetPpm
  , h.maxStage
  , h.feedbackPriority
  ]

inductive RoceRecoveryInputs
  | goBackN
  | selective (reorderPackets retryLimit : Nat)
  deriving DecidableEq, Repr

def RoceRecoveryInputs.ordWords : RoceRecoveryInputs → List Nat
  | .goBackN => [0]
  | .selective reorderPackets retryLimit => [1, reorderPackets, retryLimit]

inductive TrafficKindInputs
  | constant
  | tcpReno
  | tcpCubic
  | tcpDctcp
  | roceDcqcn (dcqcn : DcqcnInputs) (rto ackEvery nackInt dupAck ackSize winBytes varWin : Nat)
      (recovery : RoceRecoveryInputs := .goBackN)
  | roceLineRate (fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin : Nat)
      (recovery : RoceRecoveryInputs := .goBackN)
  | roceSwift (swift : SwiftInputs) (rto ackEvery nackInt dupAck ackSize winBytes varWin : Nat)
      (recovery : RoceRecoveryInputs := .goBackN)
  | roceHpcc (hpcc : HpccInputs) (rto ackEvery nackInt dupAck ackSize winBytes varWin : Nat)
      (recovery : RoceRecoveryInputs := .goBackN)
  deriving DecidableEq, Repr

structure TrafficInputs where
  initialDelayNs : Nat
  intervalNs : Nat
  packetSizeBytes : Nat
  termination : TerminationInputs
  kind : TrafficKindInputs
  deriving DecidableEq, Repr

structure HostDecl where
  hostId : Nat
  hostLp : Nat
  switchId : Nat
  line : Nat

structure LinkDecl where
  linkId : Nat
  src : Endpoint
  dst : Endpoint
  sendingLp : Nat
  line : Nat

structure FlowDecl where
  flowId : Nat
  routed : Bool
  srcHost : Nat
  dstHost : Nat
  key : FlowKeyInputs
  traffic : Option TrafficInputs
  line : Nat

structure Manifest where
  policy : Policy
  seed : Nat
  topology : TopologyParams
  hosts : List HostDecl
  links : List LinkDecl
  emptyRandomSets : Nat
  flows : List FlowDecl

-- Exact SplitMix64 fold mirroring `mix_seed`, `mix_words`, `mix_traffic_seed` and
-- `generator_seed` in `src/scenario/compile.rs`.
def mixWord (state word : Nat) : Nat :=
  SplitMix.mix (state ^^^ word)

def foldWords (state : Nat) (words : List Nat) : Nat :=
  words.foldl mixWord state

def mixTrafficSeed (state : Nat) (t : TrafficInputs) : Nat :=
  let s := mixWord state t.initialDelayNs
  let s := mixWord s t.intervalNs
  let s := mixWord s t.packetSizeBytes
  let s := match t.termination with
    | .bytes b => mixWord (mixWord s 0x4259544553000000) b
    | .durationNs d => mixWord (mixWord s 0x4455524154494f4e) d
  match t.kind with
  | .constant => s
  | .tcpReno => mixWord s 0x5450435f52454e4f
  | .tcpCubic => mixWord s 0x5450435f43554249
  | .tcpDctcp => mixWord s 0x5450435f44435443
  | .roceDcqcn dcqcn rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
    let s := foldWords (mixWord s 0x524f43455f515000) dcqcn.seedWords
    let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
    let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
    match recovery with
    | .goBackN => s
    | .selective reorderPackets retryLimit =>
      foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
  | .roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
    let s := mixWord (mixWord (mixWord s 0x524f43455f515000) 0x4e4f43434c494e45) fbPrio
    let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
    let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
    match recovery with
    | .goBackN => s
    | .selective reorderPackets retryLimit =>
      foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
  | .roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
    let s := foldWords (mixWord (mixWord s 0x524f43455f515000) 0x53574946545f4343) swift.seedWords
    let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
    let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
    match recovery with
    | .goBackN => s
    | .selective reorderPackets retryLimit =>
      foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
  | .roceHpcc hpcc rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
    let s := foldWords (mixWord (mixWord s 0x524f43455f515000) 0x48504343494e5400) hpcc.seedWords
    let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
    let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
    match recovery with
    | .goBackN => s
    | .selective reorderPackets retryLimit =>
      foldWords s [0x53454c4543544956, reorderPackets, retryLimit]

def fatTreeFlowHash (seed : Nat) (flow : FlowDecl) (traffic : TrafficInputs) : Except String Nat := do
  let s0 := SplitMix.mix ((seed ^^^ 0x45434d505f484153) ^^^ 0x6a09e667f3bcc909)
  match flow.key with
  | .explicit priority dupOrd =>
    let s := mixWord (mixWord (mixWord s0 0x4558504c49434954) flow.srcHost) flow.dstHost
    let s := if priority != 0 then mixWord s priority else s
    let s := mixTrafficSeed s traffic
    pure (mixWord s dupOrd)
  | .setMember flowCount priority pairing dupOrd memberOrd =>
    let s := mixWord (mixWord s0 0x5345545f4d454d42) flowCount
    let s := if priority != 0 then mixWord s priority else s
    let s := match pairing with
      | .random => s
      | .switchOffsetHalf => mixWord s 0x504149525f4f4646
      | .sameSwitchNext => mixWord s 0x504149525f524143
    let s := mixTrafficSeed s traffic
    let s := mixWord (mixWord (mixWord (mixWord s dupOrd) memberOrd) flow.srcHost) flow.dstHost
    pure s
  | .collectiveStage flowCount dupOrd phase channel rank step =>
    let s := mixWord (mixWord (mixWord (mixWord s0 0x434f4c4c45435449) flowCount) dupOrd) phase
    let s := if channel != 0 then mixWord s (channel <<< 32) else s
    let s := mixWord (mixWord s rank) step
    pure (mixTrafficSeed s traffic)
  | .nonRouted =>
    throw s!"line {flow.line}: non-routed flow {flow.flowId} has no FatTreeEcmp hash"

-- Exact Murmur3 x86-32 mirroring `simai_ecmp_hash` in `src/topos/rail.rs`.
def rotl32 (x r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

def murmur3SimAi (w0 w1 w2 seed : UInt32) : UInt32 :=
  let step (h k : UInt32) : UInt32 :=
    let k := k * 0xcc9e2d51
    let k := rotl32 k 15
    let k := k * 0x1b873593
    let h := h ^^^ k
    let h := rotl32 h 13
    h + (h <<< 2) + 0xe6546b64
  let h := step (step (step seed w0) w1) w2
  let h := h ^^^ 12
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

def simaiNodeIp (id : Nat) : UInt32 :=
  UInt32.ofNat (0x0b000001 + (id / 256) * 0x00010000 + (id % 256) * 0x00000100)

def simaiSport (ordinal : Nat) : Nat :=
  (10000 + ordinal) % 65536

def simaiDport : Nat := 100

def railAswOf (gpusPerServer nicsPerAsw gpu : Nat) : Nat :=
  let seg := gpusPerServer * nicsPerAsw
  (gpu / seg) * gpusPerServer + (gpu % gpusPerServer)

def simaiDataHash (gpus gpusPerServer nicsPerAsw src dst ordinal : Nat) : UInt32 :=
  let srcAsw := railAswOf gpusPerServer nicsPerAsw src
  let servers := gpus / gpusPerServer
  let seed := UInt32.ofNat (gpus + servers + srcAsw)
  let sport := simaiSport ordinal
  let w2 := UInt32.ofNat (sport ||| (simaiDport <<< 16))
  murmur3SimAi (simaiNodeIp src) (simaiNodeIp dst) w2 seed

def simaiFeedbackHash (gpus gpusPerServer nicsPerAsw src dst ordinal : Nat) : UInt32 :=
  let dstAsw := railAswOf gpusPerServer nicsPerAsw dst
  let servers := gpus / gpusPerServer
  let seed := UInt32.ofNat (gpus + servers + dstAsw)
  let sport := simaiSport ordinal
  let w2 := UInt32.ofNat (simaiDport ||| (sport <<< 16))
  murmur3SimAi (simaiNodeIp dst) (simaiNodeIp src) w2 seed

-- Compile-time verification against SimAI's four golden Murmur3 vectors (`rail_mini_roce`:
-- gpus=8, gpus_per_server=2, nics_per_asw=2, psws=2, ordinal=0).
#guard simaiDataHash 8 2 2 1 2 0 == 616328128
#guard simaiFeedbackHash 8 2 2 1 2 0 == 2265675439
#guard simaiDataHash 8 2 2 3 4 0 == 732767783
#guard simaiFeedbackHash 8 2 2 3 4 0 == 2258795284

private def parseU64 (idx : Std.HashMap String Nat) (fields : Array String) (name : String) :
    Except String Nat := do
  let v ← parseNat (← getField idx fields name)
  if v ≥ u64Bound then throw s!"{name} exceeds u64"
  pure v

private def parseU64Token (token : String) : Except String Nat := do
  let v ← parseNat token
  if v ≥ u64Bound then throw s!"value '{token}' exceeds u64"
  pure v

private def parseBitToken (token : String) : Except String Nat :=
  match token with
  | "0" => pure 0
  | "1" => pure 1
  | other => throw s!"invalid bit token: '{other}'"

private def parsePairing : String → Except String Pairing
  | "random" => pure .random
  | "switch_offset_half" => pure .switchOffsetHalf
  | "same_switch_next" => pure .sameSwitchNext
  | other => throw s!"invalid pairing policy: '{other}'"

private def parseKeyFields (kind fieldsStr : String) : Except String FlowKeyInputs := do
  match kind with
  | "non_routed" =>
    unless fieldsStr.isEmpty do throw "non_routed flow must have empty key_fields"
    pure .nonRouted
  | "explicit" =>
    match fieldsStr.splitOn ";" with
    | [p, dup] =>
      let prio ← parseU64Token p
      unless prio < 8 do throw "explicit flow priority must be < 8"
      pure (.explicit prio (← parseU64Token dup))
    | _ => throw s!"invalid explicit key_fields: '{fieldsStr}'"
  | "set_member" =>
    match fieldsStr.splitOn ";" with
    | [fc, p, pair, dup, mem] =>
      let prio ← parseU64Token p
      unless prio < 8 do throw "set_member priority must be < 8"
      pure (.setMember (← parseU64Token fc) prio (← parsePairing pair)
        (← parseU64Token dup) (← parseU64Token mem))
    | _ => throw s!"invalid set_member key_fields: '{fieldsStr}'"
  | "collective_stage" =>
    match fieldsStr.splitOn ";" with
    | [fc, dup, ph, ch, rk, st] =>
      let phase ← parseU64Token ph
      let channel ← parseU64Token ch
      -- Grants and data chunks use connection and chunk in place of rank and step.
      -- Consumption is a local timer and never has a routing key.
      unless phase < 6 || ((phase == 6 || phase == 7) && channel == 0) do
        throw "invalid collective_stage phase or rendezvous channel"
      pure (.collectiveStage (← parseU64Token fc) (← parseU64Token dup) phase
        channel (← parseU64Token rk) (← parseU64Token st))
    | _ => throw s!"invalid collective_stage key_fields: '{fieldsStr}'"
  | other => throw s!"invalid flow_key_kind: '{other}'"

private def parseDcqcnNamedFields (tokens : List String) : Except String DcqcnInputs := do
  unless tokens.length = 13 do
    throw s!"dcqcn traffic requires 13 named controller fields, got {tokens.length}"
  let mut kv : Std.HashMap String String := {}
  for tok in tokens do
    match tok.splitOn "=" with
    | [k, v] =>
      if kv.contains k then
        throw s!"duplicate DCQCN controller field '{k}'"
      kv := kv.insert k v
    | _ => throw s!"expected named DCQCN field 'name=value', got '{tok}'"
  let req (name : String) : Except String String :=
    match kv.get? name with
    | some v => pure v
    | none => throw s!"missing required DCQCN controller field '{name}'"
  let initialRateBps ← parseU64Token (← req "initial_rate_bps")
  let minimumRateBps ← parseU64Token (← req "minimum_rate_bps")
  let maximumRateBps ← parseU64Token (← req "maximum_rate_bps")
  let additiveRateBps ← parseU64Token (← req "additive_rate_bps")
  let hyperRateBps ← parseU64Token (← req "hyper_rate_bps")
  let gQ63 ← parseU64Token (← req "g_q63")
  let alphaIntervalNs ← parseU64Token (← req "alpha_interval_ns")
  let decreaseIntervalNs ← parseU64Token (← req "decrease_interval_ns")
  let increaseIntervalNs ← parseU64Token (← req "increase_interval_ns")
  let fastRecoverySteps ← parseU64Token (← req "fast_recovery_steps")
  unless fastRecoverySteps < 2 ^ 32 do throw "dcqcn fast_recovery_steps exceeds u32"
  let clampTargetRate ← parseBitToken (← req "clamp_target_rate")
  let pacingIntervalNs ← parseU64Token (← req "pacing_interval_ns")
  let feedbackPriority ← parseU64Token (← req "feedback_priority")
  unless feedbackPriority < 8 do throw "dcqcn feedback_priority must be < 8"
  pure (DcqcnInputs.mk initialRateBps minimumRateBps maximumRateBps additiveRateBps hyperRateBps
    gQ63 alphaIntervalNs decreaseIntervalNs increaseIntervalNs fastRecoverySteps clampTargetRate
    pacingIntervalNs feedbackPriority)

private def parseTrafficFields (s : String) : Except String TrafficInputs := do
  let parts := s.splitOn ";"
  match parts with
  | initDelay :: interval :: pktSize :: termKind :: termVal :: kindName :: rest =>
    let initialDelayNs ← parseU64Token initDelay
    let intervalNs ← parseU64Token interval
    let packetSizeBytes ← parseU64Token pktSize
    let tv ← parseU64Token termVal
    let termination : TerminationInputs ← match termKind with
      | "bytes" => pure (TerminationInputs.bytes tv)
      | "duration_ns" => pure (TerminationInputs.durationNs tv)
      | other => throw s!"invalid termination kind: '{other}'"
    let kind : TrafficKindInputs ← match kindName with
      | "constant" =>
        unless rest.isEmpty do throw "constant traffic takes no extra fields"
        pure TrafficKindInputs.constant
      | "tcp_reno" =>
        unless rest.isEmpty do throw "tcp_reno traffic takes no extra fields"
        pure TrafficKindInputs.tcpReno
      | "tcp_cubic" =>
        unless rest.isEmpty do throw "tcp_cubic traffic takes no extra fields"
        pure TrafficKindInputs.tcpCubic
      | "tcp_dctcp" =>
        unless rest.isEmpty do throw "tcp_dctcp traffic takes no extra fields"
        pure TrafficKindInputs.tcpDctcp
      | "roce_dcqcn" =>
        unless rest.length = 20 do throw "roce_dcqcn traffic requires 20 fields"
        let dcqcn ← parseDcqcnNamedFields (rest.take 13)
        match rest.drop 13 with
        | [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] =>
          pure (TrafficKindInputs.roceDcqcn dcqcn
            (← parseU64Token rto) (← parseU64Token ackEvery) (← parseU64Token nackInt)
            (← parseBitToken dupAck) (← parseU64Token ackSize)
            (← parseU64Token winBytes) (← parseBitToken varWin))
        | _ => throw "invalid roce_dcqcn tail fields"
      | "roce_line_rate" =>
        match rest with
        | [fbPrio, rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] =>
          let fp ← parseU64Token fbPrio
          unless fp < 8 do throw "roce_line_rate feedback_priority must be < 8"
          pure (TrafficKindInputs.roceLineRate fp
            (← parseU64Token rto) (← parseU64Token ackEvery) (← parseU64Token nackInt)
            (← parseBitToken dupAck) (← parseU64Token ackSize)
            (← parseU64Token winBytes) (← parseBitToken varWin))
        | _ => throw "roce_line_rate traffic requires 8 fields"
      | "roce_swift" =>
        match rest with
        | [baseTarget, hop, flowScale, minCwnd, maxCwnd, initCwnd, ai, beta, maxCut, ema,
           rxPkts, rxBytes, rxService, rxTarget, fbPrio, rto, ackEvery, nackInt, dupAck, ackSize] =>
          let fp ← parseU64Token fbPrio
          unless fp < 8 do throw "roce_swift feedback_priority must be < 8"
          let swift : SwiftInputs :=
            { baseTargetNs := ← parseU64Token baseTarget
              hopNs := ← parseU64Token hop
              flowScaleNs := ← parseU64Token flowScale
              minCwndQ16 := ← parseU64Token minCwnd
              maxCwndPackets := ← parseU64Token maxCwnd
              initialCwndQ16 := ← parseU64Token initCwnd
              rxPackets := ← parseU64Token rxPkts
              rxBytes := ← parseU64Token rxBytes
              rxServiceBps := ← parseU64Token rxService
              aiQ16 := ← parseU64Token ai
              betaQ16 := ← parseU64Token beta
              maxCutQ16 := ← parseU64Token maxCut
              emaQ16 := ← parseU64Token ema
              rxTarget := ← parseU64Token rxTarget
              feedbackPriority := fp }
          pure (TrafficKindInputs.roceSwift swift
            (← parseU64Token rto) (← parseU64Token ackEvery) (← parseU64Token nackInt)
            (← parseBitToken dupAck) (← parseU64Token ackSize) 0 0)
        | _ => throw "roce_swift traffic requires 20 fields"
      | "roce_hpcc" =>
        match rest with
        | [baseRtt, targetPpm, aiBytes, maxStage, minRate, maxRate, intBytes, fbPrio,
           rto, ackEvery, nackInt, dupAck, ackSize] =>
          let fp ← parseU64Token fbPrio
          unless fp < 8 do throw "roce_hpcc feedback_priority must be < 8"
          let hpcc : HpccInputs :=
            { baseRttNs := ← parseU64Token baseRtt
              targetPpm := ← parseU64Token targetPpm
              aiBytes := ← parseU64Token aiBytes
              maxStage := ← parseU64Token maxStage
              minRateBps := ← parseU64Token minRate
              maxRateBps := ← parseU64Token maxRate
              intBytesPerHop := ← parseU64Token intBytes
              feedbackPriority := fp }
          pure (TrafficKindInputs.roceHpcc hpcc
            (← parseU64Token rto) (← parseU64Token ackEvery) (← parseU64Token nackInt)
            (← parseBitToken dupAck) (← parseU64Token ackSize) 0 0)
        | _ => throw "roce_hpcc traffic requires 13 fields"
      | other => throw s!"invalid traffic_kind: '{other}'"
    pure (TrafficInputs.mk initialDelayNs intervalNs packetSizeBytes termination kind)
  | _ => throw s!"invalid traffic_fields: '{s}'"

private inductive ManifestRow
  | config (policy : Policy) (seed : Nat) (topology : TopologyParams) (line : Nat)
  | host (decl : HostDecl)
  | link (decl : LinkDecl)
  | emptyRandomSet
  | flow (decl : FlowDecl)

private def parseManifestRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String ManifestRow := do
  let read := getField idx fields
  let parse : Except String ManifestRow := do
    match ← read "kind" with
    | "config" =>
      let policy : Policy ← match ← read "policy" with
        | "shortest_path" => pure Policy.shortestPath
        | "fat_tree_ecmp" => pure Policy.fatTreeEcmp
        | "simai_ecmp" => pure Policy.simAiEcmp
        | other => throw s!"invalid ECMP policy: '{other}'"
      let seed ← parseU64 idx fields "seed"
      let topoStr ← read "topology_params"
      let topology : TopologyParams ← match policy with
        | Policy.shortestPath => pure (.graph (← parseU64Token topoStr))
        | Policy.fatTreeEcmp =>
          let k ← parseU64Token topoStr
          pure (TopologyParams.fatTree k)
        | Policy.simAiEcmp =>
          match topoStr.splitOn ";" with
          | [g, gps, npa, asws, psws] =>
            pure (TopologyParams.spectrumX (← parseU64Token g) (← parseU64Token gps)
              (← parseU64Token npa) (← parseU64Token asws) (← parseU64Token psws))
          | _ => throw s!"invalid SpectrumX topology_params: '{topoStr}'"
      pure (ManifestRow.config policy seed topology line)
    | "host" =>
      pure (.host
        { hostId := ← parseU64 idx fields "host_id"
          hostLp := ← parseU64 idx fields "host_lp"
          switchId := ← parseU64 idx fields "switch_id"
          line })
    | "link" =>
      pure (.link
        { linkId := ← parseU64 idx fields "link_id"
          src := ← parseEndpoint (← read "src_endpoint")
          dst := ← parseEndpoint (← read "dst_endpoint")
          sendingLp := ← parseU64 idx fields "sending_lp"
          line })
    | "empty_random_set" =>
      unless fields.size == idx.size && fields.countP (· != "") == 1 do
        throw "empty_random_set requires an empty field in every column except kind"
      pure .emptyRandomSet
    | "flow" =>
      let flowId ← parseU64 idx fields "flow_id"
      let routed ← Witness.bit (← read "routed")
      let keyKind ← read "flow_key_kind"
      let srcHost ← parseU64 idx fields "flow_src"
      let dstHost ← parseU64 idx fields "flow_dst"
      let keyStr ← read "key_fields"
      let trafficStr ← read "traffic_fields"
      let key ← parseKeyFields keyKind keyStr
      let traffic ← if routed then
          if key == .nonRouted then throw "routed flow cannot use non_routed key_kind"
          some <$> parseTrafficFields trafficStr
        else do
          unless key == .nonRouted && trafficStr.isEmpty do
            throw "non-routed flow must have non_routed key_kind and empty traffic_fields"
          pure none
      pure (.flow { flowId, routed, srcHost, dstHost, key, traffic, line })
    | other => throw s!"invalid manifest row kind: '{other}'"
  parse.mapError fun error => s!"manifest line {line}: {error}"

def parseManifestCsv (content : String) : Except String Manifest := do
  let rows ← parseCsvRows content
    ["kind", "policy", "seed", "topology_params", "host_id", "host_lp", "switch_id", "link_id",
     "src_endpoint", "dst_endpoint", "sending_lp", "flow_id", "routed", "flow_key_kind",
     "flow_src", "flow_dst", "key_fields", "traffic_fields"]
    parseManifestRow
  let mut cfg : Option (Policy × Nat × TopologyParams) := none
  let mut hostsRev : List HostDecl := []
  let mut linksRev : List LinkDecl := []
  let mut emptyRandomSets := 0
  let mut flowsRev : List FlowDecl := []
  for row in rows do
    match row with
    | .config p s t line =>
      if cfg.isSome then throw s!"manifest line {line}: duplicate config row"
      cfg := some (p, s, t)
    | .host h => hostsRev := h :: hostsRev
    | .link l => linksRev := l :: linksRev
    | .emptyRandomSet => emptyRandomSets := emptyRandomSets + 1
    | .flow f => flowsRev := f :: flowsRev
  let some (policy, seed, topology) := cfg
    | throw "manifest missing config row"
  pure { policy, seed, topology, hosts := hostsRev.reverse, links := linksRev.reverse,
         emptyRandomSets, flows := flowsRev.reverse }

-- Event witness CSV parsing.
inductive EventRowKind
  | txStart
  | txComplete
  | remoteArrival
  | pendingEvent
  | summary
  deriving DecidableEq, Repr

structure TxStartRow where
  key : DaysExecutor.EventKey
  senderLp : Nat
  egressLink : Nat
  remoteTargetLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  txCompleteTimeNs : Nat
  txCompleteSeq : Nat
  remoteArrivalTimeNs : Nat
  remoteArrivalSeq : Nat
  line : Nat

structure TxCompleteRow where
  key : DaysExecutor.EventKey
  senderLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  line : Nat

structure RemoteArrivalRow where
  key : DaysExecutor.EventKey
  remoteTargetLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  status : String
  line : Nat

structure PendingEventRow where
  key : DaysExecutor.EventKey
  targetLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  isTxComplete : Bool
  line : Nat

structure SummaryRow where
  totalDepartures : Nat
  line : Nat

inductive EventRecord
  | txStart (row : TxStartRow)
  | txComplete (row : TxCompleteRow)
  | remoteArrival (row : RemoteArrivalRow)
  | pendingEvent (row : PendingEventRow)
  | summary (row : SummaryRow)

def isDataPacketKind : String → Bool
  | "data" | "tcp_data" | "roce_data" | "roce_trimmed" | "hpcc_data" => true
  | _ => false

def isFeedbackPacketKind : String → Bool
  | "feedback" | "tcp_ack" | "tcp_sack_ack" | "roce_ack" | "roce_nack" | "roce_selective_ack" | "roce_nscc_ack"
  | "roce_selective_nack" | "hpcc_ack" | "hpcc_nack" => true
  | _ => false

private def parseEventKey (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String DaysExecutor.EventKey := do
  pure
    { timeNs := ← parseU64 idx fields "time_ns"
      phase := ← parseU64 idx fields "event_phase"
      originNode := ← parseU64 idx fields "event_origin_node"
      originSeq := ← parseU64 idx fields "event_origin_sequence" }

private def parseEventRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String EventRecord := do
  let read := getField idx fields
  let parse : Except String EventRecord := do
    match ← read "kind" with
    | "tx_start" =>
      let key ← parseEventKey idx fields
      unless key.phase = 2 do throw "tx_start must have event_phase 2"
      let senderLp ← parseU64 idx fields "sender_lp"
      unless key.originNode = senderLp do throw "tx_start origin_node must equal sender_lp"
      let egressLink ← parseU64 idx fields "egress_link"
      let remoteTargetLp ← parseU64 idx fields "remote_target_lp"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      unless isDataPacketKind packetKind || isFeedbackPacketKind packetKind do
        throw s!"invalid packet_kind for ECMP tx_start: '{packetKind}'"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "tx_start size_bytes must be positive"
      let txCompleteTimeNs ← parseU64 idx fields "tx_complete_time_ns"
      let txCompleteSeq ← parseU64 idx fields "tx_complete_seq"
      let remoteArrivalTimeNs ← parseU64 idx fields "remote_arrival_time_ns"
      let remoteArrivalSeq ← parseU64 idx fields "remote_arrival_seq"
      pure (.txStart
        { key, senderLp, egressLink, remoteTargetLp, payload, flow, packetKind, sizeBytes,
          txCompleteTimeNs, txCompleteSeq, remoteArrivalTimeNs, remoteArrivalSeq, line })
    | "tx_complete" =>
      let key ← parseEventKey idx fields
      unless key.phase = 1 do throw "tx_complete must have event_phase 1"
      let senderLp ← parseU64 idx fields "sender_lp"
      unless key.originNode = senderLp do throw "tx_complete origin_node must equal sender_lp"
      let status ← read "status"
      unless status = "completed" do throw s!"invalid tx_complete status: '{status}'"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "tx_complete size_bytes must be positive"
      pure (.txComplete { key, senderLp, payload, flow, packetKind, sizeBytes, line })
    | "remote_arrival" =>
      let key ← parseEventKey idx fields
      unless key.phase = 0 do throw "remote_arrival must have event_phase 0"
      let remoteTargetLp ← parseU64 idx fields "remote_target_lp"
      let status ← read "status"
      unless status = "admitted" || status = "dropped" || status = "delivered" || status = "feedback" || status = "trimmed" do
        throw s!"invalid remote_arrival status: '{status}'"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "remote_arrival size_bytes must be positive"
      pure (.remoteArrival { key, remoteTargetLp, payload, flow, packetKind, sizeBytes, status, line })
    | "pending_event" =>
      let key ← parseEventKey idx fields
      let status ← read "status"
      let (isTxComplete, targetLp) ← match status with
        | "pending_tx_complete" =>
          unless key.phase = 1 do throw "pending_tx_complete must have event_phase 1"
          pure (true, ← parseU64 idx fields "sender_lp")
        | "pending_remote_arrival" =>
          unless key.phase = 0 do throw "pending_remote_arrival must have event_phase 0"
          pure (false, ← parseU64 idx fields "remote_target_lp")
        | other => throw s!"invalid pending_event status: '{other}'"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "pending_event size_bytes must be positive"
      pure (.pendingEvent { key, targetLp, payload, flow, packetKind, sizeBytes, isTxComplete, line })
    | "summary" =>
      let status ← read "status"
      unless status = "total_departures" do throw s!"invalid summary status: '{status}'"
      let totalDepartures ← parseU64 idx fields "count"
      pure (.summary { totalDepartures, line })
    | other => throw s!"invalid ECMP event row kind: '{other}'"
  parse.mapError fun error => s!"line {line}: {error}"

def parseEventsCsv (content : String) : Except String (List EventRecord) :=
  parseCsvRows content
    ["kind", "time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "sender_lp",
     "egress_link", "remote_target_lp", "payload", "flow_id", "packet_kind", "size_bytes",
     "tx_complete_time_ns", "tx_complete_seq", "remote_arrival_time_ns",
     "remote_arrival_seq", "status", "count"]
    parseEventRow

-- Fabric verification and reverse-BFS shortest-path distances.
structure VerifiedFabric where
  hostAttach : Std.HashMap Nat Nat
  hostLp : Std.HashMap Nat Nat
  linkById : Std.HashMap Nat LinkDecl
  linkByEndpoints : Std.HashMap (Endpoint × Endpoint) LinkDecl
  lpOwner : Std.HashMap Nat Endpoint
  switchLpEgress : Std.HashMap Nat LinkDecl
  fwdAdj : Std.HashMap Endpoint (List Endpoint)
  revAdj : Std.HashMap Endpoint (List Endpoint)

private def verifyFabric (m : Manifest) : Except String VerifiedFabric := do
  let mut hostAttach : Std.HashMap Nat Nat := {}
  let mut hostLp : Std.HashMap Nat Nat := {}
  let mut lpOwner : Std.HashMap Nat Endpoint := {}
  let mut expectedEdges : Std.HashSet (Endpoint × Endpoint) := {}
  for h in m.hosts do
    require h.line (!hostAttach.contains h.hostId) s!"duplicate host declaration {h.hostId}"
    require h.line (!lpOwner.contains h.hostLp) s!"duplicate LP id {h.hostLp}"
    hostAttach := hostAttach.insert h.hostId h.switchId
    hostLp := hostLp.insert h.hostId h.hostLp
    lpOwner := lpOwner.insert h.hostLp (.host h.hostId)
    expectedEdges := expectedEdges.insert (.host h.hostId, .switch h.switchId)
    expectedEdges := expectedEdges.insert (.switch h.switchId, .host h.hostId)

  match m.policy, m.topology with
  | .shortestPath, .graph count =>
    for h in m.hosts do
      require h.line (h.switchId < count) s!"unknown attachment switch {h.switchId}"
    for l in m.links do
      if let (.switch u, .switch v) := (l.src, l.dst) then
        require l.line (u % 2^32 < count && v % 2^32 < count) "switch outside declared graph"
        expectedEdges := expectedEdges.insert (l.src, l.dst) |>.insert (l.dst, l.src)
  | .fatTreeEcmp, .fatTree k =>
    if k < 2 || k % 2 != 0 then
      throw s!"FatTreeEcmp requires even k >= 2, got {k}"
    let halfK := k / 2
    let numLayer := k * halfK
    let coreStart := 2 * numLayer
    for h in m.hosts do
      require h.line (h.switchId < numLayer)
        s!"FatTree host {h.hostId} attaches to non-edge switch {h.switchId}"
    for e in List.range numLayer do
      let pod := e / halfK
      for g in List.range halfK do
        let agg := numLayer + pod * halfK + g
        expectedEdges := expectedEdges.insert (.switch e, .switch agg)
        expectedEdges := expectedEdges.insert (.switch agg, .switch e)
    for pod in List.range k do
      for g in List.range halfK do
        let agg := numLayer + pod * halfK + g
        for c in List.range halfK do
          let core := coreStart + g * halfK + c
          expectedEdges := expectedEdges.insert (.switch agg, .switch core)
          expectedEdges := expectedEdges.insert (.switch core, .switch agg)
  | .simAiEcmp, .spectrumX gpus gps npa asws psws =>
    if gpus = 0 || gps = 0 || npa = 0 || psws = 0 then
      throw "SpectrumX parameters must be positive"
    if gpus % gps != 0 then
      throw "SpectrumX gpus must be a multiple of gpus_per_server"
    let seg := gps * npa
    if gpus > seg && gpus % seg != 0 then
      throw "SpectrumX gpus leaves a ragged last segment"
    let expAsws := ((gpus + seg - 1) / seg) * gps
    if asws != expAsws then
      throw s!"SpectrumX asws={asws} disagrees with derived {expAsws}"
    if m.hosts.length != gpus then
      throw s!"SpectrumX manifest host count {m.hosts.length} != gpus {gpus}"
    for g in List.range gpus do
      let some sw := hostAttach.get? g
        | throw s!"SpectrumX manifest missing GPU host {g}"
      let expAsw := railAswOf gps npa g
      if sw != expAsw then
        throw s!"SpectrumX GPU {g} attached to switch {sw}, expected ASW {expAsw}"
    for a in List.range asws do
      for p in List.range psws do
        expectedEdges := expectedEdges.insert (.switch a, .switch (asws + p))
        expectedEdges := expectedEdges.insert (.switch (asws + p), .switch a)
  | _, _ =>
    throw "ECMP manifest policy and topology mismatch"

  let mut linkById : Std.HashMap Nat LinkDecl := {}
  let mut linkByEndpoints : Std.HashMap (Endpoint × Endpoint) LinkDecl := {}
  let mut switchLpEgress : Std.HashMap Nat LinkDecl := {}
  let mut fwdAdj : Std.HashMap Endpoint (List Endpoint) := {}
  let mut revAdj : Std.HashMap Endpoint (List Endpoint) := {}
  for l in m.links do
    require l.line (!linkById.contains l.linkId) s!"duplicate link_id {l.linkId}"
    require l.line (!linkByEndpoints.contains (l.src, l.dst))
      s!"duplicate directed link {l.src.label} -> {l.dst.label}"
    require l.line (expectedEdges.contains (l.src, l.dst))
      s!"link {l.linkId} ({l.src.label} -> {l.dst.label}) does not belong to declared fabric"
    match l.src with
    | .host h =>
      let some hlp := hostLp.get? h
        | throw s!"manifest line {l.line}: link {l.linkId} references undeclared host {h}"
      require l.line (l.sendingLp = hlp)
        s!"host link {l.linkId} sending_lp {l.sendingLp} != host_lp {hlp}"
    | .switch _ =>
      require l.line (!lpOwner.contains l.sendingLp)
        s!"switch link {l.linkId} reuses sending_lp {l.sendingLp}"
      lpOwner := lpOwner.insert l.sendingLp l.src
      switchLpEgress := switchLpEgress.insert l.sendingLp l
    linkById := linkById.insert l.linkId l
    linkByEndpoints := linkByEndpoints.insert (l.src, l.dst) l
    fwdAdj := fwdAdj.insert l.src (l.dst :: fwdAdj.getD l.src [])
    revAdj := revAdj.insert l.dst (l.src :: revAdj.getD l.dst [])

  if linkByEndpoints.size != expectedEdges.size then
    throw s!"manifest link count ({linkByEndpoints.size}) disagrees with expected fabric links ({expectedEdges.size})"

  pure { hostAttach, hostLp, linkById, linkByEndpoints, lpOwner, switchLpEgress, fwdAdj, revAdj }

-- Reverse BFS computing shortest-path hop distance from every physical node to `dest`.
private def computeReverseDistances (revAdj : Std.HashMap Endpoint (List Endpoint)) (dest : Endpoint) :
    Std.HashMap Endpoint Nat :=
  let rec bfs (fuel : Nat) (frontier : List Endpoint) (dist : Nat) (seen : Std.HashMap Endpoint Nat) :
      Std.HashMap Endpoint Nat :=
    match fuel, frontier with
    | 0, _ | _, [] => seen
    | fuel + 1, _ =>
      let (nextRev, seen') := frontier.foldl (fun (acc : List Endpoint × Std.HashMap Endpoint Nat) u =>
        (revAdj.getD u []).foldl (fun (acc2 : List Endpoint × Std.HashMap Endpoint Nat) pred =>
          if acc2.2.contains pred then acc2
          else (pred :: acc2.1, acc2.2.insert pred (dist + 1))
        ) acc
      ) ([], seen)
      bfs fuel nextRev.reverse (dist + 1) seen'
  let init : Std.HashMap Endpoint Nat := ({} : Std.HashMap Endpoint Nat).insert dest 0
  bfs (revAdj.size + 2) [dest] 0 init

structure ExpectedHop where
  linkId : Nat
  senderLp : Nat
  remoteTargetLp : Nat
  deriving DecidableEq, Repr

structure ExpectedFlowRoutes where
  srcHost : Nat
  dstHost : Nat
  forwardHops : Array ExpectedHop
  reverseHops : Array ExpectedHop

private def materializeHops (fabric : VerifiedFabric) (srcHost dstHost : Nat) (switches : List Nat) :
    Except String (Array ExpectedHop) := do
  let endpoints : List Endpoint :=
    [.host srcHost] ++ switches.map Endpoint.switch ++ [.host dstHost]
  let rec pairs : List Endpoint → List (Endpoint × Endpoint)
    | a :: b :: rest => (a, b) :: pairs (b :: rest)
    | _ => []
  let hopPairs := pairs endpoints
  let mut links : Array LinkDecl := #[]
  for (u, v) in hopPairs do
    let some l := fabric.linkByEndpoints.get? (u, v)
      | throw s!"expected route hop {u.label} -> {v.label} missing from verified fabric"
    links := links.push l
  let some dstLp := fabric.hostLp.get? dstHost
    | throw s!"missing host_lp for destination host {dstHost}"
  let mut hops : Array ExpectedHop := #[]
  for i in List.range links.size do
    if hcur : i < links.size then
      let cur := links[i]
      let nextLp := if hnext : i + 1 < links.size then links[i + 1].sendingLp else dstLp
      hops := hops.push { linkId := cur.linkId, senderLp := cur.sendingLp, remoteTargetLp := nextLp }
  pure hops

private def shortestNextSwitches
    (fabric : VerifiedFabric)
    (distMap : Std.HashMap Endpoint Nat)
    (curSw : Nat)
    (descending : Bool) : Except String (Array Nat) := do
  let some dCur := distMap.get? (.switch curSw)
    | throw s!"switch {curSw} cannot reach terminal destination"
  if dCur = 0 then
    throw s!"switch {curSw} unexpectedly at distance 0 from host terminal"
  let mut cands : Array Nat := #[]
  for next in fabric.fwdAdj.getD (.switch curSw) [] do
    if let .switch nextSw := next then
      if distMap.get? next == some (dCur - 1) then
        cands := cands.push nextSw
  let sorted := (cands.toList.mergeSort (fun a b => if descending then a ≥ b else a ≤ b)).toArray
  if sorted.isEmpty then
    throw s!"switch {curSw} has no shortest-path switch candidates"
  pure sorted

private def pickCandidate (cands : Array Nat) (index : Nat) (label : String) : Except String Nat :=
  match cands[index]? with
  | some sw => pure sw
  | none => throw s!"candidate index {index} out of bounds for {label} (size {cands.size})"

/-- ShortestPath breaks equal-distance ties by the binary heap's pop order.
When removing the root, promote the smaller child (right on a tie), stopping
only at a strictly greater distance. New distances never decrease, so each
push simply appends. -/
private def popNearest (heap : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let last := heap.back!
  let mut h := heap.pop
  if h.isEmpty then return h
  let mut i := 0
  for _ in [:h.size] do
    let l := 2 * i + 1
    let r := l + 1
    if l ≥ h.size then break
    let child := if r < h.size && h[r]!.1 ≤ h[l]!.1 then r else l
    if last.1 < h[child]!.1 then break
    h := h.set! i h[child]!
    i := child
  return h.set! i last

/-- Uniform link costs make the first discovery shortest. Search the canonical
switch graph in descending neighbour order. Store reversed paths so children
share the tail back to their source. Torus duplicates use tagged ports and
never enter the search from the untagged attachment. -/
private def shortestPaths (adj : Std.HashMap Nat (List Nat)) (src : Nat) :
    Std.HashMap Nat (List Nat) := Id.run do
  let mut paths := (∅ : Std.HashMap Nat (List Nat)).insert src [src]
  let mut heap := #[(0, src)]
  for _ in [:adj.size] do
    if heap.isEmpty then break
    let (d, u) := heap[0]!
    heap := popNearest heap
    let path := paths[u]!
    for v in adj.getD u [] do
      if !paths.contains v then
        paths := paths.insert v (v :: path)
        heap := heap.push (d + 1, v)
  return paths

/-- Canonical ordering key mirroring the derived `Ord` of `TrafficKey` in
`src/scenario/compile.rs`. -/
def TrafficInputs.ordKey (t : TrafficInputs) : List Nat :=
  let (termTag, termVal) := match t.termination with
    | .bytes b => (0, b)
    | .durationNs d => (1, d)
  let (kindTag, kindWords) := match t.kind with
    | .constant => (0, [])
    | .tcpReno => (1, [])
    | .tcpCubic => (2, [])
    | .tcpDctcp => (3, [])
    | .roceDcqcn d rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
      (5, d.seedWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++
        recovery.ordWords)
    | .roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
      (6, [fbPrio, rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++
        recovery.ordWords)
    | .roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
      (7, swift.seedWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++
        recovery.ordWords)
    | .roceHpcc h rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
      -- Tag 7 belongs to Swift, which precedes HPCC in the Rust enum order.
      (8, h.ordWords ++ [rto, ackEvery, nackInt, dupAck, ackSize, winBytes, varWin] ++
        recovery.ordWords)
  [t.initialDelayNs, t.intervalNs, t.packetSizeBytes, termTag, termVal, kindTag] ++ kindWords

def Pairing.ordTag : Pairing → Nat
  | .random => 0
  | .switchOffsetHalf => 1
  | .sameSwitchNext => 2

private def flowSetOrdKey (fc prio : Nat) (t : TrafficInputs) (p : Pairing) : List Nat :=
  [fc, prio] ++ t.ordKey ++ [p.ordTag]

/-
LeanGuard replays rand 0.10.2 on 64-bit targets. Workload generation is outside
the protocol theorems, which range over all admitted inputs.
https://github.com/rust-random/rand/tree/1540ea327e8beaf0694ea64f6d9eb8eaadd47bd5/src
* `SmallRng` in rngs/small.rs and `Xoshiro256PlusPlus` in rngs/xoshiro256plusplus.rs define
  the stream.
* `partial_shuffle` in seq/slice.rs defines a full shuffle. Below u32::MAX hosts it uses
  `IncreasingUniform` in seq/increasing_uniform.rs with `sample_single` in
  distr/uniform_int.rs.
* `sample` in seq/index.rs selects `sample_floyd` for two indices.

Differences from the standard
* Days orders declarations by count first and shares one seeded stream across random sets.
* If any switch has multiple hosts, each random set shuffles the sorted host IDs and takes
  a prefix. Source i in that permutation targets (i + ⌊n/2⌋) mod n. Even an empty prefix
  consumes that shuffle.
* With one host per switch, each member takes a separate two-index sample, so an empty
  set consumes nothing. Structural pairings leave the stream unchanged.
-/
private def rotl64 (x r : UInt64) : UInt64 :=
  (x <<< r) ||| (x >>> (64 - r))

private structure Xoshiro256 where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64

private def Xoshiro256.seedFromU64 (seed : Nat) : Xoshiro256 :=
  let a1 := SplitMix.wrap (seed + SplitMix.golden)
  let a2 := SplitMix.wrap (a1 + SplitMix.golden)
  let a3 := SplitMix.wrap (a2 + SplitMix.golden)
  let a4 := SplitMix.wrap (a3 + SplitMix.golden)
  ⟨UInt64.ofNat (SplitMix.finish a1), UInt64.ofNat (SplitMix.finish a2),
   UInt64.ofNat (SplitMix.finish a3), UInt64.ofNat (SplitMix.finish a4)⟩

private def Xoshiro256.nextU64 (r : Xoshiro256) : UInt64 × Xoshiro256 :=
  let res := rotl64 (r.s0 + r.s3) 23 + r.s0
  let t := r.s1 <<< 17
  let s2 := r.s2 ^^^ r.s0
  let s3 := r.s3 ^^^ r.s1
  let s1 := r.s1 ^^^ s2
  let s0 := r.s0 ^^^ s3
  let s2 := s2 ^^^ t
  let s3 := rotl64 s3 45
  (res, ⟨s0, s1, s2, s3⟩)

private def Xoshiro256.nextU32 (r : Xoshiro256) : Nat × Xoshiro256 :=
  let (v, r') := r.nextU64
  ((v >>> 32).toNat, r')

private def randomRangeU32 (r : Xoshiro256) (bound : Nat) : Nat × Xoshiro256 :=
  let (raw, r) := r.nextU32
  if bound == 0 || bound == 2 ^ 32 then (raw, r)
  else
    let prod := raw * bound
    let result := prod / 2 ^ 32
    let lo := prod % 2 ^ 32
    let negRange := (2 ^ 32 - bound) % 2 ^ 32
    if lo > negRange then
      let (raw2, r) := r.nextU32
      let newHi := (raw2 * bound) / 2 ^ 32
      (if lo + newHi ≥ 2 ^ 32 then result + 1 else result, r)
    else
      (result, r)

private def calcBoundU32 (m : Nat) : Nat × Nat := Id.run do
  let mut prod := m
  let mut cur := m + 1
  for _ in [:16] do
    if prod * cur < 2 ^ 32 then
      prod := prod * cur
      cur := cur + 1
    else
      break
  return (prod, cur - m)

private def sampleCanonicalFlowPairs (hostIds : Array Nat) (distinctSource : Bool)
    (rng : Xoshiro256) (count : Nat) : Except String (Array (Nat × Nat) × Xoshiro256) := do
  let len := hostIds.size
  if len < 2 then throw "flow sets require at least two configured host attachments"
  if len ≥ 2 ^ 32 then throw "flow-set host count exceeds u32"
  let mut r := rng
  if !distinctSource then
    let mut pairs : Array (Nat × Nat) := #[]
    for _ in [:count] do
      let (t0, r1) := randomRangeU32 r (len - 1)
      let (t1, r2) := randomRangeU32 r1 len
      r := r2
      let i0 := if t0 == t1 then len - 1 else t0
      pairs := pairs.push (hostIds[i0]!, hostIds[t1]!)
    return (pairs, r)
  if count > len then
    throw s!"flow count {count} exceeds the {len} distinct source hosts available"
  let mut sources := hostIds
  let mut n : Nat := 0
  let mut chunk : Nat := 0
  let mut rem : Nat := 1
  for i in [:len] do
    let nextN := n + 1
    if rem == 0 then
      let (bound, cnt) := calcBoundU32 nextN
      let (c, r') := randomRangeU32 r bound
      r := r'
      chunk := c
      rem := cnt - 1
    else
      rem := rem - 1
    let idx := if rem == 0 then chunk else chunk % nextN
    if rem != 0 then chunk := chunk / nextN
    n := nextN
    let tmp := sources[i]!
    sources := sources.set! i sources[idx]!
    sources := sources.set! idx tmp
  let offset := len / 2
  let mut pairs : Array (Nat × Nat) := #[]
  for i in [:count] do
    pairs := pairs.push (sources[i]!, sources[(i + offset) % len]!)
  return (pairs, r)

#guard (Xoshiro256.seedFromU64 0).nextU64.1 == 5987356902031041503
#guard match sampleCanonicalFlowPairs (Array.range 16) true (Xoshiro256.seedFromU64 21008) 1 with
  | .ok (pairs, _) => pairs == #[(7, 3)]
  | .error _ => false

private def structuralFlowPairs (allHosts : Array Nat) (grid : Array (Array Nat))
    (pairing : Pairing) (fc : Nat) : Except String (Array (Nat × Nat)) := do
  let ordinals := grid[0]!.size
  unless grid.all (·.size == ordinals) do
    throw "structural pairing requires the same host count on every attachment switch"
  let switches := grid.size
  unless fc ≤ switches * ordinals do
    throw s!"structural flow-set count {fc} exceeds {switches * ordinals} host attachments"
  if pairing == .switchOffsetHalf && switches % 2 != 0 then
    throw s!"SwitchOffsetHalf requires an even switch count, got {switches}"
  if pairing == .sameSwitchNext && ordinals < 2 then
    throw "SameSwitchNext requires at least two hosts per attachment switch"
  let mut pos : Std.HashMap Nat (Nat × Nat) := {}
  for sw in [:switches] do
    let rack := grid[sw]!
    for ord in [:ordinals] do
      pos := pos.insert rack[ord]! (sw, ord)
  let mut ps : Array (Nat × Nat) := #[]
  for mIdx in [:fc] do
    let src := allHosts[mIdx]!
    let some (sw, ord) := pos.get? src | throw s!"missing host {src} in attachment grid"
    let dst := match pairing with
      | .switchOffsetHalf => grid[(sw + switches / 2) % switches]![ord]!
      | .sameSwitchNext => grid[sw]![(ord + 1) % ordinals]!
      | .random => src
    ps := ps.push (src, dst)
  pure ps

private def checkFlowSetRuns (allHosts : Array Nat) (grid : Array (Array Nat))
    (distinctSource : Bool) (setFlows : Array FlowDecl)
    (rng : Xoshiro256) (prevKey : Option (List Nat)) (prevDup idx : Nat) :
    Except String Unit := do
  if h : idx < setFlows.size then
    let f0 := setFlows[idx]
    let .setMember fc prio pairing dupOrd memOrd := f0.key
      | throw s!"manifest line {f0.line}: unexpected flow key in set_member section"
    require f0.line (fc > 0 && memOrd == 0)
      s!"manifest flow {f0.flowId}: invalid flow_set start (flow_count={fc}, member_ordinal={memOrd})"
    let some t0 := f0.traffic
      | throw s!"manifest line {f0.line}: flow {f0.flowId} missing traffic_fields"
    let key := flowSetOrdKey fc prio t0 pairing
    if prevKey == some key then
      require f0.line (dupOrd == prevDup + 1)
        s!"manifest flow {f0.flowId}: duplicate flow_set ordinal mismatch"
    else
      require f0.line (prevKey.all (· < key) && dupOrd == 0)
        s!"manifest flow {f0.flowId}: flow_sets out of canonical order"
    require f0.line (idx + fc ≤ setFlows.size)
      s!"manifest flow {f0.flowId}: truncated flow_set (expected {fc} members)"
    let (pairs, rng') ← match pairing with
      | .random => sampleCanonicalFlowPairs allHosts distinctSource rng fc
      | .switchOffsetHalf | .sameSwitchNext =>
        pure (← structuralFlowPairs allHosts grid pairing fc, rng)
    for mIdx in [:fc] do
      let some fm := setFlows[idx + mIdx]? | throw "set_member index out of bounds"
      let .setMember fc' prio' pairing' dupOrd' memOrd' := fm.key
        | throw s!"manifest line {fm.line}: expected set_member"
      require fm.line (fc' == fc && prio' == prio && pairing' == pairing &&
        dupOrd' == dupOrd && memOrd' == mIdx && fm.traffic == some t0)
        s!"manifest flow {fm.flowId}: set_member metadata mismatch at member {mIdx}"
      let (expSrc, expDst) := pairs[mIdx]!
      require fm.line (fm.srcHost == expSrc && fm.dstHost == expDst)
        s!"manifest flow {fm.flowId}: set_member endpoints ({fm.srcHost} -> {fm.dstHost}) disagree with derived ({expSrc} -> {expDst})"
    if hpos : 0 < fc then
      checkFlowSetRuns allHosts grid distinctSource setFlows rng' (some key) dupOrd (idx + fc)
termination_by setFlows.size - idx

private def checkFlowSets (m : Manifest) : Except String Unit := do
  -- Verify canonical flow-key section ordering: Explicit (0) <= SetMember (1) <= Stage (2).
  let mut sec : Nat := 0
  let mut setFlows : Array FlowDecl := #[]
  for f in m.flows do
    let s := match f.key with
      | .explicit .. => 0
      | .setMember .. => 1
      | .collectiveStage .. | .nonRouted => 2
    require f.line (s ≥ sec) s!"manifest flow {f.flowId} out of canonical key-kind order"
    sec := s
    if s == 1 then setFlows := setFlows.push f
  if setFlows.isEmpty && m.emptyRandomSets == 0 then return
  if m.hosts.length < 2 then
    throw "flow sets require at least two configured host attachments"
  -- Build sorted host list and attachment grid `[switch rank][rack ordinal]`.
  let allHosts := ((m.hosts.map (·.hostId)).mergeSort (· ≤ ·)).toArray
  let mut bySwitch : Std.HashMap Nat (Array Nat) := {}
  for h in m.hosts do
    bySwitch := bySwitch.insert h.switchId ((bySwitch.getD h.switchId #[]).push h.hostId)
  let switchIds := ((bySwitch.toList.map (·.1)).mergeSort (· ≤ ·)).toArray
  let grid := switchIds.map fun sw => ((bySwitch.getD sw #[]).toList.mergeSort (· ≤ ·)).toArray
  let distinctSource := grid.any (·.size > 1)
  let mut rng := Xoshiro256.seedFromU64 m.seed
  -- Empty declarations have no member rows. All of them sort before the first member.
  for _ in [:m.emptyRandomSets] do
    let (_, rng') ← sampleCanonicalFlowPairs allHosts distinctSource rng 0
    rng := rng'
  checkFlowSetRuns allHosts grid distinctSource setFlows rng none 0 0

private def computeFlowRoutes (m : Manifest) (fabric : VerifiedFabric) :
    Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) := do
  checkFlowSets m
  let mut routes : Std.HashMap Nat ExpectedFlowRoutes := {}
  let mut distCache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat) := {}
  let mut simaiOrdinals : Std.HashMap (Nat × Nat) Nat := {}
  let mut bySource : Std.HashMap Nat (List (FlowDecl × Nat)) := ∅
  let mut expectedFlowId : Nat := 0
  for f in m.flows do
    require f.line (f.flowId = expectedFlowId)
      s!"manifest flow_id {f.flowId} is not contiguous (expected {expectedFlowId})"
    expectedFlowId := expectedFlowId + 1
    if !f.routed then
      continue
    let some srcSw := fabric.hostAttach.get? f.srcHost
      | throw s!"manifest line {f.line}: flow {f.flowId} unknown source host {f.srcHost}"
    let some dstSw := fabric.hostAttach.get? f.dstHost
      | throw s!"manifest line {f.line}: flow {f.flowId} unknown destination host {f.dstHost}"
    if m.policy == .shortestPath then
      bySource := bySource.insert srcSw ((f, dstSw) :: bySource.getD srcSw [])
      continue
    let dstTerm : Endpoint := .host f.dstHost
    let fwdDist : Std.HashMap Endpoint Nat ← match distCache.get? dstTerm with
      | some dm => pure dm
      | none =>
        let dm := computeReverseDistances fabric.revAdj dstTerm
        distCache := distCache.insert dstTerm dm
        pure dm
    let (fwdSwitches, revSwitches) ← match m.policy, m.topology with
      | .fatTreeEcmp, .fatTree _k =>
        let some traffic := f.traffic
          | throw s!"manifest line {f.line}: routed flow {f.flowId} missing traffic_fields"
        let h ← fatTreeFlowHash m.seed f traffic
        let some dSrc := fwdDist.get? (.switch srcSw)
          | throw s!"manifest line {f.line}: source switch {srcSw} cannot reach host {f.dstHost}"
        let fwd ←
          if dSrc == 1 then
            pure [srcSw]
          else if dSrc == 3 then
            let aggCands ← shortestNextSwitches fabric fwdDist srcSw false
            let srcAgg ← pickCandidate aggCands (h % aggCands.size) "FatTree same-pod agg"
            let dstCands ← shortestNextSwitches fabric fwdDist srcAgg false
            unless dstCands == #[dstSw] do
              throw s!"FatTree same-pod agg {srcAgg} shortest-path successor mismatch toward host {f.dstHost}"
            pure [srcSw, srcAgg, dstSw]
          else if dSrc == 5 then
            let aggCands ← shortestNextSwitches fabric fwdDist srcSw false
            let srcAgg ← pickCandidate aggCands (h % aggCands.size) "FatTree cross-pod agg"
            let coreCands ← shortestNextSwitches fabric fwdDist srcAgg false
            let coreSw ← pickCandidate coreCands ((h >>> 32) % coreCands.size) "FatTree cross-pod core"
            let dstAggCands ← shortestNextSwitches fabric fwdDist coreSw false
            unless dstAggCands.size == 1 do
              throw s!"FatTree core {coreSw} expected unique shortest-path dst agg toward host {f.dstHost}"
            let dstAgg ← pickCandidate dstAggCands 0 "FatTree dst agg"
            let dstSwCands ← shortestNextSwitches fabric fwdDist dstAgg false
            unless dstSwCands == #[dstSw] do
              throw s!"FatTree dst agg {dstAgg} shortest-path successor mismatch toward host {f.dstHost}"
            pure [srcSw, srcAgg, coreSw, dstAgg, dstSw]
          else
            throw s!"unexpected FatTree switch distance {dSrc} from S:{srcSw} to H:{f.dstHost}"
        pure (fwd, fwd.reverse)
      | .simAiEcmp, .spectrumX gpus gps npa _asws _psws =>
        let ord := simaiOrdinals.getD (f.srcHost, f.dstHost) 0
        simaiOrdinals := simaiOrdinals.insert (f.srcHost, f.dstHost) (ord + 1)
        let some dSrc := fwdDist.get? (.switch srcSw)
          | throw s!"manifest line {f.line}: source ASW {srcSw} cannot reach GPU {f.dstHost}"
        let fwd ←
          if dSrc == 1 then
            pure [srcSw]
          else if dSrc == 3 then
            -- SimAI orders PSW candidates in descending switch ID.
            let pswCands ← shortestNextSwitches fabric fwdDist srcSw true
            let hash := (simaiDataHash gpus gps npa f.srcHost f.dstHost ord).toNat
            let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI data PSW"
            let dstCands ← shortestNextSwitches fabric fwdDist pswSw true
            unless dstCands == #[dstSw] do
              throw s!"SimAI PSW {pswSw} shortest-path successor mismatch toward GPU {f.dstHost}"
            pure [srcSw, pswSw, dstSw]
          else
            throw s!"unexpected SpectrumX switch distance {dSrc} from S:{srcSw} to H:{f.dstHost}"
        let srcTerm : Endpoint := .host f.srcHost
        let revDist : Std.HashMap Endpoint Nat ← match distCache.get? srcTerm with
          | some dm => pure dm
          | none =>
            let dm := computeReverseDistances fabric.revAdj srcTerm
            distCache := distCache.insert srcTerm dm
            pure dm
        let some dDst := revDist.get? (.switch dstSw)
          | throw s!"manifest line {f.line}: destination ASW {dstSw} cannot reach GPU {f.srcHost}"
        let rev ←
          if dDst == 1 then
            pure [dstSw]
          else if dDst == 3 then
            let pswCands ← shortestNextSwitches fabric revDist dstSw true
            let hash := (simaiFeedbackHash gpus gps npa f.srcHost f.dstHost ord).toNat
            let pswSw ← pickCandidate pswCands (hash % pswCands.size) "SimAI feedback PSW"
            let srcCands ← shortestNextSwitches fabric revDist pswSw true
            unless srcCands == #[srcSw] do
              throw s!"SimAI PSW {pswSw} shortest-path successor mismatch toward GPU {f.srcHost}"
            pure [dstSw, pswSw, srcSw]
          else
            throw s!"unexpected SpectrumX reverse switch distance {dDst} from S:{dstSw} to H:{f.srcHost}"
        pure (fwd, rev)
      | _, _ =>
        throw "ECMP policy/topology mismatch"
    let forwardHops ← materializeHops fabric f.srcHost f.dstHost fwdSwitches
    let reverseHops ← materializeHops fabric f.dstHost f.srcHost revSwitches
    routes := routes.insert f.flowId { srcHost := f.srcHost, dstHost := f.dstHost, forwardHops, reverseHops }
  -- Sort once independent of manifest order. Retain one search tree at a time.
  let mut adj : Std.HashMap Nat (List Nat) := ∅
  if !bySource.isEmpty then
    for (ep, neighbours) in fabric.fwdAdj do
      if let .switch u := ep then
        let vs := neighbours.filterMap fun
          | .host _ => none
          | .switch v => some v
        adj := adj.insert u (vs.mergeSort (· ≥ ·))
  for (src, requests) in bySource do
    let paths := shortestPaths adj src
    for (f, dst) in requests do
      let some rev := paths.get? dst | throw s!"flow {f.flowId} has no path from {src} to {dst}"
      let forwardHops ← materializeHops fabric f.srcHost f.dstHost rev.reverse
      let reverseHops ← materializeHops fabric f.dstHost f.srcHost rev
      routes := routes.insert f.flowId ⟨f.srcHost, f.dstHost, forwardHops, reverseHops⟩
  pure (routes, distCache)

structure RunFlow where
  source : Nat
  target : Nat
  priority : Nat
  feedback : Nat
  route : List Nat
  reverse : List Nat

structure RunLink where
  source : Nat
  target : Nat
  rate : Nat
  delay : Nat

structure Network where
  manifest : Manifest
  owners : Std.HashMap Nat Endpoint
  flows : Std.HashMap Nat RunFlow
  links : Std.HashMap Nat RunLink

private def checkPriorities (decl : FlowDecl) (f : RunFlow) : Except String Unit := do
  -- Collective manifests declare the traffic kind but omit the data class.
  let priority := match decl.key with
    | .explicit p _ | .setMember _ p .. => p
    | _ => f.priority
  let feedback := match decl.traffic.map (·.kind) with
    | some (.roceDcqcn d ..) => d.feedbackPriority
    | some (.roceLineRate p ..) => p
    | some (.roceSwift s ..) => s.feedbackPriority
    | some (.roceHpcc h ..) => h.feedbackPriority
    | _ => priority
  require decl.line (priority < 8 && f.priority == priority && f.feedback == feedback)
    s!"flow {decl.flowId} priority mismatch"

/-- Join all lowered routes to the input graph before checking any service,
including flows with no transmissions before the cut. -/
def checkRoutes (csv rawFlows rawLinks : String) (seed : Nat) : Except String Network := do
  let manifest ← parseManifestCsv csv
  unless manifest.seed == seed do throw "routing manifest seed mismatch"
  let fabric ← verifyFabric manifest
  let (routes, _) ← computeFlowRoutes manifest fabric
  let runFlows ← Witness.rows rawFlows
      "flow_id,source,target,priority,feedback_priority,route,reverse_route" fun _ get => do
    let n := fun name => do Witness.u64 (← get name)
    return (← n "flow_id", RunFlow.mk (← n "source") (← n "target") (← n "priority")
      (← n "feedback_priority") (← Witness.ids (← get "route")) (← Witness.ids (← get "reverse_route")))
  unless runFlows.length == manifest.flows.length do throw "routing manifest flow count mismatch"
  let mut flows : Std.HashMap Nat RunFlow := ∅
  let mut lanes : Std.HashSet (Nat × Nat) := ∅
  for (id, f) in runFlows, decl in manifest.flows do
    require decl.line (id == decl.flowId && fabric.hostLp.get? decl.srcHost == some f.source &&
        fabric.hostLp.get? decl.dstHost == some f.target) s!"flow {id} endpoint mismatch"
    checkPriorities decl f
    if let some path := routes.get? id then
      require decl.line (f.route == path.forwardHops.toList.map (·.linkId) &&
          f.reverse == path.reverseHops.toList.map (·.linkId)) s!"flow {id} route mismatch"
    else
      require decl.line (f.route.isEmpty && f.reverse.isEmpty) s!"unexpected route for flow {id}"
      if f.source != f.target then lanes := lanes.insert (f.source, f.target)
    flows := flows.insert id f

  let runLinks ← Witness.rows rawLinks "link_id,source,target,rate_bps,propagation_ns" fun line get => do
    let n := fun name => do Witness.u64 (← get name)
    return (line, ← n "link_id", RunLink.mk (← n "source") (← n "target") (← n "rate_bps")
      (← n "propagation_ns"))
  let mut links : Std.HashMap Nat RunLink := ∅
  let expected := manifest.links.length + lanes.size
  for (line, id, link) in runLinks do
    require line (id == links.size && link.rate > 0) s!"invalid link {id} or rate"
    if let some l := fabric.linkById.get? id then
      -- A physical link terminates at the opposite port. A packet's
      -- destination LP is instead selected by the *next* hop.
      let some opposite := fabric.linkByEndpoints.get? (l.dst, l.src)
        | throw s!"missing opposite port for link {id}"
      require line (link.source == l.sendingLp && link.target == opposite.sendingLp)
        s!"link {id} endpoint mismatch"
    else
      require line (lanes.contains (link.source, link.target)) s!"unknown virtual lane {id}"
      lanes := lanes.erase (link.source, link.target)
    links := links.insert id link
  unless links.size == expected && lanes.isEmpty do throw "routing manifest link count mismatch"
  return { manifest, owners := fabric.lpOwner, flows, links }

private structure TxCompleteObligation where
  senderLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  deriving DecidableEq

private structure RemoteArrivalObligation where
  remoteTargetLp : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  hopIdx : Nat
  isFinalHop : Bool
  isData : Bool
  deriving DecidableEq

def checkRows (manifest : Manifest) (records : List EventRecord) : Except String Unit := do
  let fabric ← verifyFabric manifest
  let (flowRoutes, initDistCache) ← computeFlowRoutes manifest fabric

  let mut txStartsRev : List TxStartRow := []
  let mut txCompletesRev : List TxCompleteRow := []
  let mut remoteArrivalsRev : List RemoteArrivalRow := []
  let mut pendingRev : List PendingEventRow := []
  let mut summariesRev : List SummaryRow := []
  for rec in records do
    match rec with
    | .txStart r => txStartsRev := r :: txStartsRev
    | .txComplete r => txCompletesRev := r :: txCompletesRev
    | .remoteArrival r => remoteArrivalsRev := r :: remoteArrivalsRev
    | .pendingEvent r => pendingRev := r :: pendingRev
    | .summary r => summariesRev := r :: summariesRev

  let txStarts := txStartsRev.reverse
  let txCompletes := txCompletesRev.reverse
  let remoteArrivals := remoteArrivalsRev.reverse
  let pendings := pendingRev.reverse
  let summaries := summariesRev.reverse

  if txStarts.isEmpty then
    throw "ECMP certificate contains zero tx_start rows"
  let summary ← match summaries with
    | [s] => pure s
    | [] => throw "ECMP certificate missing summary row"
    | _ :: second :: _ => throw s!"line {second.line}: duplicate ECMP summary row"

  -- All dispatched rows (`tx_start`, `tx_complete`, `remote_arrival`) must lie strictly below
  -- a single common exclusive horizon `H`, and all `pending_event` rows must lie at or above `H`,
  -- which is equivalent to `maxDispatchedTimeNs < row.key.timeNs` for every pending row.
  let maxDispatchedTimeNs : Nat :=
    let m1 := txStarts.foldl (fun acc r => max acc r.key.timeNs) 0
    let m2 := txCompletes.foldl (fun acc r => max acc r.key.timeNs) m1
    remoteArrivals.foldl (fun acc r => max acc r.key.timeNs) m2

  let mut distCache : Std.HashMap Endpoint (Std.HashMap Endpoint Nat) := initDistCache
  let mut payloadMeta : Std.HashMap Nat (Nat × String × Nat) := {}
  let mut payloadNextHop : Std.HashMap Nat Nat := {}
  let mut payloadMaxHop : Std.HashMap Nat Nat := {}
  let mut payloadHopStartKey : Std.HashMap (Nat × Nat) DaysExecutor.EventKey := {}
  let mut txCompleteObs : Std.TreeMap DaysExecutor.EventKey TxCompleteObligation := {}
  let mut remoteArrivalObs : Std.TreeMap DaysExecutor.EventKey RemoteArrivalObligation := {}
  let mut prevStartKey : Option DaysExecutor.EventKey := none

  for row in txStarts do
    if let some prev := prevStartKey then
      require row.line (prev < row.key)
        s!"tx_start rows not in strictly increasing EventKey order at {row.key.timeNs} ns"
    prevStartKey := some row.key

    let some fRoute := flowRoutes.get? row.flow
      | throw s!"line {row.line}: tx_start references unrouted or unknown flow {row.flow}"
    let pktMeta := (row.flow, row.packetKind, row.sizeBytes)
    if let some prior := payloadMeta.get? row.payload then
      require row.line (prior = pktMeta)
        s!"payload {row.payload} changed flow, packet_kind, or size_bytes"
    else
      payloadMeta := payloadMeta.insert row.payload pktMeta

    let isData := isDataPacketKind row.packetKind
    let expectedPath := if isData then fRoute.forwardHops else fRoute.reverseHops
    let terminal : Endpoint := .host (if isData then fRoute.dstHost else fRoute.srcHost)

    let some link := fabric.linkById.get? row.egressLink
      | throw s!"line {row.line}: tx_start references unknown physical link {row.egressLink}"
    require row.line (link.sendingLp = row.senderLp)
      s!"tx_start link {row.egressLink} is owned by LP {link.sendingLp}, not sender_lp {row.senderLp}"
    let some targetEp := fabric.lpOwner.get? row.remoteTargetLp
      | throw s!"line {row.line}: tx_start remote_target_lp {row.remoteTargetLp} is unknown"
    require row.line (targetEp = link.dst)
      s!"tx_start remote_target_lp {row.remoteTargetLp} lives on {targetEp.label}, not link destination {link.dst.label}"

    -- Compute/fetch reverse shortest-path distances to `terminal` and verify strict decrease.
    let distMap : Std.HashMap Endpoint Nat ← match distCache.get? terminal with
      | some dm => pure dm
      | none =>
        let dm := computeReverseDistances fabric.revAdj terminal
        distCache := distCache.insert terminal dm
        pure dm
    let some dSrc := distMap.get? link.src
      | throw s!"line {row.line}: source {link.src.label} cannot reach {terminal.label}"
    let some dDst := distMap.get? link.dst
      | throw s!"line {row.line}: destination {link.dst.label} cannot reach {terminal.label}"
    require row.line (dSrc = dDst + 1)
      s!"non-shortest hop on link {row.egressLink} ({link.src.label} -> {link.dst.label}) toward {terminal.label} (dist {dSrc} -> {dDst})"
    if let .switch _ := link.dst then
      let some nextLink := fabric.switchLpEgress.get? row.remoteTargetLp
        | throw s!"line {row.line}: switch remote_target_lp {row.remoteTargetLp} has no egress link"
      let some dNext := distMap.get? nextLink.dst
        | throw s!"line {row.line}: successor {nextLink.dst.label} cannot reach {terminal.label}"
      require row.line (dDst = dNext + 1)
        s!"remote_target_lp {row.remoteTargetLp} forwards to non-shortest neighbor {nextLink.dst.label} toward {terminal.label} (dist {dDst} -> {dNext})"

    -- Exact hash-selected ECMP path check.
    let hopIdx := payloadNextHop.getD row.payload 0
    let some exp := expectedPath[hopIdx]?
      | throw s!"line {row.line}: payload {row.payload} exceeded expected ECMP path length {expectedPath.size}"
    require row.line
      (row.egressLink = exp.linkId && row.senderLp = exp.senderLp &&
        row.remoteTargetLp = exp.remoteTargetLp)
      s!"ECMP path mismatch for flow {row.flow} payload {row.payload} hop {hopIdx}: observed (link={row.egressLink}, sender={row.senderLp}, target={row.remoteTargetLp}), expected (link={exp.linkId}, sender={exp.senderLp}, target={exp.remoteTargetLp})"

    payloadNextHop := payloadNextHop.insert row.payload (hopIdx + 1)
    payloadMaxHop := payloadMaxHop.insert row.payload hopIdx
    payloadHopStartKey := payloadHopStartKey.insert (row.payload, hopIdx) row.key

    require row.line (row.txCompleteTimeNs > row.key.timeNs && row.remoteArrivalTimeNs ≥ row.txCompleteTimeNs)
      s!"expected positive serialization and nonnegative propagation for payload {row.payload}"
    require row.line (row.txCompleteSeq > row.key.originSeq) "tx_complete_seq must follow tx_start"
    require row.line (row.remoteArrivalSeq = row.txCompleteSeq + 1)
      s!"tx_start remote_arrival_seq {row.remoteArrivalSeq} != tx_complete_seq + 1 ({row.txCompleteSeq + 1})"

    let tcKey : DaysExecutor.EventKey :=
      { timeNs := row.txCompleteTimeNs, phase := 1, originNode := row.senderLp, originSeq := row.txCompleteSeq }
    let raKey : DaysExecutor.EventKey :=
      { timeNs := row.remoteArrivalTimeNs, phase := 0, originNode := row.senderLp, originSeq := row.remoteArrivalSeq }
    require row.line (!txCompleteObs.contains tcKey)
      s!"duplicate emitted TxComplete key for payload {row.payload}"
    require row.line (!remoteArrivalObs.contains raKey)
      s!"duplicate emitted RemoteArrival key for payload {row.payload}"
    txCompleteObs := txCompleteObs.insert tcKey
      { senderLp := row.senderLp, payload := row.payload, flow := row.flow,
        packetKind := row.packetKind, sizeBytes := row.sizeBytes }
    remoteArrivalObs := remoteArrivalObs.insert raKey
      { remoteTargetLp := row.remoteTargetLp, payload := row.payload, flow := row.flow,
        packetKind := row.packetKind, sizeBytes := row.sizeBytes,
        hopIdx, isFinalHop := hopIdx + 1 == expectedPath.size, isData }

  -- Join tx_complete rows.
  let mut prevTcKey : Option DaysExecutor.EventKey := none
  let mut consumedTc : Std.TreeSet DaysExecutor.EventKey := {}
  for row in txCompletes do
    if let some prev := prevTcKey then
      require row.line (prev < row.key) "tx_complete rows not in strictly increasing EventKey order"
    prevTcKey := some row.key
    let some ob := txCompleteObs.get? row.key
      | throw s!"line {row.line}: tx_complete for payload {row.payload} has no matching tx_start witness"
    require row.line (!consumedTc.contains row.key)
      s!"duplicate tx_complete for payload {row.payload}"
    require row.line
      (ob.senderLp = row.senderLp && ob.payload = row.payload && ob.flow = row.flow &&
        ob.packetKind = row.packetKind && ob.sizeBytes = row.sizeBytes)
      s!"tx_complete for payload {row.payload} disagrees with its tx_start witness"
    consumedTc := consumedTc.insert row.key

  -- Join remote_arrival rows.
  let mut prevRaKey : Option DaysExecutor.EventKey := none
  let mut consumedRa : Std.TreeSet DaysExecutor.EventKey := {}
  for row in remoteArrivals do
    if let some prev := prevRaKey then
      require row.line (prev < row.key) "remote_arrival rows not in strictly increasing EventKey order"
    prevRaKey := some row.key
    let some ob := remoteArrivalObs.get? row.key
      | throw s!"line {row.line}: remote_arrival for payload {row.payload} has no matching tx_start witness"
    require row.line (!consumedRa.contains row.key)
      s!"duplicate remote_arrival for payload {row.payload}"
    require row.line
      (ob.remoteTargetLp = row.remoteTargetLp && ob.payload = row.payload && ob.flow = row.flow &&
        ob.packetKind = row.packetKind && ob.sizeBytes = row.sizeBytes)
      s!"remote_arrival for payload {row.payload} disagrees with its tx_start witness"
    let maxHop := payloadMaxHop.getD row.payload 0
    if ob.isFinalHop then
      let expStatus := if row.packetKind == "roce_trimmed" then "trimmed" else if ob.isData then "delivered" else "feedback"
      require row.line (row.status = expStatus)
        s!"terminal remote_arrival for payload {row.payload} has status '{row.status}', expected '{expStatus}'"
      require row.line (maxHop = ob.hopIdx)
        s!"terminal payload {row.payload} continued past final hop"
    else
      require row.line (row.status = "admitted" || row.status = "dropped")
        s!"intermediate switch arrival for payload {row.payload} has invalid status '{row.status}'"
      if row.status = "dropped" then
        require row.line (maxHop = ob.hopIdx)
          s!"dropped payload {row.payload} continued past drop hop {ob.hopIdx}"
      else if let some nextKey := payloadHopStartKey.get? (row.payload, ob.hopIdx + 1) then
        require row.line (row.key < nextKey)
          s!"payload {row.payload} started hop {ob.hopIdx + 1} before arriving at hop {ob.hopIdx}"
    consumedRa := consumedRa.insert row.key

  -- Join pending_event boundary rows.
  let mut prevPendKey : Option DaysExecutor.EventKey := none
  for row in pendings do
    if let some prev := prevPendKey then
      require row.line (prev < row.key) "pending_event rows not in strictly increasing EventKey order"
    prevPendKey := some row.key
    require row.line (maxDispatchedTimeNs < row.key.timeNs)
      s!"pending_event at {row.key.timeNs} ns cannot precede or coincide with dispatched event at {maxDispatchedTimeNs} ns under a common exclusive horizon"
    if row.isTxComplete then
      let some ob := txCompleteObs.get? row.key
        | throw s!"line {row.line}: pending_tx_complete for payload {row.payload} has no matching tx_start"
      require row.line (!consumedTc.contains row.key)
        s!"pending_tx_complete for payload {row.payload} already completed"
      require row.line
        (ob.senderLp = row.targetLp && ob.payload = row.payload && ob.flow = row.flow &&
          ob.packetKind = row.packetKind && ob.sizeBytes = row.sizeBytes)
        s!"pending_tx_complete for payload {row.payload} disagrees with its tx_start"
      consumedTc := consumedTc.insert row.key
    else
      let some ob := remoteArrivalObs.get? row.key
        | throw s!"line {row.line}: pending_remote_arrival for payload {row.payload} has no matching tx_start"
      require row.line (!consumedRa.contains row.key)
        s!"pending_remote_arrival for payload {row.payload} already dispatched"
      require row.line
        (ob.remoteTargetLp = row.targetLp && ob.payload = row.payload && ob.flow = row.flow &&
          ob.packetKind = row.packetKind && ob.sizeBytes = row.sizeBytes)
        s!"pending_remote_arrival for payload {row.payload} disagrees with its tx_start"
      let maxHop := payloadMaxHop.getD row.payload 0
      require row.line (maxHop = ob.hopIdx)
        s!"payload {row.payload} continued past pending remote_arrival at hop {ob.hopIdx}"
      consumedRa := consumedRa.insert row.key

  -- Completeness against emitted obligations and Full RunResult departure count.
  if consumedTc.size != txCompleteObs.size then
    throw s!"unmatched emitted TxComplete obligations: matched {consumedTc.size}, emitted {txCompleteObs.size}"
  if consumedRa.size != remoteArrivalObs.size then
    throw s!"unmatched emitted RemoteArrival obligations: matched {consumedRa.size}, emitted {remoteArrivalObs.size}"
  if summary.totalDepartures != txCompletes.length then
    throw s!"line {summary.line}: summary total_departures ({summary.totalDepartures}) disagrees with tx_complete count ({txCompletes.length})"

end LeanGuard.Days.MechanismEventLog.EcmpLog
