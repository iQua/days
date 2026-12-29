import LeanGuard.Days.RoceSelective.Semantics

/-!
# The specification of selective recovery

The proofs about the Rust code and the checker of LeanGuard use the same definitions. They are in
`lean/LeanGuard/Days/RoceSelective/Semantics.lean`, with the sections of the UE specification. `SelectiveSpec` is a short name
for them.
-/

namespace SelectiveSpec

export LeanGuard.Days.RoceSelective (maxReorderPackets minAckSizeBytes maxU32 bitmapWords mem insertOrd eraseOrd unionOrd
  diffOrd filterGe rangeOrd closePrefixAux closePrefix encodeSackBits decodeSackBits Config totalPackets psnOfOrd sizeOfOrd
  frontierBytes ordOfFrontier validConfig validDataPacket sackAnchor SelectiveAck SelectiveNack legalAckAnchor ReceiverAction
  ReceiverState ReceiverResult initialReceiver isSortedNodup validReceiverState onData ActiveTimer SelectiveSenderState
  isComplete hasSendWork nextOrdinal freshWindowBound selectiveWindowBound need turnNs settle status validSenderState
  initialSender TimerChange onTick send onFrame timeoutNs exhaust applyAck applyNack liveTimeout applyTimeout onAck onNack onTimeout)

end SelectiveSpec
