import Proof.RoceTick.Numbers

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/- Expose onTick's two local bindings individually so that the payment and the
   scheduling proofs can share exactly one intermediate state. -/
def debit (config : SenderConfig) (rateBps timeNs : Nat) (state : SenderState) :
    SenderState × Option Emission :=
  let total := config.totalBytes
  if state.nextPsn < total then
    let credited := state.creditQuanta + tickCredit config rateBps
    let psn := state.nextPsn
    let size := packetSize config psn
    let cost := packetCost size
    if cost ≤ credited then
      let retransmission := psn < state.bytesEmitted
      let outstandingBefore := state.sndUna < state.bytesEmitted
      let next := psn + size
      let fresh : SenderState :=
        { state with
          creditQuanta := credited - cost
          nextPsn := next
          bytesEmitted := if retransmission then state.bytesEmitted else next
          packetsEmitted := if retransmission then state.packetsEmitted else state.packetsEmitted + 1 }
      let deadline :=
        if config.rtoNs != 0 && !outstandingBefore then some (timeNs + config.rtoNs)
        else state.rtoDeadlineNs
      (withDeadline config fresh deadline,
        some { psn := psn, bytes := size, retransmission := retransmission })
    else
      ({ state with creditQuanta := credited }, none)
  else
    (state, none)

def finish (config : SenderConfig) (rateBps timeNs controllerDueNs : Nat) (withinStop : Bool)
    (sent : SenderState) (emission : Option Emission) : SenderResult :=
  let (scheduled, query, parkedStatus) :=
    if sent.nextPsn < config.totalBytes then
      let tick := timeNs + config.pacingIntervalNs
      if withinStop then
        let closePark :=
          emission.isSome &&
            windowBound config rateBps sent &&
            !(config.variableWindow && controllerDueNs ≤ tick) &&
            sent.rtoDeadlineNs != some tick
        if closePark then
          ({ sent with pacer := Pacer.parked, nextTickNs := none }, some tick, Status.blocked)
        else
          ({ sent with pacer := Pacer.armed, nextTickNs := some tick }, some tick, Status.blocked)
      else
        ({ sent with pacer := Pacer.stopped, nextTickNs := some tick }, some tick, Status.stopped)
    else
      ({ sent with pacer := Pacer.parked, nextTickNs := none }, none, Status.blocked)
  { state := settle config rateBps scheduled parkedStatus
    emission := emission
    stopQuery := query }

theorem factor (c : SenderConfig) (rate now due : Nat) (inside : Bool) (s : SenderState) :
    onTick c rate rate now due inside s =
      finish c rate now due inside (debit c rate now s).1 (debit c rate now s).2 := by
  rfl

theorem tick_pacer_overwritten (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (p : Pacer) (next : Option Nat) :
    onTick c rate rate now due inside {s with pacer := p, nextTickNs := next} =
      onTick c rate rate now due inside s := by
  rw [factor, factor]
  simp only [debit]
  split
  · split <;> rfl
  · rfl

end RoceTickProof
