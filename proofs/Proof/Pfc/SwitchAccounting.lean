import Proof.Pfc.SwitchRole

/-!
# Conservation at a priority-controlled queue

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§8.6.8 and 36.1.3, inhibits selection of new packets. Annex O
discusses reservation of waiting space.

## Differences from the standard

* Days charges bytes while a packet waits. An ingress has a separate
  budget per class. The ordinary queue counts all waiting packets,
  including those without an enabled monitor. XOFF and XON send
  edge-triggered assignments. There are no pause quanta or timers.
* A queue keeps one ready bit for all classes. A switch completion
  names the first eligible waiter in its ready child. Each local
  counter and event number has a 64-bit limit. A failing operation
  leaves earlier completed operations visible.

## Days sources

* days-gpu `evidence/P10c/pfc-design.md`, “F4 service semantics” and
  “Threshold and occupancy transitions”, defines waiting, admission
  vetoes and nonpreemptive service. `docs/content/docs/configuration/l2.mdx`,
  “Days PFC”, and `docs/content/docs/components/packet.mdx`, “Time and
  order”, specify the gate, selection and transmission.
* `DaysExecutor.Transition`, `PfcTrigger` and `OutOfBandChildValid`,
  specifies the packet and child order. `LeanGuard.Days.LinkReplay`
  and `TailDropLog` specify the before and after byte counts.
  Counter failure and the partial commit below describe the finite
  Days representation of the natural-number accounts.
-/

namespace PfcControl.SwitchRole

open DaysExecutor LeanGuard.Days.Semantics

/-- A policy answer may mark an admitted packet. A controller veto
adds to the drop count without invoking policy. In either case the
threshold record and request are those of the same admission. -/
structure Charge where
  kept : Bool
  mark : Bool
  ready : Bool
  token : Option PayloadId
  bytes : Nat
  dropped : Nat

def account (p : Port) (attached : Bool) (x : Traffic) (a : Threshold.Arrival)
    (bytes dropped : Nat) : Charge :=
  let token := arrival p attached x a
  ⟨admitted a, decide (a.policy = some .mark), p.ready || token.isSome, token,
    if admitted a then bytes + x.bytes else bytes,
    if admitted a then dropped else dropped + 1⟩

/-- The word limit applies to the updated quantity. A reservation made
by a successful admission precedes charging the total queue bytes. -/
def Charge.fits (a : Charge) : Prop :=
  a.bytes ≤ maxWord ∧ a.dropped ≤ maxWord

/-- The packet in service is absent from both accounts. -/
def depth (q : List Traffic) : Nat := (q.map Traffic.bytes).sum

/-- Spend an outstanding token before checking whether the transmitter
has become busy. A miss leaves the waiting queue unchanged. -/
def claim (p : Port) : Port := { p with ready := false }

/-- A completion must refer to the packet in service. A discipline that
tracks virtual time completes first. The counter advances only after
releasing the busy slot and reserving any eligible continuation. -/
def release (p : Port) : Port :=
  { p with busy := none, ready := p.ready || (completion p).isSome }

/-- With no time or targeting error, a short cursor publishes the longest
representable prefix. The clock times of the suffix are already checked. -/
def issued (parent : Event) (seq : Nat) (s : Suffix) : List Event :=
  (s.events parent seq).take (maxWord - seq)

end PfcControl.SwitchRole
