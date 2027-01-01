import Proof.Pfc.Control

/-!
# The checkpoint service obligation for a PFC egress

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§8.6.8 and 36.1.3.2, inhibits transmission selection by priority.

## Differences from the standard

* Days uses edge-triggered XOFF/XON with no pause quanta or expiry timers.
  One assertion per controller persists until release.
* Service is non-preemptive. A saved idle port with no pending service
  opportunity can contain only paused packets.

See days-gpu `evidence/P10c/pfc-design.md`, “F4 service
semantics”, with the same gate on host links under
`evidence/P15/hostpfc-design.md` §3.1. The rule needs only existence of
an eligible packet, independently of the scheduler's choice.

This is one refusal condition. General admission separately rules out
pending TxReady events at a checkpoint
(`docs/content/docs/develop/validator.mdx`, “Saved states”, says why saved states are checked).
-/

namespace PfcControl.Ready

open LeanGuard.Days.Semantics

/-- A queued packet could start, but the port has no way to start it. -/
def uncovered (p : Port) : Prop :=
  p.busy = none ∧ p.ready = false ∧
    ∃ w ∈ p.waiting, Pfc.eligible p.mask w.priority = true

end PfcControl.Ready
