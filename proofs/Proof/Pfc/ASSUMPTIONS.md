# Priority flow control

The [audited statements](group.toml) cover the PFC decisions and
effects of each role on **every admitted input** satisfying its premises,
including imported checkpoints. The specifications cite IEEE 802.1Qbb
and describe Days' edge-triggered XOFF and XON, independent controllers
and dedicated reverse lanes. Days has no pause quanta or expiry timers.
The [trust boundary](../../THREAT_MODEL.md) applies.

## Inputs shared by the roles

- A role sees the actual owner, event key, port, route and packet, flow
  and channel descriptors. A successful lookup returns the indicated
  entry. Priorities are below eight. Links have positive rates. Node,
  flow, packet and class indices refer to the indicated image and the
  current route position. The validator and dispatcher supply these
  bindings, including the separation of service packets and controls.
- The [extraction](../Time/roots) uses checked machine words. The
  specifications count in ℕ, including sums wider than the counters.
  Collection operations obey their contracts for lookup, ordered
  enumeration, mutation, length and capacity. Allocations succeed.
  Physical queue slices occur in order. Sorted sets contain each ID
  once. The caller supplies the actual record sink, next origin and
  child buffer with space to append. Checked protocol errors have the
  individual effect prefixes stated by the theorems.

## Admission and available work

- [Admission](Validated.lean) takes the ordered calls on all owned
  monitors, lanes and raw arrivals. The outer validator must enumerate
  them completely, including repeated events, and supply the real
  table reads, writes, slot keys and cached counts. The
  [registry](ForecastRegistry.lean) gives unique controllers and
  installed lanes. The [journal](ValidatedCheckpoint.lean) collects the
  imported assignments. [Headroom](ForecastAdmission.lean) uses the
  frame bound derived from the route and resident traffic.
  [The forecast](ForecastSource.lean) assumes the transport lookup returns
  the actual SACK mode and maximum reply length per flow (base TCP ACK plus
  up to 36 option bytes with SACK). For cumulative TCP its data limit is the
  extracted ledger scan. For SACK it is the lesser of SMSS and the remaining
  bytes from SND.UNA. A repair may cross an old segment boundary.
  For headroom the TCP reply premise accepts any byte count up to the
  bound, including lengths outside the five wire sizes. This proves
  coverage for a superset of the actual replies. Wire validation
  separately checks the exact base and option length.
- The ordinary image supplies both directional lists of consecutive
  crossings, current packet positions, source and receiver state,
  bounds on remaining transport work, and consistent service and
  pending-event counts. The [work pass](ForecastPass.lean) accounts
  for activity and totals by owner and channel. For a prefix of a run,
  every charged packet occurrence must be covered by that inventory.
  [Publication](SwitchCapacity.lean) uses the prior service, timer,
  elapsed-time and ordinary emission bounds, the initial payload IDs
  and the sequence of actual writes. [The issue bound](ForecastIssue.lean)
  then gives space in the clock and origin words and a fresh payload.
- *The events reserved for a host.* `reserve::controls` counts, for each host, exactly the control frames that the switches can still
  send to it and those on the way (`controls_exact`), and `reserve::host` adds this number to the events of the host (`host_counts`,
  [ValidatedHost.lean](ValidatedHost.lean)). At most so many frames reach the host in a run (`Reached.counted`,
  [HostControls.lean](HostControls.lean)), and each sends at most one event, so the reserve is enough for them (`host_reserved`,
  [HostBudget.lean](../Dispatch/OnSpec/HostBudget.lean)). The premise `Reached`
  says which frames the run delivers: over lanes that end at the host, those of the image each at most once, and on each lane at most as many new ones
  as its monitors can send. `left` says that the validator still counts a transmission of the host whenever its card would take
  somebody after such a frame. No theorem about a run uses `host_reserved`. If a reserve were too small, Scalar would not give a wrong
  result: each event gets its number from `ChildEmission::emit`, which ends the run with `OriginSequenceOverflow` when no number is left (read in
  `executor/src/scalar/switch.rs`).
- [Dependencies](Scope.lean) use all controlled link/class pairs, both
  declared directions of each flow and the remaining reverse suffix for
  generic feedback. Given complete route and packet iteration and the
  set and map contracts, [validation](ScopeValidation.lean) decides
  the finite acyclicity criterion. This is a static property of that
  graph. [Readiness](ReadyRefinement.lean) checks the idle service
  obligation for both queue slices and the actual controller sets.

## Checkpoint order

- For one active priority on one reverse lane the caller supplies the
  first event time, the last imported delivery, both port availability
  times, the controlled link at positive rate and the reverse lane delay.
  The class is below eight. The XOFF, depth and assertion come from
  the corresponding ingress fields. Every pending arrival for this
  monitor and priority is represented by its time and size, with
  multiplicity. No order of those arrivals is assumed.
- [The extracted window](InFlightRefinement.lean) accepts exactly when
  every possible first edge in the [specification](InFlight.lean)
  delivers at or after the imported prefix. The validation rule allows
  the entire line rate to serve this priority, so it can conservatively
  reject an external schedule.
- [The first edge](InFlightTrigger.lean) follows successful monitor
  updates from a valid monitor with no intervening request. Time cannot
  precede the first pending event. A drain requires a free controller.
  Each arrival must correspond to a distinct imported frame or to a
  transmission starting after the upstream port becomes free. Services
  on this link do not overlap. [The byte bound](InFlightOrder.lean)
  allows idle gaps and accounts for propagation and rounding.
- [The comparison](InFlightLink.lean) uses the same reverse link delay
  as the transmitter, a successful transmission, a prior command in
  that prefix, the same controller and event phase, and a fresh origin
  sequence. It covers equal-time deliveries. Subsequent commands use
  the [transmitter ordering theorem](ThresholdLink.lean).
- [The order result](ForecastOrder.lean) obtains the relevant
  activity and imported deadline from the sparse passes. The actual
  service and wire occurrences above remain execution premises.

## Port transitions

- [Reception](Reception.lean) takes matching controller sets, mask,
  resident queue and optional FIFO index. The
  [delivery join](ReceptionTransmission.lean) requires the dispatcher
  to deliver the exact sent descriptor and event. The receiving step
  commits the assignment and its record, the terminal disposition and the
  wake of a switch port. [Index maintenance](SwitchRestore.lean) uses the
  same storage view at the following call.
- [A frame at a host](ReceptionHost.lean) edits the controller sets of the
  host, and the call reports whether it released the class. Who sends then
  is the choice of the network card of the host. Its rule is in
  [Card/Spec.lean](../Card/Spec.lean), and [Dispatch](../Dispatch/ASSUMPTIONS.md)
  proves for a whole run that the shipped host follows it: a sender or a
  packet of a paused class is not taken, and the host asks its card
  when a frame releases a class.
- [Switch service](SwitchRole.lean) uses the actual queue-policy
  response, physical insertion or removal at the chosen position,
  scheduler choice among the eligible candidates, and ordinary link
  timing. The monitor requires `Threshold.Ordinary` of the policy
  response. A success is an enqueue, mark or drop. The queue proof
  and the live arrival witness discharge this premise. High service and
  cuts use a separate port mode, which cannot carry a PFC monitor.
  The switch determines the class, mask, ready opportunity,
  waiting bytes, threshold edges and child order. [Accounting](SwitchAccounting.lean)
  starts from the checked monitors and the same queue. Drops, busy
  service and late errors have distinct effects. WFQ tags pass through
  the policy interface. SP trace attribution and scheduler arithmetic
  belong to their respective rows.
  Hosts share the [service suffix](SwitchSuffix.lean) with switches.
  Success uses the event's target as the host, strictly later completion
  and delivery instants, and space for both children and their ordinals.

## Evidence and limits

[CI](../../check.sh) checks the premises on Scalar runs. The
[checkpoint](ValidatedWitness.lean), [order](InFlightWitness.lean),
[reception](ReceptionWitness.lean) and
[switch](SwitchWitness.lean) witnesses use unedited cuts. The order
test also checks two external schedules one nanosecond apart.
[Mutations](../../mutate-pfc.sh) change the live Rust decisions in
each of these areas and require the corresponding proofs to fail.

The outer validator's traversal, other protocols' invariants, dispatch,
the future-event list, channel transport and complete trace replay need
separate proofs. These local results imply neither global losslessness
nor progress. Device kernels receive identity tests.
