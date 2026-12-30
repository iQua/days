# The ECN mark at departure

[MarkAtDeparture](../Queue/MarkAtDeparture.lean) specifies the two sampling
points and contains the worked cases. Time extracts the policy and the
switch steps. The [queue proofs](../Queue/ASSUMPTIONS.md) use the same
specification for arrival and the AQM checker.

## Results

- [Step](Step.lean) proves the refusal check for a missing ramp or link
  credits. On an admitted ramp, `arriving` tests capacity without setting
  CE. `leaving` equals `Ramp.leaving` and cannot drop an in-capacity
  packet. The outgoing mark is the OR of the prior mark and the decision.
- [Rows](Rows.lean) proves the extracted `observe_ramp` filter and the
  exact row it supplies to the vector. A veto has no policy answer.
  Under departure marking only a drop or cut has an arrival row. A cut
  records the original size and CE and reports a low-queue refusal.
- [Service](Service.lean) proves the actual draw closure uses the selected
  payload. On a successful `mark_leaving`, `service_refines` gives the
  boolean result and the descriptor sent on the wire. When the selected
  packet is present in the shipped store and `StoreInv` holds, `Stored`
  gives that descriptor to its resident entry, preserves the invariant
  and leaves every other entry unchanged. Full observation
  appends one row with the selected payload, actual size, remaining bytes,
  policy, action and both CE bits. Summary leaves the row vector unchanged.
  Given the discipline's selection and depth after removal, `serve_agrees`
  composes this result with `MarkPoint.serve`.

## Premises and limits

The caller supplies the queue and index lookups, an admitted policy
(`QueueProof.policy_spec`) and the correct remaining charge within capacity.
With trimming only the waiting data count toward it. Selection, debit,
the bypass for high traffic and the order of the surrounding calls belong
to the switch handler. This group does not establish that every run takes
those calls or that all rows are present. The TOML compiler, the requirement
for a selective pair and the GPU implementations are tested separately.

## Live witness and sensitivity

[The Scalar test](../../../tests/departure_witness.rs) uses strict priority
on the three-flow example. At 1,656 ns the wake token is 14 and the packet
in service is 16. The two remaining packets total 8,192 bytes, strictly
inside the ramp. [Witness](Witness.lean) checks the captured fields, proves
the two draws give opposite decisions and proves the shipped ramp marks 16.

See the [planted errors for marking at departure](../../mutate-departure.sh).
