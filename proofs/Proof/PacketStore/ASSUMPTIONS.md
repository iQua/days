# Packet store and residency: assumption ledger

Row PS (packet-store residency) of the protocol coverage. **Status: Open.** The
residency steps and the association list are proved; the slab is not.

## What is proved

- `executor/src/packet_store.rs`, the association list `Assoc` (a small store's
  representation): `assoc_get`, `assoc_get_mut`, `assoc_insert` and `assoc_remove`
  give every result as the finite map `StoreSpec.Map` (the answers of the `BTreeMap`
  the store replaces), for every list of distinct payloads and every payload
  function the `Resident` trait returns. `position_loop_spec` covers the search.
- `executor/src/scalar/residency.rs`: `enter_refines`, `start_refines`,
  `finish_refines` and `terminal_refines` give every result of the shipped steps
  as `StoreSpec.enter`, `start`, `finish` and `drop` with the executor error the
  specification names, for **every** store meeting `StoreOps` (a finite map by
  payload whose `get_mut` write-back keeps the payload). `assoc_ops` shows the
  association list is such a store.

## Premises

- `StoreOps`: the store's view is a finite map by payload, its packets carry their
  own payloads, a write through `get_mut` stores a packet with the same payload,
  and an insert of a new payload needs the store's room. Every caller in
  `scalar.rs` and `scalar/switch.rs` passes `TransitionState::packets`.
- The association list's room for a new payload is one more `Vec` entry
  (`Usize.max`).
- `partitioned` is `TransitionState::local_node.is_some()` (reviewed wiring).

## Open

- **The shipped store.** `StoreOps` for `PacketStore<ResidentPacket>` (the
  `Store` impl in `residency.rs`): the slab behind the open-addressing index,
  the probe-run and backward-shift invariants, growth, the free list and the
  move from a small store to a slab. Until it is proved, the residency theorems
  apply to the shipped store only through this premise.
- **Every operation sequence.** The equality of the shipped store and the
  association list for every operation sequence from `new` follows from
  `StoreOps` for both and is not yet stated.
- **Q1b's sink contract.** `QueueRecord.SinkOps.resident` asks the write-back to
  store any packet even when the payload is absent. A store keyed by the packet's
  own payload meets it only for present payloads and payload-preserving writes,
  which is all `record::marked` does.
- `indexed_reader`, `into_sorted`, `set_source_time` and the checkpoint loads
  stay reviewed wiring; `into_sorted` also relies on `sort_unstable_by_key`.

## Vacuity and sensitivity

Not yet run for this row: no live witness and no mutation suite.
