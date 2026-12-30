# Packet store and residency: assumption ledger

Row PS (packet-store residency) of the protocol coverage closes row Q1. The packet store and
the residency steps are proved for every state reachable from `PacketStore::new`.

## What is proved

- **The reference.** `packet_store::Assoc`, the association list a small store is, answers as
  the finite map `StoreSpec.Map` (the answers of the `BTreeMap` the store replaces):
  `assoc_get`, `assoc_get_mut`, `assoc_insert`, `assoc_remove`, for every list of distinct
  payloads and every `Resident::payload` that is a function. `assoc_ops`: it meets `StoreOps`.
- **The index.** `Index.lean`: the probe-run invariant on `2^k` buckets (`Index`), the lookup
  (`find_loop_spec`), the first empty bucket of a run (`place_loop_spec`, `place_spec`), the
  backward-shift deletion (`Shift`, `Shift.stay`, `Shift.move`, `Shift.finish`,
  `remove_loop_spec`, with the hole's test read as cyclic distances) and growth
  (`grow_loop_spec`, `grow_spec`, and `grow_full` for its refusal above `2^30` buckets),
  including the multiply-shift hash (`bucket_of_spec`) and the masked arithmetic
  (`masked_sub`).
- **The slab.** `Slab.lean`: `SlabInv` (the index, one occupied bucket per packet, full slots
  of the bucket's payload, distinct slots, and the free list as a chain of distinct vacant
  slots with `slots.length = len + chain length ≤ 2^30`) and `slab_get`, `slab_get_mut`,
  `slab_insert` (replacement, growth, slot reuse and push) and `slab_remove` (free-list push
  and backward shift) against `slabMap`. `slab_insert_room`: an insertion of an absent payload
  that returned had fewer than `2^30` packets before it.
- **The shipped store.** `Store.lean`: `StoreInv` holds of the new store, promotion at the
  seventeenth payload (`insert_loop_spec`) and release when a slab empties keep it, and the
  shipped `Store` impl meets `StoreOps` (`packet_store_ops`, `shipped_store_is_map`).
- **Every operation sequence.** `Sequence.lean`: `run_spec` and `shipped_eq_reference`: from
  `new` and from an empty association list, every sequence of lookups, payload-keeping
  updates, insertions and removals with fewer than `2^30` insertions gives the same answers,
  the map's.
- **The residency steps.** `executor/src/scalar/residency.rs`: `enter_refines`,
  `start_refines`, `finish_refines`, `terminal_refines` and `hand_over_refines` give every
  result as `StoreSpec.enter`, `start`, `finish`, `drop` and `handOver` with the executor error
  the specification names, for every store meeting `StoreOps`; `shipped_start`,
  `shipped_finish`, `shipped_terminal`, `shipped_hand_over` and `shipped_enter` are the
  transports to the shipped store. `finish_refines` projects the returned
  descriptor through `sent`. A nonzero saved size on a trimmed header
  identifies the upstream data still completing. `finish_descriptor`
  returns the data once, clears that size and leaves the shortened
  resident descriptor in place. `sent_plain` covers a zero saved size.
  [Trim](../Trim/Adapter.lean) proves the reconstruction for a positive
  data size below 2³² and an outstanding transmission.
- **The record sink's resident lookup.** `Sink.lean`: the shipped store's `get_mut` meets
  Q1b's `QueueRecord.ResidentAt` on every store meeting `StoreInv` (`shipped_resident`), so the
  CE write holds for a sink over the shipped store (`shipped_decided_marked`,
  `shipped_decided_missing`). The clause now constrains the write-back only for a present
  payload and a packet that keeps it, which is what `record::marked` writes.

## Premises

- A write through `get_mut` keeps the packet's payload. Residency,
  timestamp and CE updates preserve it. A cut can also replace the kind,
  shorten the size and save the prior size. The caller must associate
  the saved length with the correct outstanding completion.
- An insertion of a new payload needs a store of fewer than `2^30` packets (`Room`), in the
  theorems that say that a call returns; `shipped_eq_reference` counts insertions. The code has
  the same limit: `Slab::grow` refuses to double an index of more than `2^30` buckets, so a store
  never holds more than `2^30` packets (`SlabInv.cap`), slot numbers fit in 32 bits and the
  doubling fits in a 32-bit `usize`. For a call that returned the premise therefore holds
  (`store_insert_room`, `shipped_insert_room`, `shipped_enter_room`), and
  `shipped_insert_returned` and `shipped_enter_returned` do not have it. Replacing the packet of
  a present payload never needs room. The largest measured store (E6 UDP 60%) holds 1,667,684
  packets.
- `partitioned` is `TransitionState::local_node.is_some()` (reviewed wiring).

## Not covered

- `into_sorted_with` is proved (`store_sorted`, [Listed.lean](Listed.lean)) for each sort that
  returns the same packets in the order of their ids (`Orders`). That `sort_unstable_by_key` is
  such a sort is a contract. The checkpoint loads that insert resident packets stay reviewed.
- Which residency step each handler calls is outside this group. The theorems
  about [whole runs](../Dispatch/ASSUMPTIONS.md) of the Scalar engine cover it.
- `shippedSink` keeps the records other than the residents as Q1b's model does;
  `TransitionState`'s `Sink` impl reaches them through its fields (reviewed, as in Q1b).

## Vacuity and sensitivity

- `tests/packet_store_witness.rs` (ignored, run by `check.sh` from this group's manifest,
  pinned `PASS 1 residency drop at 46 resident packets`) cuts
  `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar just before and after the first switch
  drop whose instant changes the store only by that packet. `Witness.live_drop` builds the
  shipped store from `new` by entering the 46 packets resident before (a slab), applies the
  shipped `terminal` step to the dropped payload and shows the store then holds exactly the
  45 packets resident after the cut. The premises (payload-keeping writes, the
  insertion bound) hold for that run.
- `Witness.applies` instantiates `shipped_eq_reference` on a sequence with promotion,
  transmissions, a drop and removals that shift probe runs. The Rust model test
  `the_store_matches_the_ordered_map_under_churn` drives 200,000 operations against
  `BTreeMap` in the default `days-executor` suite.
- `proofs/mutate-store.sh` (shards `residency`, `assoc`, `slab`) edits the shipped Rust and
  requires the named theorem to fail.
