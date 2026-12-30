# Every rule of the source and where it is

Sources: **N** = NCCL v2.32.7-1 (`351f33fd087e0c4d0cfb99f1c61dc13da7996c28`), paths under `src/`, with `net_ib/` for `transport/net_ib/`; **M** = Meta, SIGCOMM 2024, with page. "D n" is difference n in the header of `Spec.lean`. Examples are in `Examples.lean`, by section.

## Constants and initial values

| Source | What it says | Ours |
| --- | --- | --- |
| N `include/device.h:26` | `NCCL_STEPS 8`: buffer steps of a connection | `Config.default` `Spec.lean:130`, D8 |
| N `include/coll_sizes.h:16-23, 107-109` | `NCCL_STEPS / 4` = 2 steps for each slice, for a ring all-reduce, all-gather and reduce-scatter with the Simple protocol | 4 slots, `Spec.lean:130`, D8 |
| N `include/coll_sizes.h:24-25, 107-109` | 1 step for each slice in a ring broadcast and in every tree: 8 slots of 512 KiB | keys `slots` and `chunk_bytes`, D8 |
| N `init.cc:1011`, `enqueue/enqueue.cc:2343` | 4 MiB buffer; `stepSize = buffSizes / NCCL_STEPS` = 512 KiB, two for each slice = 1 MiB | `chunkBytes`, `Spec.lean:130` |
| N `init.cc:1016`, `enqueue/enqueue.cc:1156` | point-to-point: 128 KiB chunks, one step each | keys, D8 |
| N `transport/net.cc:666, 1346, 1545` | `maxDepth = min(NCCL_STEPS, NCCL_SHARED_STEPS / nsubs)`, 16 shared steps | key `slots`, D8 |
| N `include/plugin/nccl_net.h:37`, `transport/net.cc:1325` | at most 32 requests in flight for a connection | `maxSlots` `Spec.lean:134` |
| N `transport/net_ib/common.h:279-286`, `include/plugin/net/net_v12.h:11` | `ncclIbSendFifo`: address 8, size 8, 8 keys of 4, nreqs 4, tag 4, idx 8 = 64 bytes | `ctsBytes`, `Spec.lean:130`, D11 |
| N `transport/net.cc:1337, 1534` | `posted = received = transmitted = done = 0` | `Receiver.init` `Spec.lean:226`, `Sender.init` `Spec.lean:288` |
| N `transport/net.cc:1334, 1531` | base of an operation is rounded up to the chunk: it moves the numbers of the buffers, not their count | not needed, D4 |
| N `transport/net_ib/connect.cc:57-64, 1335-1337` | `NCCL_IB_FIFO_TC`: class for control messages, AUTO = class of the data | `Config.priority` `Spec.lean:141`, D12 |
| M p. 9, p. 10 | "high priority queuing at switches for CTS packets"; the delay of these messages fell "from P90 of 43 us to 4 us" | key `cts_priority`, D12 |

## Messages, chunks, connections

| Source | What it says | Ours |
| --- | --- | --- |
| M p. 9 | "multiple channels for parallel transmission of chunked collective messages" | `Connection` `Spec.lean:157`, `chunks` `Spec.lean:151` |
| N `enqueue/enqueue.cc:2491-2496` | `nsteps = nstepsPerLoop · nLoops · chunkSteps`: all steps of the ring share one connection and one counter | `messages` `Spec.lean:172`, `total` `Spec.lean:181`; rounds: D2 |
| N `device/prims_simple.h:221`, `include/coll_sizes.h:129-133` | a slice is at most the rest of its chunk; aligned; empty ones are sent | `chunkSize` `Spec.lean:149`, D2 |
| N `enqueue/enqueue.cc:1218` | point-to-point: `nsteps = divUp(partEnd - partBeg, chunkDataSize)`: rounds up | `chunkCount` `Spec.lean:146` |
| N `proxy.cc:434-476, 768-783` | the next operation of a connection starts when the one before it is done | D4 |

## Receiver: when a CTS is posted

| Source | What it says | Ours |
| --- | --- | --- |
| N `transport/net.cc:1571-1575, 1590-1594` | registered buffer: "Wait until CUDA kernel has started before we access the user buffer directly" | event `enter` `Spec.lean:261`, D3 |
| N `transport/net.cc:1597-1600` | NCCL's own buffer: no such wait | D3 |
| N `transport/net.cc:1557` | `posted < nsteps` | `min count` in `Receiver.post` `Spec.lean:231` |
| N `transport/net.cc:1558-1560` | `posted >= done + maxDepth`: no slot, no receive | `consumed + slots`, `Spec.lean:231` |
| N `transport/net.cc:1622`, `net_ib/p2p.cc:563` | `irecv` posts the CTS in the same call | action `cts` `Spec.lean:197` |
| N `transport/net.cc:1634` | `posted += sliceSteps` | `Spec.lean:231` |
| N `transport/net.cc:1641, 1720, 1748` | posting comes before testing and freeing in a pass | ties only, `Task.order` `Spec.lean:412`, D5 |
| M p. 9 | "the receiver CPU proxy sends another CTS packet once the channel buffer is ready" | `Receiver.settle` `Spec.lean:243` |

## The CTS message

| Source | What it says | Ours |
| --- | --- | --- |
| N `net_ib/p2p.cc:393-457` | an RDMA write of `nreqs · 64` bytes into the sender's memory | `Task.cts`, `Task.bytes` `Spec.lean:401`, D11 |
| N `net_ib/common.h:525-530` | target memory is a fixed array of the sender: no permission is needed, so a CTS has no CTS | `needs (.cts i)` has no `granted`, `Spec.lean:380` |
| N `net_ib/p2p.h:22-33` | "CTS message is always posted the first QP on the device" | own flow, D10 |
| N `net_ib/p2p.cc:492, 558` | slot = id mod 256, `idx = fifoHead + 1`: the entry names its chunk | the number in `cts i` |
| N `net_ib/p2p.cc:548-559`; M p. 9 | carries address, keys, size and tag ("includes the size and memory information") | D11 |
| N `transport/net.cc:1546-1621`, `net_ib/common.h:185` | up to 8 receives in one CTS | D9 |
| N `net_ib/connect.cc:26-34` | reliable queue pair: timeout, 7 retries | D13; `granted` out of order, Examples 3 |

## Sender: when a chunk starts

| Source | What it says | Ours |
| --- | --- | --- |
| N `transport/net.cc:1358` | GPU gets a buffer if `posted < nsteps` and `posted < done + maxDepth` | `Sender.clear` `Spec.lean:292`, D7 |
| N `transport/net.cc:1381` | `transmitted < posted` and `transmitted < done + NCCL_STEPS` | `Sender.clear` `Spec.lean:292` |
| N `transport/net.cc:1385, 1391-1432` | the data of the oldest chunk not sent is there | `started < ready`, `Spec.lean:292` |
| N `net_ib/p2p.cc:291-298` | `slots[0].idx != idx`: return without a request | `started ∈ granted`, `Spec.lean:292` |
| N `transport/net.cc:1440-1442` | no request: the counters stay, the proxy tries again | event `cts` starts the chunk, `Spec.lean:321`, D5 |
| N `net_ib/p2p.cc:382-384` | the send is posted, `fifoHead++`: strictly in order | `Sender.start` `Spec.lean:299` |
| N `transport/net.cc:1449-1452` | `transmitted += sliceSteps`, then the next connection | `Sender.start`; order of ties, `Spec.lean:412` |
| N `net_ib/p2p.cc:301-305` | with several receives: wait for all their entries | D9 |
| N `net_ib/p2p.cc:310` | the size is cut to that of the receive | both sizes are equal, D11 |
| N `net_ib/p2p.cc:141-155, 163-260` | extra write under adaptive routing; split over queue pairs and devices | D15 |
| M p. 9 | "can only post an RDMA write request after receiving a clear-to-send (CTS) packet" | `Sender.clear`; `Sender.start_granted` `Spec.lean:568` |

## When a slot is free again

| Source | What it says | Ours |
| --- | --- | --- |
| N `transport/net.cc:1645-1661` | receives complete in order | `drain` `Spec.lean:206`; order at the receiver, `Receiver.consume` `Spec.lean:235` |
| N `transport/net.cc:1669-1712` | flush, if any | in `consume_ns`, D6 |
| N `transport/net.cc:1722-1742` | the GPU is told that the slice is there | no time, D5 |
| N `transport/net.cc:1757-1772`; M p. 9 | the GPU has copied it (`sendMem->head`): `done += sliceSteps` | event `copied` `Spec.lean:267`; without a time in `Receiver.consume` `Spec.lean:235` |
| N `device/prims_simple.h:104-122` | in a ring the GPU first waits for a free slot of its next send | D6 |
| N `transport/net.cc:1458-1476` | sender: the oldest send is complete, `done += sliceSteps`, buffer back to the GPU | event `acked` `Spec.lean:325` |
| M p. 9 | "CPU proxy threads on both sides recycle the channel buffer" | both ends, as above |
| N `transport/net.cc:1478, 1775` | the operation ends when `done == nsteps` | `Receiver.has` `Spec.lean:333`, `Sender.has` `Spec.lean:337`, D14 |

## Which messages

| Source | What it says | Ours |
| --- | --- | --- |
| N `proxy.cc:596-766` | every pattern whose peer is reached over the network has a proxy operation | all algorithms; `connections` `Spec.lean:167`, `admits` `Spec.lean:427` |
| N `transport/net.cc:1391-1420, 1602-1605` | LL and LL128 use the same slots with other sizes | D15 |

## Rules that only Days needs

| Rule | Ours |
| --- | --- |
| The same rule as short lists of predecessors | `needs` `Spec.lean:379`, `deliveryNeeds` `Spec.lean:388`, `completionNeeds` `Spec.lean:392`; why the last `slots` are enough: `through_enough` `Spec.lean:584` |
| Order at one instant at one host | `Task.order` `Spec.lean:412` |
| Refusals | `Config.valid` `Spec.lean:136`, `admits` `Spec.lean:427` |
| Never more than `slots` chunks promised and not consumed | `Receiver.step_valid` `Spec.lean:500` |
| Never more than `slots` chunks started and not acknowledged | `Sender.step_valid` `Spec.lean:544` |
