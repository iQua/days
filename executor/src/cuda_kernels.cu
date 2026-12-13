// CUDA translation of metal_kernels.metal for the production CUDA backend.
//
// Keep transition bodies, record layouts, reduction shapes, and integer operations aligned with
// the MSL source. The CUDA entry ABI is deliberately uniform so a complete attempt DAG can be
// captured once and replayed as a graph without host-side argument mutation. There are no atomics:
// one lane owns each LP and all cross-LP compaction/reductions have fixed deterministic shapes.
#include <stdint.h>

// P14 round 3: this file is compiled once per round module (`executor/build.rs`). Each module is
// complete (every shared kernel and the readback gather) and carries exactly one round kernel:
// `DAYS_ROUND_MODULE` 0 is the plain module (`days_round`), 1 the mechanisms module
// (`days_round_mechanisms`). P18 stage 2b: 2 is the partitioned module, loaded only by a run with
// more than one partition: the mechanisms round kernel, every shared kernel, and the partition
// kernels at the end of this file, with the partition plane as a thirtieth kernel argument.
#if !defined(DAYS_ROUND_MODULE) || \
    (DAYS_ROUND_MODULE != 0 && DAYS_ROUND_MODULE != 1 && DAYS_ROUND_MODULE != 2)
#error "compile cuda_kernels.cu with -DDAYS_ROUND_MODULE=0 (plain), 1 (mechanisms) or 2 (partitioned)"
#endif

using uint = uint32_t;
using ulong = uint64_t;

#define min(left, right) ((left) < (right) ? (left) : (right))
#define max(left, right) ((left) > (right) ? (left) : (right))

// The partitioned module's kernels take one more plane, the partition plane (P18 stage 2b).
#if DAYS_ROUND_MODULE == 2
#define DAYS_PARTITION_BUFFER , ulong *__restrict__ partition
#else
#define DAYS_PARTITION_BUFFER
#endif

// `CudaBuffers::new` owns one allocation per entry in this exact order, including one-word
// allocations for logically empty planes. Never bind one allocation at two entries: the complete
// attempt ABI relies on their pairwise disjointness.
#define DAYS_BUFFERS \
    ulong *__restrict__ control, const ulong *__restrict__ params, \
    ulong *__restrict__ node_state, ulong *__restrict__ generators, \
    const ulong *__restrict__ flows, const ulong *__restrict__ routes, \
    const ulong *__restrict__ links, ulong *__restrict__ fel_meta, \
    ulong *__restrict__ fel_records, ulong *__restrict__ queue_meta, \
    ulong *__restrict__ queue_records, ulong *__restrict__ in_service, \
    ulong *__restrict__ outbox, ulong *__restrict__ worklist, ulong *__restrict__ summary, \
    ulong *__restrict__ observed, ulong *__restrict__ departures, ulong *__restrict__ arrivals, \
    ulong *__restrict__ lp_state, ulong *__restrict__ remote_meta, \
    ulong *__restrict__ remote_staging, ulong *__restrict__ observation_meta, \
    const ulong *__restrict__ inbound_meta, const ulong *__restrict__ inbound_producers, \
    ulong *__restrict__ merge_cursors, ulong *__restrict__ stream_state, \
    ulong *__restrict__ stream_records, ulong *__restrict__ scheduler_state, \
    ulong *__restrict__ tcp_state DAYS_PARTITION_BUFFER

constexpr uint EVENT_WORDS = 14;
constexpr uint CHANNEL_EVENT_WORDS = 11;
constexpr uint SERVICE_EVENT_WORDS = 5;
constexpr uint GENERATOR_EVENT_WORDS = 10;
constexpr uint NODE_WORDS = 11;
constexpr uint GENERATOR_WORDS = 43;
constexpr uint FLOW_WORDS = 6;
constexpr uint LINK_WORDS = 4;
constexpr uint META_WORDS = 4;
constexpr uint QUEUE_META_WORDS = 5;
constexpr uint LP_STATE_WORDS = 7;
constexpr uint OBSERVATION_META_WORDS = 12;
constexpr uint INBOUND_META_WORDS = 2;
constexpr uint LP_STREAM_META_WORDS = 4;
constexpr uint OUTBOUND_META_WORDS = 2;
constexpr uint OUTBOUND_ENTRY_WORDS = 2;
constexpr uint CHANNEL_BATCH_WORDS = 4;
constexpr uint ACTIVE_STREAM_ENTRY_WORDS = 5;
constexpr uint TCP_RECEIVER_WORDS = 7;
// T20i ledger-ring metadata layout, mirrored word-for-word by `executor/src/tcp_ledger_ring.rs`:
//   +0 record-arena offset  +1 capacity  +2 count
//   +3 armed fallback-heap slot + 1 (T20g live-state contract)
//   +4 ring head            +5 occupancy high-water mark
constexpr uint TCP_LEDGER_META_WORDS = 6;
constexpr uint TCP_LEDGER_RECORD_WORDS = 5;
constexpr uint TCP_LEDGER_META_HEAD = 4;
constexpr uint TCP_LEDGER_META_HIGH_WATER = 5;
constexpr uint RATIONAL_WORDS = 10;
constexpr uint BIG_LIMBS = 10;
constexpr uint WIDE_LIMBS = 16;
constexpr uint PRODUCT_LIMBS = 20;
constexpr uint SCHEDULER_NODE_WORDS = 29;
constexpr uint SCHEDULER_CLASS_WORDS = 12;
constexpr ulong NONE = 0xfffffffffffffffful;

constexpr uint C_ERROR = 0;
constexpr uint C_ERROR_ARENA = 1;
constexpr uint C_ERROR_NODE = 2;
constexpr uint C_ERROR_CAPACITY = 3;
constexpr uint C_DONE = 4;
constexpr uint C_HORIZON_LO = 5;
constexpr uint C_HORIZON_HI = 6;
constexpr uint C_RUN_END_LO = 7;
constexpr uint C_RUN_END_HI = 8;
constexpr uint C_ROUNDS = 9;
constexpr uint C_TRANSITIONS = 10;
constexpr uint C_OUTBOX = 11;
constexpr uint C_OBSERVED = 12;
constexpr uint C_DEPARTURES = 13;
constexpr uint C_ARRIVALS = 14;
constexpr uint C_ACTIVE = 15;
constexpr uint C_FRONTIER = 16;
constexpr uint C_CONTINUATION = 17;
constexpr uint C_RELAUNCHES = 18;
constexpr uint C_ERROR_DEMAND = 19;

constexpr uint P_NODE_COUNT = 0;
constexpr uint P_FLOW_COUNT = 1;
constexpr uint P_LINK_COUNT = 2;
constexpr uint P_OUTBOX_CAPACITY = 3;
constexpr uint P_WORKLIST_CAPACITY = 4;
constexpr uint P_OBSERVED_CAPACITY = 5;
constexpr uint P_DEPARTURE_CAPACITY = 6;
constexpr uint P_ARRIVAL_CAPACITY = 7;
constexpr uint P_FULL_OBSERVATIONS = 8;
constexpr uint P_LOOKAHEAD = 9;
constexpr uint P_TRANSITION_CAPACITY = 10;
constexpr uint P_STOP_TIME = 11;
constexpr uint P_HAS_LOOKAHEAD = 12;
constexpr uint P_ROUND_CAPACITY = 13;
constexpr uint P_STREAMS_ENABLED = 14;
constexpr uint P_STREAM_COUNT = 15;
constexpr uint P_CHANNEL_COUNT = 16;
constexpr uint P_SERVICE_STREAM_BASE = 17;
constexpr uint P_GENERATOR_STREAM_BASE = 18;
constexpr uint P_LP_STREAM_META_OFFSET = 19;
constexpr uint P_LP_STREAM_IDS_OFFSET = 20;
constexpr uint P_LP_ACTIVE_IDS_OFFSET = 21;
constexpr uint P_OUTBOUND_META_OFFSET = 22;
constexpr uint P_OUTBOUND_ENTRIES_OFFSET = 23;
constexpr uint P_CHANNEL_BATCH_OFFSET = 24;
constexpr uint P_STAGING_CHANNEL_OFFSET = 25;
constexpr uint P_CHANNEL_HIGH_WATER_OFFSET = 26;
constexpr uint P_STREAM_ORDER_CHECKS = 27;
constexpr uint P_TCP_RECEIVER_OFFSET = 28;
constexpr uint P_TCP_LEDGER_META_OFFSET = 29;
// T21 fix 2. Word offset, inside `stream_state`, of the per-round FEL root cache: two words per
// LP, `{root time, validity}`. `days_horizon_sweep` evaluates `fel_root_time` once per node and
// writes it here; O1.4's reset/count and prepare/write passes each read it instead of re-running
// the query, which `evidence/P12/perround-upperbound.md` §1.5.2 measured at three full-width
// evaluations per round over a read set nothing between the call sites writes.
//
// The region is device scratch: written and consumed inside one attempt, never decoded by the
// readback (which reads only `stream_state`'s metadata prefix), never part of complete state.
constexpr uint P_ROUND_SCRATCH_OFFSET = 30;
// P14 Lane B T4: absolute offset of the PFC region in `scheduler_state`, or NONE when the image
// carries no PFC state. Layout in `executor/src/device_pfc.rs`.
constexpr uint P_PFC_OFFSET = 31;
// P15 lane R4: absolute offset of the RoCE receiver region in `tcp_state`, or NONE without queue-pair
// receivers. Layout in `executor/src/device_mechanism.rs`.
constexpr uint P_ROCE_OFFSET = 32;
// P16 G1: absolute offset of the stage region in `tcp_state`, or NONE without collective or compute
// stages. Layout in `executor/src/device_stage.rs`.
constexpr uint P_STAGE_OFFSET = 33;
// The partition planner places two ownership masks and their prefix counts per 64 flow IDs
// after the two hook slots and the endpoint counts. Events and error reports keep global IDs.
#if DAYS_ROUND_MODULE == 2
__device__ __forceinline__ ulong partition_flow_row(ulong flow, const ulong *params, uint side) {
    if (flow >= params[P_FLOW_COUNT]) {
        return NONE;
    }
    const ulong *block = params + 38 + (flow / 64) * 4 + side;
    ulong bit = 1ull << (flow % 64);
    ulong mask = block[0];
    return (mask & bit) ? block[1] + __popcll(mask & (bit - 1)) : NONE;
}
#define SOURCE_FLOW_ROW(flow, params) partition_flow_row(flow, params, 0)
#define TARGET_FLOW_ROW(flow, params) partition_flow_row(flow, params, 2)
#else
#define SOURCE_FLOW_ROW(flow, params) flow
#define TARGET_FLOW_ROW(flow, params) flow
#endif
// P16 H4 (test hooks only): the RESUME-scan counters. `CudaBuffers::new` appends one row of
// RESUME_SCAN_COUNT_WORDS words per LP to `scheduler_state`, after every production word, and its
// offset as params word 34: {RESUMEs scanned, queue pairs examined, parked-bitset words read}. A
// host LP adds only to its own row, so the counters need no atomics. Production builds compile
// `RECORD_RESUME_SCAN` to nothing.
#ifdef DAYS_RESUME_SCAN_COUNT
constexpr uint P_RESUME_SCAN_COUNT_OFFSET = 34;
constexpr uint RESUME_SCAN_COUNT_WORDS = 3;
#define RECORD_RESUME_SCAN(params, state, node, counter, amount) \
    ((state)[(params)[P_RESUME_SCAN_COUNT_OFFSET] + (node) * RESUME_SCAN_COUNT_WORDS + (counter)] += \
        (ulong)(amount))
#else
#define RECORD_RESUME_SCAN(params, state, node, counter, amount) ((void)0)
#endif
// P17 merge (test hooks only): the exchange-merge counters and active-set audit. `CudaBuffers::new`
// appends one row of MERGE_AUDIT_WORDS words per LP to `stream_state`, after every production word,
// then one word per flow holding the flow's source LP (the audit's generator-ownership table), and
// the region's offset as params word 35, after the RESUME-scan offset. Each merge thread adds only to
// its own LP's row, so the counters need no atomics. Production builds compile `RECORD_MERGE` to
// nothing and carry no audit.
#ifdef DAYS_MERGE_AUDIT
constexpr uint P_MERGE_AUDIT_OFFSET = 35;
constexpr uint MERGE_AUDIT_WORDS = 8;
constexpr uint MA_INVOCATIONS = 0;
constexpr uint MA_STREAMS_READ = 1;
constexpr uint MA_APPENDED = 2;
constexpr uint MA_MISMATCHES = 3;
constexpr uint MA_NONEMPTY_STREAMS = 4;
constexpr uint MA_STREAM_ENTRIES = 5;
// P18 ring writes: the visibility audit (`days_exchange_merge`).
constexpr uint MA_VISIBILITY_CHECKS = 6;
constexpr uint MA_VISIBILITY_MISMATCHES = 7;
#define RECORD_MERGE(params, state, node, counter, amount) \
    ((state)[(params)[P_MERGE_AUDIT_OFFSET] + (node) * MERGE_AUDIT_WORDS + (counter)] += \
        (ulong)(amount))
// P18 ring writes: after the LP rows and the flow-source table, one row of VISIBILITY_WORDS words
// per channel, `{FNV-1a over the words its producer wrote this round, its consumer's pops this
// round}`. `days_round_reset` restarts both, the producer folds each record it writes, the
// consumer counts its pops, and `days_exchange_merge` checks them before it publishes. Each word
// has one writer in each kernel, so no atomics.
constexpr uint VISIBILITY_WORDS = 2;
constexpr ulong VISIBILITY_FNV_BASIS = 0xcbf29ce484222325ul;
constexpr ulong VISIBILITY_FNV_PRIME = 0x100000001b3ul;
#define VISIBILITY_ROW(params, channel) \
    ((params)[P_MERGE_AUDIT_OFFSET] + (params)[P_NODE_COUNT] * MERGE_AUDIT_WORDS + \
        (params)[P_FLOW_COUNT] + (channel) * VISIBILITY_WORDS)
#define RECORD_CHANNEL_POP(params, state, stream) \
    do { \
        if ((stream) < (params)[P_SERVICE_STREAM_BASE]) { \
            (state)[VISIBILITY_ROW(params, stream) + 1] += 1; \
        } \
    } while (0)
#else
#define RECORD_MERGE(params, state, node, counter, amount) ((void)0)
#define RECORD_CHANNEL_POP(params, state, stream) ((void)0)
#endif
// P16 G1: one stage row per flow, then the successor array (`executor/src/device_stage.rs`).
constexpr uint STAGE_ROW_WORDS = 5;
constexpr uint SR_FLAGS = 0;
constexpr uint SR_INBOUND_RECEIVED = 1;
constexpr uint SR_INBOUND_REQUIRED = 2;
constexpr uint SR_LOCAL_SUCCESSORS = 3;
constexpr uint SR_INBOUND_SUCCESSORS = 4;
constexpr ulong SR_LOCAL_COMPLETE = 1;
constexpr ulong SR_INBOUND_COMPLETE = 2;
constexpr ulong SR_HAS_LOCAL = 16;
constexpr ulong SR_HAS_INBOUND = 32;
constexpr ulong SR_IS_STAGE = 64;
// P16 H1: joins. A local join counts its predecessors in flags bits 32..47 (complete) and 48..63
// (required); an inbound join sums its predecessors' advances, each predecessor of one keeping
// its last credited frontier in the word before its inbound list; a flow whose completion was
// credited to its local successors carries SR_LOCAL_CREDITED.
constexpr ulong SR_LOCAL_JOIN = 128;
constexpr ulong SR_INBOUND_JOIN = 256;
constexpr ulong SR_LOCAL_CREDITED = 512;
constexpr ulong SR_INBOUND_CREDIT = 1024;
constexpr ulong SR_JOIN_ONE = 1ul << 32;
constexpr uint PFC_ROW_HEADER_WORDS = 5;
constexpr uint PFC_INGRESS_WORDS = 43;
constexpr uint PI_LINK = 0;
constexpr uint PI_TARGET = 1;
constexpr uint PI_DELAY = 2;
constexpr uint PI_CAPACITY = 3;
constexpr uint PI_XOFF = 11;
constexpr uint PI_XON = 19;
constexpr uint PI_OCCUPANCY = 27;
constexpr uint PI_ASSERTED = 35;
constexpr ulong PFC_FRAME_BYTES = 64;
constexpr uint ROUND_SCRATCH_CACHE_WORDS = 2;

// T21 fix 1 — the re-gridded control sweeps. `evidence/P12/aterm-fixes.md` §3.4.
//
// Every phase that swept Θ(nodes + channels) from a grid of ONE block is now a full-grid `_sweep`
// dispatch that publishes one partial per block into the tail of the round scratch region, plus a
// width-1 combine dispatch that reduces those partials and performs the phase's control writes.
// The barrier between the two is the DISPATCH BOUNDARY — nothing here synchronizes across blocks
// inside a dispatch, and there are no atomics, no `volatile` and no fences.
//
// The width is a fixed constant rather than a function of the plan, so the combine knows how many
// partials to read without being told and every slot is rewritten by its own block on every
// dispatch. A slot is therefore never read stale, which is the whole reason this shape is sound
// where the first attempt's in-dispatch combine was not.
constexpr ulong CONTROL_SWEEP_BLOCKS = 128;
constexpr ulong ROUND_SCRATCH_PARTIAL_WORDS = 8;

constexpr uint N_KIND = 0;
constexpr uint N_EGRESS = 1;
constexpr uint N_SEMANTIC_QUEUE_CAPACITY = 2;
constexpr uint N_READY_PENDING = 3;
constexpr uint N_SERVICE_VALID = 4;
constexpr uint N_NEXT_ORIGIN = 5;
constexpr uint N_NEXT_PAYLOAD = 6;
constexpr uint N_COUNTER_0 = 7;
constexpr uint N_COUNTER_1 = 8;
constexpr uint N_COUNTER_2 = 9;

constexpr uint S_KIND = 0;
constexpr uint S_CLASS_COUNT = 1;
constexpr uint S_CLASS_OFFSET = 2;
constexpr uint S_QUEUE_TAG_OFFSET = 3;
constexpr uint S_LAST_UPDATED = 4;
constexpr uint S_VIRTUAL_TIME = 5;
constexpr uint S_IN_SERVICE_TAG = 15;
constexpr uint S_AQM_KIND = 25;
constexpr uint S_AQM_RECORD = 26;
constexpr uint S_AQM_CAPACITY = 27;
constexpr uint S_AQM_KMIN = 28;
constexpr uint AQM_RECORD_KMAX = 0;
constexpr uint AQM_RECORD_PMAX_NUMERATOR = 1;
constexpr uint AQM_RECORD_SPAN = 2;
constexpr uint AQM_RECORD_QUEUE_KEY = 3;

constexpr uint SC_VALUE = 0;
constexpr uint SC_ACTIVE = 1;
constexpr uint SC_FINISH = 2;

constexpr uint E_TIME = 0;
constexpr uint E_PHASE = 1;
constexpr uint E_ORIGIN = 2;
constexpr uint E_SEQUENCE = 3;
constexpr uint E_TARGET = 4;
constexpr uint E_KIND = 5;
constexpr uint E_PAYLOAD = 6;
constexpr uint PK_ID = 7;
constexpr uint PK_FLOW = 8;
constexpr uint PK_SIZE = 9;
constexpr uint PK_KIND = 10;
constexpr uint PK_META_0 = 11;
constexpr uint PK_META_1 = 12;
constexpr uint PK_META_2 = 13;
constexpr ulong PK_ECN_FLAG = 1ul << 63;
constexpr ulong PK_KIND_MASK = ~PK_ECN_FLAG;

constexpr ulong HOST = 0;
constexpr ulong SWITCH = 1;
constexpr ulong PACKET_ARRIVAL = 0;
constexpr ulong TX_READY = 1;
constexpr ulong TX_COMPLETE = 2;
constexpr ulong REMOTE_ARRIVAL = 3;
constexpr ulong RETRANSMISSION_TIMEOUT = 4;
constexpr ulong PACING_TIMER = 5;
constexpr ulong DATA_PACKET = 0;
constexpr ulong FEEDBACK_PACKET = 1;
constexpr ulong TCP_DATA_PACKET = 2;
constexpr ulong TCP_ACK_PACKET = 3;
constexpr ulong PFC_PACKET = 4;
constexpr ulong DCQCN_CNP_PACKET = 5;
constexpr ulong ROCE_DATA_PACKET = 7;
constexpr ulong ROCE_ACK_PACKET = 8;
constexpr ulong ROCE_NACK_PACKET = 9;
constexpr ulong ROCE_PACING_TIMER_PACKET = 10;
// P16 H2: a stage notify, a same-server message (delay-only NVLink): the sender's timer token, then
// an out-of-band frame on its host pair's lane carrying the whole chunk.
constexpr ulong STAGE_NOTIFY_PACKET = 11;
constexpr ulong SCHED_FIFO = 0;
constexpr ulong SCHED_SP = 1;
constexpr ulong SCHED_WFQ = 2;
constexpr ulong SCHED_DRR = 3;
constexpr ulong SCHED_WRR = 4;
constexpr ulong AQM_TAILDROP = 0;
constexpr ulong AQM_ECN = 1;

// Generator row ABI. Common words 0..10 and kind tag 11 are shared with the scalar image;
// TCP owns words 12..30 and the controller tag/state at 31..42.
constexpr uint G_VALID = 0;
constexpr uint G_OWNER = 1;
constexpr uint G_PACKETS = 2;
constexpr uint G_BYTES = 3;
constexpr uint G_STATUS = 4;
constexpr uint G_DEPARTURE = 5;
constexpr uint G_PAYLOAD = 6;
constexpr uint G_FEEDBACK = 8;
constexpr uint G_OUTSTANDING = 9;
constexpr uint G_UNACKNOWLEDGED = 10;
constexpr uint G_KIND = 11;
constexpr uint G_TCP_TOTAL = 12;
constexpr uint G_TCP_MSS = 13;
constexpr uint G_TCP_ACK_SIZE = 14;
constexpr uint G_TCP_NEXT = 15;
constexpr uint G_TCP_HIGHEST_ACK = 16;
constexpr uint G_TCP_FLIGHT = 17;
constexpr uint G_TCP_DUP_ACKS = 18;
constexpr uint G_TCP_RECOVERY_HIGH = 19;
constexpr uint G_TCP_LAST_ATTEMPT = 20;
constexpr uint G_TCP_TIMER_GENERATION = 21;
constexpr uint G_TCP_TIMER_ACTIVE = 22;
constexpr uint G_TCP_TIMER_ATTEMPT = 23;
constexpr uint G_TCP_TIMER_SEQUENCE = 24;
constexpr uint G_TCP_TIMER_DEADLINE = 25;
constexpr uint G_TCP_TIMER_STORED_GENERATION = 26;
constexpr uint G_TCP_TIMER_RTO = 27;
constexpr uint G_TCP_SRTT = 28;
constexpr uint G_TCP_RTTVAR = 29;
constexpr uint G_TCP_RTO = 30;
constexpr uint G_CONTROL = 31;
constexpr uint G_RATE_FIRST = 12;
constexpr uint G_RATE_INTERVAL = 13;
constexpr uint G_RATE_PACKET_SIZE = 14;
constexpr uint G_RATE_TOTAL = 15;
constexpr uint G_RATE_NUMERATOR = 16;
constexpr uint G_RATE_DENOMINATOR = 17;
constexpr uint G_RATE_CREDIT_LOW = 18;
constexpr uint G_RATE_CREDIT_HIGH = 19;
// DCQCN generator row (kind 3): words 12..19 keep the Rate layout above; the reaction-point
// controller (`executor/src/dcqcn.rs`) follows. Configuration words are immutable image data the
// transitions read; the initial rate and CNP size are not needed on device and stay host-side.
constexpr ulong GENERATOR_KIND_DCQCN = 3;
// The Mellanox-form DCQCN controller (P16), words 20..=35 of a DCQCN or RoCE generator row, as
// `device_mechanism.rs` encodes them: configuration in 20..=28 (the fast-recovery count in the low
// 32 bits of 28, the target clamp in bit 32), state in 29..=35 (the stage in the low 32 bits of 35,
// then `armed`, `alpha_pending`, `decrease_pending` and `increase_armed` from bit 32).
constexpr uint G_DCQCN_MIN_RATE = 20;
constexpr uint G_DCQCN_MAX_RATE = 21;
constexpr uint G_DCQCN_ADDITIVE_RATE = 22;
constexpr uint G_DCQCN_HYPER_RATE = 23;
constexpr uint G_DCQCN_G = 24;
constexpr uint G_DCQCN_ALPHA_INTERVAL = 25;
constexpr uint G_DCQCN_DECREASE_INTERVAL = 26;
constexpr uint G_DCQCN_INCREASE_INTERVAL = 27;
constexpr uint G_DCQCN_STEPS_CLAMP = 28;
constexpr uint G_DCQCN_ALPHA = 29;
constexpr uint G_DCQCN_CURRENT_RATE = 30;
constexpr uint G_DCQCN_TARGET_RATE = 31;
constexpr uint G_DCQCN_NEXT_ALPHA = 32;
constexpr uint G_DCQCN_NEXT_DECREASE = 33;
constexpr uint G_DCQCN_NEXT_INCREASE = 34;
constexpr uint G_DCQCN_STATE = 35;
constexpr ulong DCQCN_CLAMP_BIT = 1ul << 32;
constexpr ulong DCQCN_ARMED_BIT = 1ul << 32;
constexpr ulong DCQCN_ALPHA_PENDING_BIT = 1ul << 33;
constexpr ulong DCQCN_DECREASE_PENDING_BIT = 1ul << 34;
constexpr ulong DCQCN_INCREASE_ARMED_BIT = 1ul << 35;
constexpr ulong DCQCN_STAGE_MASK = 0xfffffffful;
constexpr ulong DCQCN_ALPHA_ONE = 1ul << 63;
// The pacing credit scale (quanta per bit and second), shared with the RoCE pacer.
constexpr ulong DCQCN_SCALE = 1000000000ul;
// A DCQCN flow's notification-point state lives in that flow's per-flow receiver row of
// `tcp_state` (the row TCP uses for its cumulative-ACK receiver). Validation makes a flow's
// receiver either TCP or DCQCN, so the row is free, and DCQCN adds no words to any plane. Words
// 4..6 stay zero: they are the TCP receive-range metadata the readback compaction reads.
//   +0 marker: 2 = no CNP sent yet, 3 = +1 holds the last CNP time
//   +1 last CNP time  +2 CNP interval  +3 CNP size
constexpr ulong DCQCN_RECEIVER_NO_CNP = 2;
constexpr ulong DCQCN_RECEIVER_LAST_CNP = 3;
constexpr uint DR_LAST_CNP = 1;
constexpr uint DR_CNP_INTERVAL = 2;
constexpr uint DR_CNP_SIZE = 3;
// P15 lane R4: RoCE queue pairs (`evidence/P15/device-design.md` §1). A queue-pair generator row
// (kind 4) shares DCQCN's pacer words 12..15 and 18..19 and its controller words 20..39, so the
// controller helpers run on it unchanged; word 6 (`G_PAYLOAD`) is the stable pacing token.
//   16 next PSN  17 cumulative acknowledgment  36 window bytes  37 variable window
//   38 window-parked  40 pacer armed  41 timeout deadline  42 timeout
// The flow's receiver row holds marker 4 and, at +1, the absolute `tcp_state` offset of its
// record in the RoCE region; words 2..6 stay zero (the readback compaction reads 4..6).
constexpr ulong GENERATOR_KIND_ROCE = 4;
// P16 G1: a compute stage is a Constant generator (kind 0) whose interval word is its duration
// (the validator pins `interval_ns == duration_ns != 0`).
constexpr ulong GENERATOR_KIND_CONSTANT = 0;
constexpr uint G_COMPUTE_DURATION = 13;
// P16 H2: a stage notify's constant generator holds its lane latency in the first-departure word
// and its chunk in the packet-size word; `G_COMPUTE_DURATION` is its lead.
constexpr uint G_NOTIFY_LANE = 12;
constexpr uint G_NOTIFY_BYTES = 14;
constexpr uint G_ROCE_NEXT_PSN = 16;
constexpr uint G_ROCE_SND_UNA = 17;
constexpr uint G_ROCE_WINDOW = 36;
constexpr uint G_ROCE_VARIABLE_WINDOW = 37;
constexpr uint G_ROCE_WINDOW_PARKED = 38;
// P17 lane nocc: 0 under DCQCN, 1 without congestion control (`RoceCongestionControl`).
constexpr uint G_ROCE_CONGESTION_CONTROL = 39;
constexpr uint G_ROCE_PACER_ARMED = 40;
constexpr uint G_ROCE_RTO_DEADLINE = 41;
constexpr uint G_ROCE_RTO = 42;
constexpr ulong ROCE_RECEIVER_MARKER = 4;
constexpr uint RR_TOTAL = 0;
constexpr uint RR_ACK_EVERY = 1;
constexpr uint RR_ACK_SIZE = 2;
constexpr uint RR_NACK_INTERVAL = 3;
constexpr uint RR_DUPLICATE_ACK = 4;
constexpr uint RR_EXPECTED = 5;
constexpr uint RR_SINCE_ACK = 6;
constexpr uint RR_NACK_PSN = 7;
constexpr uint RR_NACK_TIME = 8;
constexpr uint RR_FLAGS = 9;
constexpr ulong RR_FLAG_LAST_NACK = 1;
constexpr ulong ROCE_ACTION_ACK = 0;
constexpr ulong ROCE_ACTION_DUPLICATE_ACK = 1;
constexpr ulong ROCE_ACTION_NACK = 2;
constexpr ulong ROCE_ACTION_NACK_SUPPRESSED = 3;
constexpr ulong ROCE_ACTION_NONE = 4;

constexpr uint CTL_KIND = 0;
constexpr uint CTL_MSS = 1;
constexpr uint CTL_CWND = 2;
constexpr uint CTL_SSTHRESH = 3;
constexpr uint CTL_PHASE = 4;
constexpr uint CTL_DUP_ACKS = 5;
constexpr uint CTL_RECOVERY_HIGH = 6;
constexpr uint CTL_EXTRA_0 = 7;
constexpr uint CTL_W_LAST_MAX = 8;
constexpr uint CTL_EPOCH = 9;
constexpr uint CTL_SRTT = 10;
constexpr uint CTL_K = 11;

constexpr ulong TCP_SLOW_START = 0;
constexpr ulong TCP_CONGESTION_AVOIDANCE = 1;
constexpr ulong TCP_FAST_RECOVERY = 2;
constexpr ulong CUBIC_SCALE = 1000000000ul;
constexpr ulong CUBIC_MAX_WINDOW = 2000000000000000ul;
constexpr ulong TCP_MIN_RTO = 1000000000ul;
constexpr ulong TCP_MAX_RTO = 60000000000ul;
constexpr ulong TCP_RTO_GRANULARITY = 1000000ul;

constexpr ulong ERROR_CAPACITY = 1;
constexpr ulong ERROR_TRANSITION_CAPACITY = 2;
constexpr ulong ERROR_SEMANTIC = 3;
constexpr ulong ERROR_WFQ_ARITHMETIC = 100;
constexpr ulong ARENA_FEL = 1;
constexpr ulong ARENA_QUEUE = 2;
constexpr ulong ARENA_OUTBOX = 3;
constexpr ulong ARENA_WORKLIST = 4;
constexpr ulong ARENA_OBSERVED = 5;
constexpr ulong ARENA_DEPARTURES = 6;
constexpr ulong ARENA_ARRIVALS = 7;
constexpr ulong ARENA_CHANNEL_INBOX = 8;
constexpr ulong ARENA_SERVICE_STREAM = 9;
constexpr ulong ARENA_GENERATOR_STREAM = 10;
constexpr ulong ARENA_TCP_RECEIVER = 11;
constexpr ulong ARENA_TCP_SEGMENT_LEDGER = 12;
constexpr ulong ARENA_REMOTE_STAGING = 13;

#if DAYS_ROUND_MODULE == 2
// P18 stage 2b: the partitioned module's control words and partition-plane layout (see the
// partition kernels at the end of this file).
constexpr uint C_PART_ARMED = 20;
constexpr uint C_PART_IMPORT_MIN = 21;
constexpr uint C_PART_IMPORT_VALID = 22;
constexpr uint C_PART_LOCAL_MIN = 23;
constexpr uint C_PART_LOCAL_VALID = 24;
constexpr uint C_PART_TRANSITIONS = 25;
#ifdef DAYS_MERGE_AUDIT
constexpr uint C_PART_EXPORT_VISITS = 26;
constexpr uint C_PART_IMPORT_VISITS = 27;
constexpr uint C_PART_COPY_VISITS = 28;
constexpr uint C_PART_EXPORT_WORDS = 29;
#else
constexpr uint C_PART_EXPORT_WORDS = 26;
#endif

// The partition plane's header (`executor/src/cuda/partitioned.rs` writes it).
constexpr uint PP_ME = 0;
constexpr uint PP_IMPORT_TABLE_OFFSET = 1;
constexpr uint PP_EXPORT_DEST_COUNT = 2;
constexpr uint PP_EXPORT_DEST_OFFSET = 3;
// The owned LPs, ascending: the partitioned module's per-LP kernels sweep only them.
constexpr uint PP_OWNED_COUNT = 4;
constexpr uint PP_OWNED_OFFSET = 5;
// One export destination: {target partition, channel list offset, channel count, frame offset,
// bitmap word offset in remote_meta}.
constexpr uint PP_EXPORT_DEST_WORDS = 5;
constexpr uint IMPORT_ROW_WORDS = 3;
constexpr ulong PP_IMPORT_OVERFLOW = 1ul << 63;
constexpr ulong FRAME_HEADER_WORDS = 8;
constexpr ulong FRAME_VERSION = 1;

// A shadow ring whose head or count is not 0 at export.
constexpr ulong ERROR_SHADOW_RING = ERROR_SEMANTIC + 110;
#endif

// The LPs a per-LP kernel sweeps: every LP, or (P18 stage 2b) in the partitioned module only the
// partition's owned LPs, ascending. A foreign LP has no stream list, FEL or queue there, so it has
// nothing to sweep; the indirection makes each sweep's work follow the partition's size.
#if DAYS_ROUND_MODULE == 2
#define OWNED_LP_COUNT (partition[PP_OWNED_COUNT])
#define OWNED_LP(index) (partition[partition[PP_OWNED_OFFSET] + (index)])
#else
#define OWNED_LP_COUNT (params[P_NODE_COUNT])
#define OWNED_LP(index) (index)
#endif

constexpr uint L_FINISHED = 0;
constexpr uint L_TRANSITIONS = 1;
constexpr uint L_ERROR = 2;
constexpr uint L_ERROR_ARENA = 3;
constexpr uint L_ERROR_NODE = 4;
constexpr uint L_ERROR_CAPACITY = 5;
constexpr uint L_ERROR_DEMAND = 6;
// Tagged success/error storage: while L_ERROR is zero this word is the cumulative continuation
// count. A capacity error overwrites it with its arena and terminates the discarded attempt.
constexpr uint L_SAME_TIME_CONTINUATIONS = L_ERROR_ARENA;

__device__ __forceinline__ bool key_less(const ulong *left, const ulong *right) {
    if (left[E_TIME] != right[E_TIME]) {
        return left[E_TIME] < right[E_TIME];
    }
    if (left[E_PHASE] != right[E_PHASE]) {
        return left[E_PHASE] < right[E_PHASE];
    }
    if (left[E_ORIGIN] != right[E_ORIGIN]) {
        return left[E_ORIGIN] < right[E_ORIGIN];
    }
    return left[E_SEQUENCE] < right[E_SEQUENCE];
}

__device__ __forceinline__ bool stored_key_less(
    const ulong *records,
    ulong left_slot,
    ulong right_slot
) {
    ulong left = left_slot * EVENT_WORDS;
    ulong right = right_slot * EVENT_WORDS;
    if (records[left + E_TIME] != records[right + E_TIME]) {
        return records[left + E_TIME] < records[right + E_TIME];
    }
    if (records[left + E_PHASE] != records[right + E_PHASE]) {
        return records[left + E_PHASE] < records[right + E_PHASE];
    }
    if (records[left + E_ORIGIN] != records[right + E_ORIGIN]) {
        return records[left + E_ORIGIN] < records[right + E_ORIGIN];
    }
    return records[left + E_SEQUENCE] < records[right + E_SEQUENCE];
}

__device__ __forceinline__ bool stored_cross_key_less(
    const ulong *left_records,
    ulong left_slot,
    const ulong *right_records,
    ulong right_slot
) {
    ulong left = left_slot * EVENT_WORDS;
    ulong right = right_slot * EVENT_WORDS;
    if (left_records[left + E_TIME] != right_records[right + E_TIME]) {
        return left_records[left + E_TIME] < right_records[right + E_TIME];
    }
    if (left_records[left + E_PHASE] != right_records[right + E_PHASE]) {
        return left_records[left + E_PHASE] < right_records[right + E_PHASE];
    }
    if (left_records[left + E_ORIGIN] != right_records[right + E_ORIGIN]) {
        return left_records[left + E_ORIGIN] < right_records[right + E_ORIGIN];
    }
    return left_records[left + E_SEQUENCE] < right_records[right + E_SEQUENCE];
}

__device__ __forceinline__ bool stored_thread_key_less(
    const ulong *left_records,
    ulong left_slot,
    const ulong *right
) {
    ulong left = left_slot * EVENT_WORDS;
    if (left_records[left + E_TIME] != right[E_TIME]) {
        return left_records[left + E_TIME] < right[E_TIME];
    }
    if (left_records[left + E_PHASE] != right[E_PHASE]) {
        return left_records[left + E_PHASE] < right[E_PHASE];
    }
    if (left_records[left + E_ORIGIN] != right[E_ORIGIN]) {
        return left_records[left + E_ORIGIN] < right[E_ORIGIN];
    }
    return left_records[left + E_SEQUENCE] < right[E_SEQUENCE];
}

__device__ __forceinline__ void copy_thread_to_device(
    const ulong *source,
    ulong *target,
    ulong slot
) {
    ulong offset = slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        target[offset + word] = source[word];
    }
}

__device__ __forceinline__ void copy_device_to_thread(
    const ulong *source,
    ulong slot,
    ulong *target
) {
    ulong offset = slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        target[word] = source[offset + word];
    }
}

__device__ __forceinline__ void copy_device_record(
    const ulong *source,
    ulong source_slot,
    ulong *target,
    ulong target_slot
) {
    ulong source_offset = source_slot * EVENT_WORDS;
    ulong target_offset = target_slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        target[target_offset + word] = source[source_offset + word];
    }
}

// Stream-record offsets are word offsets. Capacities, heads, and counts remain record counts.
// Every compact record retains the canonical four-word key verbatim at words 0..3.
__device__ __forceinline__ uint stream_record_words(ulong stream, const ulong *params) {
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        return CHANNEL_EVENT_WORDS;
    }
    if (stream < params[P_GENERATOR_STREAM_BASE]) {
        return SERVICE_EVENT_WORDS;
    }
    return GENERATOR_EVENT_WORDS;
}

// Keep global stream IDs in active lists and events. Only the generator metadata suffix
// is dense by source ownership. Channel and service stream metadata use their stream ID.
#if DAYS_ROUND_MODULE == 2
__device__ __forceinline__ ulong stream_meta_row(ulong stream, const ulong *params) {
    ulong base = params[P_GENERATOR_STREAM_BASE];
    return stream < base ? stream : base + SOURCE_FLOW_ROW(stream - base, params);
}
#define STREAM_META_ROW(stream, params) stream_meta_row(stream, params)
#define LOGICAL_STREAM_COUNT(params) ((params)[P_GENERATOR_STREAM_BASE] + (params)[P_FLOW_COUNT])
#else
#define STREAM_META_ROW(stream, params) stream
#define LOGICAL_STREAM_COUNT(params) params[P_STREAM_COUNT]
#endif

__device__ __forceinline__ ulong stream_record_offset(
    ulong stream,
    ulong physical,
    const ulong *params,
    const ulong *stream_state
) {
    return stream_state[STREAM_META_ROW(stream, params) * META_WORDS] +
        physical * ulong(stream_record_words(stream, params));
}

__device__ __forceinline__ void encode_stream_record(
    const ulong *record,
    ulong stream,
    const ulong *params,
    ulong *encoded
) {
    for (uint word = 0; word < 4; ++word) {
        encoded[word] = record[word];
    }
    encoded[4] = record[E_PAYLOAD];
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        encoded[5] = record[PK_FLOW];
        encoded[6] = record[PK_SIZE];
        encoded[7] = record[PK_KIND];
        encoded[8] = record[PK_META_0];
        encoded[9] = record[PK_META_1];
        encoded[10] = record[PK_META_2];
    } else if (stream >= params[P_GENERATOR_STREAM_BASE]) {
        encoded[5] = record[PK_SIZE];
        encoded[6] = record[PK_KIND];
        encoded[7] = record[PK_META_0];
        encoded[8] = record[PK_META_1];
        encoded[9] = record[PK_META_2];
    }
}

__device__ __forceinline__ void decode_stream_record(
    const ulong *encoded,
    ulong stream,
    ulong node,
    const ulong *params,
    ulong *record
) {
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        record[word] = 0;
    }
    for (uint word = 0; word < 4; ++word) {
        record[word] = encoded[word];
    }
    record[E_TARGET] = node;
    record[E_PAYLOAD] = encoded[4];
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        record[E_KIND] = REMOTE_ARRIVAL;
        record[PK_ID] = encoded[4];
        record[PK_FLOW] = encoded[5];
        record[PK_SIZE] = encoded[6];
        record[PK_KIND] = encoded[7];
        record[PK_META_0] = encoded[8];
        record[PK_META_1] = encoded[9];
        record[PK_META_2] = encoded[10];
    } else if (stream < params[P_GENERATOR_STREAM_BASE]) {
        record[E_KIND] = record[E_PHASE] == 2
            ? TX_READY
            : TX_COMPLETE;
    } else {
        record[E_KIND] = PACKET_ARRIVAL;
        record[PK_ID] = encoded[4];
        record[PK_FLOW] = stream - params[P_GENERATOR_STREAM_BASE];
        record[PK_SIZE] = encoded[5];
        record[PK_KIND] = encoded[6];
        record[PK_META_0] = encoded[7];
        record[PK_META_1] = encoded[8];
        record[PK_META_2] = encoded[9];
    }
}

// The 11-word channel record, `[time, phase, origin, sequence, payload, flow, size, kind, meta0,
// meta1, meta2]`: target and event kind are implicit in the channel. This is the record a producer
// writes into its consumer's ring (P18 ring writes) and the unit of a future cross-partition frame
// (`days-gpu/evidence/P17/partition/design.md` §2.3.2); `encode_stream_record`'s channel branch
// and `decode_stream_record` agree with it word for word.
__device__ __forceinline__ void encode_channel_record(const ulong *record, ulong *encoded) {
    for (uint word = 0; word < 4; ++word) {
        encoded[word] = record[word];
    }
    encoded[4] = record[E_PAYLOAD];
    encoded[5] = record[PK_FLOW];
    encoded[6] = record[PK_SIZE];
    encoded[7] = record[PK_KIND];
    encoded[8] = record[PK_META_0];
    encoded[9] = record[PK_META_1];
    encoded[10] = record[PK_META_2];
}

__device__ __forceinline__ void swap_records(ulong *records, ulong left_slot, ulong right_slot) {
    ulong left = left_slot * EVENT_WORDS;
    ulong right = right_slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        ulong value = records[left + word];
        records[left + word] = records[right + word];
        records[right + word] = value;
    }
}

__device__ __forceinline__ ulong saturating_add_ulong(ulong left, ulong right) {
    return right > NONE - left ? NONE : left + right;
}

__device__ __forceinline__ void set_capacity_error(
    ulong *error,
    ulong arena,
    ulong node,
    ulong capacity,
    ulong demand
) {
    if (error[L_ERROR] == 0) {
        error[L_ERROR] = ERROR_CAPACITY;
        error[L_ERROR_ARENA] = arena;
        error[L_ERROR_NODE] = node;
        error[L_ERROR_CAPACITY] = capacity;
        error[L_ERROR_DEMAND] = demand;
    }
}

__device__ __forceinline__ void set_semantic_error(ulong *error, ulong code, ulong node) {
    if (error[L_ERROR] == 0) {
        error[L_ERROR] = ERROR_SEMANTIC + code;
        error[L_ERROR_NODE] = node;
    }
}

__device__ __forceinline__ void set_wfq_arithmetic_error(ulong *error, ulong node) {
    if (error[L_ERROR] == 0) {
        error[L_ERROR] = ERROR_WFQ_ARITHMETIC;
        error[L_ERROR_NODE] = node;
    }
}

// T20g item 2 live-state contract.
//
// `pending_events` denotes LIVE events, so a superseded retransmission timeout is removed from the
// fallback heap at the transition that supersedes it. Interior removal needs the record's position,
// which the per-flow TCP ledger metadata word +3 carries as `absolute record slot + 1`; zero means
// the flow owns no heap record. Every heap movement below repairs that word, and the repair is
// conditioned on the moved record already being the flow's recorded owner, so legacy-import residue
// carrying the same flow can never steal ownership.
__device__ __forceinline__ ulong tcp_timer_slot_word(ulong flow, const ulong *params) {
    return params[P_TCP_LEDGER_META_OFFSET] + SOURCE_FLOW_ROW(flow, params) * TCP_LEDGER_META_WORDS + 3;
}

__device__ __forceinline__ ulong heap_timer_owner(
    const ulong *params,
    const ulong *tcp_state,
    const ulong *records,
    ulong slot
) {
    ulong record = slot * EVENT_WORDS;
    if (records[record + E_KIND] != RETRANSMISSION_TIMEOUT) {
        return NONE;
    }
    ulong flow = records[record + PK_FLOW];
    if (flow >= params[P_FLOW_COUNT]) {
        return NONE;
    }
    if (tcp_state[tcp_timer_slot_word(flow, params)] != slot + 1) {
        return NONE;
    }
    return flow;
}

__device__ __forceinline__ void heap_swap(
    const ulong *params,
    ulong *tcp_state,
    ulong *records,
    ulong left_slot,
    ulong right_slot
) {
    ulong left_owner = heap_timer_owner(params, tcp_state, records, left_slot);
    ulong right_owner = heap_timer_owner(params, tcp_state, records, right_slot);
    swap_records(records, left_slot, right_slot);
    if (left_owner != NONE) {
        tcp_state[tcp_timer_slot_word(left_owner, params)] = right_slot + 1;
    }
    if (right_owner != NONE) {
        tcp_state[tcp_timer_slot_word(right_owner, params)] = left_slot + 1;
    }
}

__device__ __forceinline__ void heap_move(
    const ulong *params,
    ulong *tcp_state,
    ulong *records,
    ulong source_slot,
    ulong target_slot
) {
    ulong owner = heap_timer_owner(params, tcp_state, records, source_slot);
    copy_device_record(records, source_slot, records, target_slot);
    if (owner != NONE) {
        tcp_state[tcp_timer_slot_word(owner, params)] = target_slot + 1;
    }
}

__device__ __forceinline__ bool heap_push(
    ulong node,
    const ulong *record,
    ulong *error,
    const ulong *params,
    ulong *meta,
    ulong *records,
    ulong *tcp_state
) {
    ulong base = node * META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong count = meta[base + 3];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_FEL, node, capacity, count + 1);
        return false;
    }
    ulong child = count;
    // Firing and eager disarm both clear the old slot before an arm.
    bool arming_timer =
        record[E_KIND] == RETRANSMISSION_TIMEOUT && record[PK_FLOW] < params[P_FLOW_COUNT];
    ulong slot_word = 0;
    if (arming_timer) {
        slot_word = tcp_timer_slot_word(record[PK_FLOW], params);
        if (tcp_state[slot_word] != 0) {
            set_semantic_error(error, 61, node);
            return false;
        }
    }
    copy_thread_to_device(record, records, offset + child);
    meta[base + 3] = count + 1;
    if (arming_timer) {
        // Only an LP with imported timeout residue at or beyond this deadline can have
        // an earlier matching key. Its linear heap stores that bound in the unused head.
        ulong owner = offset + child;
        if (record[E_TIME] <= meta[base + 2]) {
            for (ulong slot = offset; slot < offset + count; ++slot) {
                ulong pos = slot * EVENT_WORDS;
                if (records[pos + E_KIND] == RETRANSMISSION_TIMEOUT &&
                    records[pos + E_TIME] == record[E_TIME] &&
                    records[pos + E_PAYLOAD] == record[E_PAYLOAD] &&
                    stored_key_less(records, slot, owner)) {
                    owner = slot;
                }
            }
            // An unowned import had no flow at load. Give it the armed flow before
            // heap_swap repairs ownership, leaving the later event as residue.
            records[owner * EVENT_WORDS + PK_FLOW] = record[PK_FLOW];
        }
        tcp_state[slot_word] = owner + 1;
    }
    while (child != 0) {
        ulong parent = (child - 1) / 2;
        if (!stored_key_less(records, offset + child, offset + parent)) {
            break;
        }
        heap_swap(params, tcp_state, records, offset + child, offset + parent);
        child = parent;
    }
    return true;
}

__device__ __forceinline__ bool heap_pop(
    ulong node,
    const ulong *params,
    ulong *meta,
    ulong *records,
    ulong *tcp_state,
    ulong *record,
    ulong &timer_owner
) {
    ulong base = node * META_WORDS;
    ulong offset = meta[base];
    ulong count = meta[base + 3];
    timer_owner = NONE;
    if (count == 0) {
        return false;
    }
    // Ownership is resolved before the restructure: sifting can move a different live timer into
    // the vacated root, and the caller must classify the record it actually received.
    timer_owner = heap_timer_owner(params, tcp_state, records, offset);
    if (timer_owner != NONE) {
        tcp_state[tcp_timer_slot_word(timer_owner, params)] = 0;
    }
    copy_device_to_thread(records, offset, record);
    count -= 1;
    meta[base + 3] = count;
    if (count == 0) {
        return true;
    }
    heap_move(params, tcp_state, records, offset + count, offset);
    ulong parent = 0;
    while (true) {
        ulong left = parent * 2 + 1;
        if (left >= count) {
            break;
        }
        ulong right = left + 1;
        ulong child = left;
        if (right < count && stored_key_less(records, offset + right, offset + left)) {
            child = right;
        }
        if (!stored_key_less(records, offset + child, offset + parent)) {
            break;
        }
        heap_swap(params, tcp_state, records, offset + child, offset + parent);
        parent = child;
    }
    return true;
}

__device__ __forceinline__ bool heap_root_time(
    ulong node,
    const ulong *meta,
    const ulong *records,
    ulong &time
) {
    ulong base = node * META_WORDS;
    if (meta[base + 3] == 0) {
        return false;
    }
    time = records[meta[base] * EVENT_WORDS + E_TIME];
    return true;
}

__device__ __forceinline__ ulong stream_arena(ulong stream, const ulong *params) {
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        return ARENA_CHANNEL_INBOX;
    }
    if (stream < params[P_GENERATOR_STREAM_BASE]) {
        return ARENA_SERVICE_STREAM;
    }
    return ARENA_GENERATOR_STREAM;
}

__device__ __forceinline__ void active_update_stream_key(
    ulong node,
    ulong active_index,
    ulong stream,
    ulong physical,
    const ulong *params,
    ulong *stream_state,
    const ulong *stream_records
) {
    ulong meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong entry =
        stream_state[meta + 2] +
        active_index * ACTIVE_STREAM_ENTRY_WORDS;
    ulong record = stream_record_offset(stream, physical, params, stream_state);
    for (uint word = 0; word < 4; ++word) {
        stream_state[entry + 1 + word] = stream_records[record + word];
    }
}

__device__ __forceinline__ bool active_add(
    ulong node,
    ulong stream,
    const ulong *record,
    const ulong *params,
    ulong *error,
    ulong *stream_state
) {
    ulong meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong offset = stream_state[meta + 2];
    ulong count = stream_state[meta + 3];
    ulong capacity = stream_state[meta + 1] + 1;
    if (count >= capacity) {
        set_semantic_error(error, 38, node);
        return false;
    }
    ulong entry = offset + count * ACTIVE_STREAM_ENTRY_WORDS;
    stream_state[entry] = stream;
    for (uint word = 0; word < 4; ++word) {
        stream_state[entry + 1 + word] = record[word];
    }
    stream_state[meta + 3] = count + 1;
    return true;
}

__device__ __forceinline__ void active_update_key(
    ulong node,
    ulong active_index,
    const ulong *params,
    ulong *stream_state,
    const ulong *records,
    ulong slot
) {
    ulong meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong entry =
        stream_state[meta + 2] +
        active_index * ACTIVE_STREAM_ENTRY_WORDS;
    ulong record = slot * EVENT_WORDS;
    for (uint word = 0; word < 4; ++word) {
        stream_state[entry + 1 + word] = records[record + word];
    }
}

__device__ __forceinline__ ulong active_find(
    ulong node,
    ulong stream,
    const ulong *params,
    const ulong *stream_state
) {
    ulong meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong offset = stream_state[meta + 2];
    ulong count = stream_state[meta + 3];
    for (ulong index = 0; index < count; ++index) {
        if (stream_state[offset + index * ACTIVE_STREAM_ENTRY_WORDS] == stream) {
            return index;
        }
    }
    return NONE;
}

__device__ __forceinline__ bool active_refresh_source(
    ulong node,
    ulong stream,
    const ulong *params,
    ulong *error,
    ulong *stream_state,
    const ulong *records,
    ulong slot
) {
    ulong index = active_find(node, stream, params, stream_state);
    if (index == NONE) {
        set_semantic_error(error, 43, node);
        return false;
    }
    active_update_key(
        node,
        index,
        params,
        stream_state,
        records,
        slot
    );
    return true;
}

__device__ __forceinline__ void active_remove(
    ulong node,
    ulong active_index,
    const ulong *params,
    ulong *stream_state
) {
    ulong meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong offset = stream_state[meta + 2];
    ulong count = stream_state[meta + 3];
    if (active_index + 1 < count) {
        ulong target = offset + active_index * ACTIVE_STREAM_ENTRY_WORDS;
        ulong source = offset + (count - 1) * ACTIVE_STREAM_ENTRY_WORDS;
        for (uint word = 0; word < ACTIVE_STREAM_ENTRY_WORDS; ++word) {
            stream_state[target + word] = stream_state[source + word];
        }
    }
    stream_state[meta + 3] = count - 1;
}

// Removes one flow's live retransmission-timeout record from `node`'s fallback heap.
//
// The per-flow slot word makes this O(log n): validate the identity at the recorded slot, fill the
// hole with the last record, and repair in whichever direction the fill violates. Semantic code 61
// reports a slot that does not carry the flow's armed timer, which the live-state contract forbids.
__device__ __forceinline__ bool heap_remove_timer(
    ulong node,
    ulong flow,
    ulong attempt,
    ulong deadline,
    ulong *error,
    const ulong *params,
    ulong *meta,
    ulong *records,
    ulong *stream_state,
    ulong *tcp_state
) {
    ulong slot_word = tcp_timer_slot_word(flow, params);
    ulong stored = tcp_state[slot_word];
    ulong base = node * META_WORDS;
    ulong offset = meta[base];
    ulong count = meta[base + 3];
    if (stored == 0 || stored - 1 < offset || stored - 1 >= offset + count) {
        set_semantic_error(error, 61, node);
        return false;
    }
    ulong slot = stored - 1;
    ulong record = slot * EVENT_WORDS;
    if (records[record + E_KIND] != RETRANSMISSION_TIMEOUT ||
        records[record + E_TARGET] != node ||
        records[record + PK_FLOW] != flow ||
        records[record + E_PAYLOAD] != attempt ||
        records[record + E_TIME] != deadline) {
        set_semantic_error(error, 61, node);
        return false;
    }
    tcp_state[slot_word] = 0;
    ulong index = slot - offset;
    ulong last = count - 1;
    count = last;
    meta[base + 3] = count;
    if (index != last) {
        heap_move(params, tcp_state, records, offset + last, offset + index);
        ulong child = index;
        while (child != 0) {
            ulong parent = (child - 1) / 2;
            if (!stored_key_less(records, offset + child, offset + parent)) {
                break;
            }
            heap_swap(params, tcp_state, records, offset + child, offset + parent);
            child = parent;
        }
        if (child == index) {
            ulong parent = index;
            while (true) {
                ulong left = parent * 2 + 1;
                if (left >= count) {
                    break;
                }
                ulong right = left + 1;
                ulong pick = left;
                if (right < count &&
                    stored_key_less(records, offset + right, offset + left)) {
                    pick = right;
                }
                if (!stored_key_less(records, offset + pick, offset + parent)) {
                    break;
                }
                heap_swap(params, tcp_state, records, offset + pick, offset + parent);
                parent = pick;
            }
        }
    }
    if (params[P_STREAMS_ENABLED] == 0) {
        return true;
    }
    if (count == 0) {
        ulong active_index = active_find(node, NONE, params, stream_state);
        if (active_index == NONE) {
            set_semantic_error(error, 43, node);
            return false;
        }
        active_remove(node, active_index, params, stream_state);
        return true;
    }
    return active_refresh_source(
        node,
        NONE,
        params,
        error,
        stream_state,
        records,
        offset
    );
}

__device__ __forceinline__ bool stream_push(
    ulong node,
    ulong stream,
    const ulong *record,
    bool activate,
    const ulong *params,
    ulong *error,
    ulong *stream_state,
    ulong *stream_records
) {
    ulong base = STREAM_META_ROW(stream, params) * META_WORDS;
    ulong offset = stream_state[base];
    ulong capacity = stream_state[base + 1];
    ulong head = stream_state[base + 2];
    ulong count = stream_state[base + 3];
    if (count >= capacity) {
        set_capacity_error(
            error,
            stream_arena(stream, params),
            node,
            capacity,
            count + 1
        );
        return false;
    }
    if (params[P_STREAM_ORDER_CHECKS] != 0 && count != 0) {
        ulong tail = (head + count - 1) % max(capacity, 1ul);
        ulong tail_word = offset + tail * ulong(stream_record_words(stream, params));
        if (!key_less(stream_records + tail_word, record)) {
            set_semantic_error(error, 39, node);
            return false;
        }
    }
    ulong physical = (head + count) % max(capacity, 1ul);
    encode_stream_record(
        record,
        stream,
        params,
        stream_records + offset + physical * ulong(stream_record_words(stream, params))
    );
    stream_state[base + 3] = count + 1;
    return count != 0 || !activate ||
        active_add(node, stream, record, params, error, stream_state);
}

__device__ __forceinline__ bool fallback_push(
    ulong node,
    const ulong *record,
    const ulong *params,
    ulong *error,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *stream_state,
    ulong *tcp_state
) {
    bool was_empty = fel_meta[node * META_WORDS + 3] == 0;
    if (!heap_push(node, record, error, params, fel_meta, fel_records, tcp_state)) {
        return false;
    }
    if (params[P_STREAMS_ENABLED] == 0) {
        return true;
    }
    if (was_empty) {
        return active_add(
            node,
            NONE,
            record,
            params,
            error,
            stream_state
        );
    }
    return active_refresh_source(
        node,
        NONE,
        params,
        error,
        stream_state,
        fel_records,
        fel_meta[node * META_WORDS]
    );
}

__device__ __forceinline__ bool classified_push(
    ulong node,
    const ulong *record,
    const ulong *params,
    ulong *error,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    if (params[P_STREAMS_ENABLED] == 0) {
        return heap_push(node, record, error, params, fel_meta, fel_records, tcp_state);
    }
    ulong kind = record[E_KIND];
    if (kind == PACKET_ARRIVAL && record[PK_FLOW] < params[P_FLOW_COUNT]) {
        return stream_push(
            node,
            params[P_GENERATOR_STREAM_BASE] + record[PK_FLOW],
            record,
            true,
            params,
            error,
            stream_state,
            stream_records
        );
    }
    if (kind == TX_READY || kind == TX_COMPLETE) {
        return stream_push(
            node,
            params[P_SERVICE_STREAM_BASE] + node,
            record,
            true,
            params,
            error,
            stream_state,
            stream_records
        );
    }
    return fallback_push(
        node,
        record,
        params,
        error,
        fel_meta,
        fel_records,
        stream_state,
        tcp_state
    );
}

__device__ __forceinline__ bool active_key_less(
    const ulong *stream_state,
    ulong left,
    ulong right
) {
    for (uint word = 1; word < ACTIVE_STREAM_ENTRY_WORDS; ++word) {
        if (stream_state[left + word] != stream_state[right + word]) {
            return stream_state[left + word] < stream_state[right + word];
        }
    }
    return false;
}

__device__ __forceinline__ bool fel_peek(
    ulong node,
    const ulong *params,
    const ulong *fel_meta,
    const ulong *fel_records,
    const ulong *stream_state,
    const ulong *stream_records,
    ulong *record,
    ulong &selected_active,
    ulong &selected_stream
) {
    if (params[P_STREAMS_ENABLED] == 0) {
        ulong base = node * META_WORDS;
        if (fel_meta[base + 3] == 0) {
            return false;
        }
        copy_device_to_thread(fel_records, fel_meta[base], record);
        selected_active = NONE;
        selected_stream = NONE;
        return true;
    }
    ulong lp_meta =
        params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong active_offset = stream_state[lp_meta + 2];
    ulong active_count = stream_state[lp_meta + 3];
    if (active_count == 0) {
        return false;
    }
    ulong selected_entry = active_offset;
    selected_active = 0;
    for (ulong index = 1; index < active_count; ++index) {
        ulong candidate =
            active_offset + index * ACTIVE_STREAM_ENTRY_WORDS;
        if (active_key_less(stream_state, candidate, selected_entry)) {
            selected_entry = candidate;
            selected_active = index;
        }
    }
    selected_stream = stream_state[selected_entry];
    if (selected_stream == NONE) {
        ulong heap_base = node * META_WORDS;
        if (fel_meta[heap_base + 3] == 0) {
            return false;
        }
        copy_device_to_thread(fel_records, fel_meta[heap_base], record);
    } else {
        ulong base = STREAM_META_ROW(selected_stream, params) * META_WORDS;
        if (stream_state[base + 3] == 0) {
            return false;
        }
        ulong capacity = stream_state[base + 1];
        ulong physical = stream_state[base + 2] % max(capacity, 1ul);
        decode_stream_record(
            stream_records + stream_record_offset(
                selected_stream,
                physical,
                params,
                stream_state
            ),
            selected_stream,
            node,
            params,
            record
        );
    }
    return true;
}

__device__ __forceinline__ bool fel_root_time(
    ulong node,
    const ulong *params,
    const ulong *fel_meta,
    const ulong *fel_records,
    const ulong *stream_state,
    const ulong *stream_records,
    ulong &time
) {
    if (params[P_STREAMS_ENABLED] == 0) {
        return heap_root_time(node, fel_meta, fel_records, time);
    }
    ulong record[EVENT_WORDS];
    ulong selected_active;
    ulong selected_stream;
    if (!fel_peek(
        node,
        params,
        fel_meta,
        fel_records,
        stream_state,
        stream_records,
        record,
        selected_active,
        selected_stream
    )) {
        return false;
    }
    time = record[E_TIME];
    return true;
}

__device__ __forceinline__ bool fel_pop_selected(
    ulong node,
    ulong selected_active,
    ulong selected_stream,
    const ulong *params,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state,
    ulong *record,
    ulong &timer_owner
) {
    timer_owner = NONE;
    if (params[P_STREAMS_ENABLED] == 0 || selected_active == NONE) {
        return heap_pop(
            node,
            params,
            fel_meta,
            fel_records,
            tcp_state,
            record,
            timer_owner
        );
    }
    if (selected_stream == NONE) {
        if (!heap_pop(
            node,
            params,
            fel_meta,
            fel_records,
            tcp_state,
            record,
            timer_owner
        )) {
            return false;
        }
        if (fel_meta[node * META_WORDS + 3] == 0) {
            active_remove(node, selected_active, params, stream_state);
        } else {
            active_update_key(
                node,
                selected_active,
                params,
                stream_state,
                fel_records,
                fel_meta[node * META_WORDS]
            );
        }
        return true;
    }
    ulong base = STREAM_META_ROW(selected_stream, params) * META_WORDS;
    ulong capacity = stream_state[base + 1];
    ulong head = stream_state[base + 2];
    ulong count = stream_state[base + 3] - 1;
    stream_state[base + 2] = (head + 1) % max(capacity, 1ul);
    stream_state[base + 3] = count;
    RECORD_CHANNEL_POP(params, stream_state, selected_stream);
    if (count == 0) {
        active_remove(node, selected_active, params, stream_state);
    } else {
        ulong physical = stream_state[base + 2] % max(capacity, 1ul);
        active_update_stream_key(
            node,
            selected_active,
            selected_stream,
            physical,
            params,
            stream_state,
            stream_records
        );
    }
    return true;
}

__device__ __forceinline__ bool fel_pop(
    ulong node,
    const ulong *params,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state,
    ulong *record,
    ulong &timer_owner
) {
    timer_owner = NONE;
    if (params[P_STREAMS_ENABLED] == 0) {
        return heap_pop(
            node,
            params,
            fel_meta,
            fel_records,
            tcp_state,
            record,
            timer_owner
        );
    }
    ulong selected_active;
    ulong selected_stream;
    if (!fel_peek(
        node,
        params,
        fel_meta,
        fel_records,
        stream_state,
        stream_records,
        record,
        selected_active,
        selected_stream
    )) {
        return false;
    }
    return fel_pop_selected(
        node,
        selected_active,
        selected_stream,
        params,
        fel_meta,
        fel_records,
        stream_state,
        stream_records,
        tcp_state,
        record,
        timer_owner
    );
}

__device__ __forceinline__ bool before_horizon(ulong time, const ulong *control) {
    return control[C_HORIZON_HI] != 0 || time < control[C_HORIZON_LO];
}

__device__ __forceinline__ bool queue_push(
    ulong node,
    const ulong *record,
    ulong *error,
    ulong *meta,
    ulong *records
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong head = meta[base + 2];
    ulong count = meta[base + 3];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_QUEUE, node, capacity, count + 1);
        return false;
    }
    ulong physical = (head + count) % max(capacity, 1ul);
    copy_thread_to_device(record, records, offset + physical);
    meta[base + 3] = count + 1;
    return true;
}

// P18 decision D16b (window-throttle design F1): a RoCE ACK, RoCE NACK or DCQCN CNP, the kinds
// `pfc_class_of` sends on the feedback class (Scalar `PacketKind::is_roce_control`), from the kind
// word with the ECN flag masked.
__device__ __forceinline__ bool roce_control_kind(ulong kind_word) {
    ulong kind = kind_word & PK_KIND_MASK;
    return kind == DCQCN_CNP_PACKET || kind == ROCE_ACK_PACKET || kind == ROCE_NACK_PACKET;
}

// Scalar `enqueue_source_packet`'s key `(rank, has_source_time, source_time_ns, flow, id)`: the
// source time and its presence are `E_TIME` and `E_PHASE` (a restored packet holds phase 0). The
// rank (decision D16b) puts control packets ahead of every other packet; only the mechanisms
// kernel can hold one, so the plain kernel compiles it out. `right_control` is the inserted
// record's.
template <bool MECHANISMS>
__device__ __forceinline__ bool source_queue_key_less_or_equal(
    const ulong *records,
    ulong left_slot,
    const ulong *right,
    bool right_control
) {
    ulong left = left_slot * EVENT_WORDS;
    if (MECHANISMS) {
        bool left_control = roce_control_kind(records[left + PK_KIND]);
        if (left_control != right_control) {
            return left_control;
        }
    }
    if (records[left + E_PHASE] != right[E_PHASE]) {
        return records[left + E_PHASE] < right[E_PHASE];
    }
    if (records[left + E_TIME] != right[E_TIME]) {
        return records[left + E_TIME] < right[E_TIME];
    }
    if (records[left + PK_FLOW] != right[PK_FLOW]) {
        return records[left + PK_FLOW] < right[PK_FLOW];
    }
    return records[left + PK_ID] <= right[PK_ID];
}

template <bool MECHANISMS>
__device__ __forceinline__ bool source_queue_insert(
    ulong node,
    const ulong *record,
    ulong *error,
    ulong *meta,
    ulong *records
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong head = meta[base + 2];
    ulong count = meta[base + 3];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_QUEUE, node, capacity, count + 1);
        return false;
    }
    bool control = MECHANISMS && roce_control_kind(record[PK_KIND]);
    if (MECHANISMS && control) {
        // Decision D16b: a control packet goes after the leading run of control packets whose
        // key is not greater, counted from the head, as Scalar's `enqueue_source_packet` counts
        // it. The run moves one slot toward the head, so a control packet costs the queued
        // control packets (usually none or one), never the data behind them.
        ulong run = 0;
        while (run < count) {
            ulong slot = offset + (head + run) % capacity;
            if (!roce_control_kind(records[slot * EVENT_WORDS + PK_KIND]) ||
                !source_queue_key_less_or_equal<MECHANISMS>(records, slot, record, true)) {
                break;
            }
            run += 1;
        }
        ulong position = (head + run) % capacity;
        if (run < count) {
            ulong first = (head + capacity - 1) % capacity;
            for (ulong index = 0; index < run; ++index) {
                copy_device_record(
                    records,
                    offset + (head + index) % capacity,
                    records,
                    offset + (first + index) % capacity
                );
            }
            position = (first + run) % capacity;
            meta[base + 2] = first;
        }
        copy_thread_to_device(record, records, offset + position);
        meta[base + 3] = count + 1;
        return true;
    }
    ulong insertion = count;
    while (insertion != 0) {
        ulong previous = insertion - 1;
        ulong previous_slot = offset + (head + previous) % max(capacity, 1ul);
        if (source_queue_key_less_or_equal<MECHANISMS>(records, previous_slot, record, false)) {
            break;
        }
        ulong destination = offset + (head + insertion) % max(capacity, 1ul);
        copy_device_record(records, previous_slot, records, destination);
        insertion = previous;
    }
    copy_thread_to_device(
        record,
        records,
        offset + (head + insertion) % max(capacity, 1ul)
    );
    meta[base + 3] = count + 1;
    return true;
}

__device__ __forceinline__ bool queue_pop(
    ulong node,
    ulong *meta,
    const ulong *records,
    ulong *record,
    ulong &physical
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong head = meta[base + 2];
    ulong count = meta[base + 3];
    if (count == 0) {
        return false;
    }
    physical = head;
    copy_device_to_thread(records, offset + physical, record);
    meta[base + 2] = (head + 1) % max(capacity, 1ul);
    meta[base + 3] = count - 1;
    return true;
}

__device__ __forceinline__ bool queue_remove_at(
    ulong node,
    ulong logical,
    ulong *meta,
    ulong *records,
    ulong *record,
    ulong &physical
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong head = meta[base + 2];
    ulong count = meta[base + 3];
    if (logical >= count) {
        return false;
    }
    if (logical == 0) {
        return queue_pop(node, meta, records, record, physical);
    }
    physical = (head + logical) % max(capacity, 1ul);
    copy_device_to_thread(records, offset + physical, record);
    for (ulong cursor = logical; cursor + 1 < count; ++cursor) {
        ulong source = offset + (head + cursor + 1) % max(capacity, 1ul);
        ulong target = offset + (head + cursor) % max(capacity, 1ul);
        copy_device_record(records, source, records, target);
    }
    meta[base + 3] = count - 1;
    return true;
}

__device__ __forceinline__ bool queue_front(
    ulong node,
    const ulong *meta,
    const ulong *records,
    ulong *record
) {
    ulong base = node * QUEUE_META_WORDS;
    if (meta[base + 3] == 0) {
        return false;
    }
    copy_device_to_thread(records, meta[base] + meta[base + 2], record);
    return true;
}

__device__ __forceinline__ ulong event_phase(ulong kind) {
    if (kind == TX_COMPLETE || kind == RETRANSMISSION_TIMEOUT || kind == PACING_TIMER) {
        return 1;
    }
    if (kind == TX_READY) {
        return 2;
    }
    return 0;
}

__device__ __forceinline__ void add_summary(
    ulong *summary,
    ulong node,
    uint counter,
    ulong value
) {
    ulong offset = node * 24 + counter * 2;
    ulong previous = summary[offset];
    ulong next = previous + value;
    summary[offset] = next;
    if (next < previous) {
        summary[offset + 1] += 1;
    }
}

__device__ __forceinline__ bool append_observed(
    ulong node,
    const ulong *packet,
    ulong *error,
    const ulong *params,
    ulong *observation_meta,
    ulong *observed
) {
    if (params[P_FULL_OBSERVATIONS] == 0) {
        return true;
    }
    ulong meta = node * OBSERVATION_META_WORDS;
    ulong index = observation_meta[meta + 3];
    ulong capacity = observation_meta[meta + 1];
    if (index >= capacity) {
        set_capacity_error(error, ARENA_OBSERVED, node, capacity, index + 1);
        return false;
    }
    ulong offset = (observation_meta[meta] + index) * 7;
    for (uint word = 0; word < 7; ++word) {
        observed[offset + word] = packet[PK_ID + word];
    }
    observation_meta[meta + 3] = index + 1;
    return true;
}

__device__ __forceinline__ bool record_sourced(
    ulong node,
    const ulong *packet,
    ulong *error,
    const ulong *params,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed
) {
    add_summary(summary, node, 0, 1);
    add_summary(summary, node, 1, packet[PK_SIZE]);
    return append_observed(
        node,
        packet,
        error,
        params,
        observation_meta,
        observed
    );
}

__device__ __forceinline__ bool record_departure(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *departures
) {
    add_summary(summary, node, 2, 1);
    add_summary(summary, node, 3, event[PK_SIZE]);
    if (!append_observed(
        node,
        event,
        error,
        params,
        observation_meta,
        observed
    )) {
        return false;
    }
    if (params[P_FULL_OBSERVATIONS] == 0) {
        return true;
    }
    ulong meta = node * OBSERVATION_META_WORDS + META_WORDS;
    ulong index = observation_meta[meta + 3];
    ulong capacity = observation_meta[meta + 1];
    if (index >= capacity) {
        set_capacity_error(error, ARENA_DEPARTURES, node, capacity, index + 1);
        return false;
    }
    ulong offset = (observation_meta[meta] + index) * 12;
    departures[offset] = event[E_TIME];
    departures[offset + 1] = event[E_PHASE];
    departures[offset + 2] = event[E_ORIGIN];
    departures[offset + 3] = event[E_SEQUENCE];
    departures[offset + 4] = event[PK_ID];
    departures[offset + 5] = event[E_TIME];
    departures[offset + 6] = event[PK_FLOW];
    departures[offset + 7] = event[PK_SIZE];
    departures[offset + 8] = event[PK_KIND];
    departures[offset + 9] = event[PK_META_0];
    departures[offset + 10] = event[PK_META_1];
    departures[offset + 11] = event[PK_META_2];
    observation_meta[meta + 3] = index + 1;
    return true;
}

__device__ __forceinline__ bool record_arrival(
    ulong node,
    const ulong *event,
    ulong disposition,
    ulong *error,
    const ulong *params,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *arrivals
) {
    uint counter = 4;
    if (disposition == 1) {
        counter = 8;
    } else if (disposition == 2) {
        counter = 6;
    } else if (disposition == 3) {
        counter = 10;
    }
    add_summary(summary, node, counter, 1);
    add_summary(summary, node, counter + 1, event[PK_SIZE]);
    if (!append_observed(
        node,
        event,
        error,
        params,
        observation_meta,
        observed
    )) {
        return false;
    }
    if (params[P_FULL_OBSERVATIONS] == 0) {
        return true;
    }
    ulong meta = node * OBSERVATION_META_WORDS + 2 * META_WORDS;
    ulong index = observation_meta[meta + 3];
    ulong capacity = observation_meta[meta + 1];
    if (index >= capacity) {
        set_capacity_error(error, ARENA_ARRIVALS, node, capacity, index + 1);
        return false;
    }
    ulong offset = (observation_meta[meta] + index) * 13;
    arrivals[offset] = event[E_TIME];
    arrivals[offset + 1] = event[E_PHASE];
    arrivals[offset + 2] = event[E_ORIGIN];
    arrivals[offset + 3] = event[E_SEQUENCE];
    arrivals[offset + 4] = event[PK_ID];
    arrivals[offset + 5] = event[E_TIME];
    arrivals[offset + 6] = disposition;
    arrivals[offset + 7] = event[PK_FLOW];
    arrivals[offset + 8] = event[PK_SIZE];
    arrivals[offset + 9] = event[PK_KIND];
    arrivals[offset + 10] = event[PK_META_0];
    arrivals[offset + 11] = event[PK_META_1];
    arrivals[offset + 12] = event[PK_META_2];
    observation_meta[meta + 3] = index + 1;
    return true;
}

// P18 ring writes (`days-gpu/evidence/P17/partition/design.md` §1.2). On the streams path the
// producer writes the child's final channel record straight into its consumer's ring. The slot is
// fixed by the round-start snapshot `days_round_reset` took of the ring, so it is the slot the
// retired scatter chose: during processing only the consumer's pops change the ring's head and
// count, and a pop leaves `head + count` unchanged, so the tail `tail0` is the tail after
// processing too. The consumer reads only slots in `[head, head + count)`, inside the snapshot's
// `[head0, head0 + count0)`, and the producer writes only `tail0 + b` for `b < capacity - count0`,
// outside it. `days_exchange_merge` publishes `count += b` after every processing attempt of the
// round, so nothing written here is visible inside the round that wrote it.
//
// The capacity check uses the snapshot, not the live count: a live read would make the outcome,
// and so the retry count, depend on thread timing. It is stricter than the scatter's
// after-consumption check, and a capacity retry never changes a result.
//
// The channel's batch quadruple (`days_round_reset` writes it, this LP alone advances word 0):
//   +0 records written this round, `b`   +1 `tail0`   +2 `count0`
//   +3 with order checks, the round's horizon minus one (`days_round_reset`)
__device__ __forceinline__ bool append_remote(
    ulong node,
    const ulong *record,
    ulong *error,
    const ulong *params,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records
) {
    if (params[P_STREAMS_ENABLED] != 0) {
        ulong outbound_meta =
            params[P_OUTBOUND_META_OFFSET] + node * OUTBOUND_META_WORDS;
        ulong entry = stream_state[outbound_meta];
        ulong entry_count = stream_state[outbound_meta + 1];
        ulong channel = NONE;
        if (entry_count == 1) {
            if (
                params[P_STREAM_ORDER_CHECKS] == 0 ||
                stream_state[entry] == record[E_TARGET]
            ) {
                channel = stream_state[entry + 1];
            }
        } else {
            ulong low = 0;
            ulong high = entry_count;
            while (low < high) {
                ulong middle = low + (high - low) / 2;
                ulong current = entry + middle * OUTBOUND_ENTRY_WORDS;
                ulong target = stream_state[current];
                if (target < record[E_TARGET]) {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            if (low < entry_count) {
                ulong current = entry + low * OUTBOUND_ENTRY_WORDS;
                if (stream_state[current] == record[E_TARGET]) {
                    channel = stream_state[current + 1];
                }
            }
        }
        if (channel == NONE) {
            set_semantic_error(error, 40, node);
            return false;
        }
        ulong batch =
            params[P_CHANNEL_BATCH_OFFSET] + channel * CHANNEL_BATCH_WORDS;
        ulong written = stream_state[batch];
        ulong tail = stream_state[batch + 1];
        ulong pending = stream_state[batch + 2];
        ulong stream_base = channel * META_WORDS;
        ulong capacity = stream_state[stream_base + 1];
        // `pending <= capacity` is a ring invariant, so the subtraction cannot wrap.
        if (written >= capacity - pending) {
            set_capacity_error(
                error,
                ARENA_CHANNEL_INBOX,
                channel,
                capacity,
                pending + written + 1
            );
            return false;
        }
        // `tail < capacity` and `written < capacity`: one conditional subtraction is the modulo.
        ulong slot = tail + written;
        if (slot >= capacity) {
            slot -= capacity;
        }
        ulong offset = stream_state[stream_base];
        if (params[P_STREAM_ORDER_CHECKS] != 0) {
            // Error 41: keys strictly increase within a round's records. Error 42: the round's
            // first record follows the ring's last record (immutable during the round: a pop does
            // not touch record words) and is not before the horizon.
            ulong previous = written != 0 ? slot : tail;
            if (written != 0 || pending != 0) {
                previous = previous == 0 ? capacity - 1 : previous - 1;
                if (!key_less(
                    stream_records + offset + previous * CHANNEL_EVENT_WORDS,
                    record
                )) {
                    if (written != 0) {
                        set_semantic_error(error, 41, node);
                    } else {
                        set_semantic_error(error, 42, channel);
                    }
                    return false;
                }
            }
            if (written == 0 && record[E_TIME] <= stream_state[batch + 3]) {
                set_semantic_error(error, 42, channel);
                return false;
            }
        }
        ulong word = offset + slot * CHANNEL_EVENT_WORDS;
        encode_channel_record(record, stream_records + word);
        stream_state[batch] = written + 1;
#if DAYS_ROUND_MODULE == 2
        // One producer owns each channel. Distinct producers can set bits in the same word.
        if (written == 0) {
            ulong bit = remote_meta[params[P_NODE_COUNT] * META_WORDS + channel];
            if (bit != NONE) {
                atomicOr(reinterpret_cast<unsigned long long *>(remote_meta + bit / 64),
                         1ull << (bit % 64));
            }
        }
#endif
#ifdef DAYS_MERGE_AUDIT
        {
            ulong row = VISIBILITY_ROW(params, channel);
            ulong hash = stream_state[row];
            for (uint index = 0; index < CHANNEL_EVENT_WORDS; ++index) {
                hash = (hash ^ stream_records[word + index]) * VISIBILITY_FNV_PRIME;
            }
            stream_state[row] = hash;
        }
#endif
        return true;
    }
    ulong base = node * META_WORDS;
    ulong offset = remote_meta[base];
    ulong capacity = remote_meta[base + 1];
    ulong index = remote_meta[base + 3];
    if (index >= capacity) {
        set_capacity_error(error, ARENA_REMOTE_STAGING, node, capacity, index + 1);
        return false;
    }
    copy_thread_to_device(record, remote_staging, offset + index);
    remote_meta[base + 3] = index + 1;
    ulong insertion = index;
    while (
        insertion != 0 &&
        stored_key_less(
            remote_staging,
            offset + insertion,
            offset + insertion - 1
        )
    ) {
        swap_records(
            remote_staging,
            offset + insertion,
            offset + insertion - 1
        );
        insertion -= 1;
    }
    return true;
}

__device__ __forceinline__ bool build_child(
    ulong node,
    const ulong *parent,
    ulong target,
    ulong kind,
    ulong time,
    const ulong *packet,
    ulong *error,
    ulong *node_state,
    ulong *child
) {
    ulong node_base = node * NODE_WORDS;
    ulong sequence = node_state[node_base + N_NEXT_ORIGIN];
    if (sequence == NONE) {
        set_semantic_error(error, 1, node);
        return false;
    }
    node_state[node_base + N_NEXT_ORIGIN] = sequence + 1;
    child[E_TIME] = time;
    child[E_PHASE] = event_phase(kind);
    child[E_ORIGIN] = node;
    child[E_SEQUENCE] = sequence;
    child[E_TARGET] = target;
    child[E_KIND] = kind;
    child[E_PAYLOAD] = packet[PK_ID];
    child[PK_ID] = packet[PK_ID];
    child[PK_FLOW] = packet[PK_FLOW];
    child[PK_SIZE] = packet[PK_SIZE];
    child[PK_KIND] = packet[PK_KIND];
    child[PK_META_0] = packet[PK_META_0];
    child[PK_META_1] = packet[PK_META_1];
    child[PK_META_2] = packet[PK_META_2];
    if (!key_less(parent, child)) {
        set_semantic_error(error, 2, node);
        return false;
    }
    return true;
}

__device__ __forceinline__ bool thread_stored_key_less(
    const ulong *left,
    const ulong *right
) {
    for (uint word = E_TIME; word <= E_SEQUENCE; ++word) {
        if (left[word] != right[word]) {
            return left[word] < right[word];
        }
    }
    return false;
}

// The live active-entry cache contains exactly one current head key for every non-empty stream
// plus the fallback heap root. Requiring the child to precede every cached key is therefore
// equivalent to the scalar `child.key < first_future_key` predicate. Heap-only mode compares the
// same child against the live post-pop heap root directly.
__device__ __forceinline__ bool child_precedes_lp_next_key(
    ulong node,
    const ulong *child,
    const ulong *params,
    const ulong *fel_meta,
    const ulong *fel_records,
    const ulong *stream_state
) {
    if (params[P_STREAMS_ENABLED] == 0) {
        ulong heap = node * META_WORDS;
        return fel_meta[heap + 3] == 0 || thread_stored_key_less(
            child,
            fel_records + fel_meta[heap] * EVENT_WORDS
        );
    }
    ulong lp_meta = params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong active_offset = stream_state[lp_meta + 2];
    ulong active_count = stream_state[lp_meta + 3];
    for (ulong index = 0; index < active_count; ++index) {
        ulong entry = active_offset + index * ACTIVE_STREAM_ENTRY_WORDS;
        if (!thread_stored_key_less(child, stream_state + entry + 1)) {
            return false;
        }
    }
    return true;
}

__device__ __forceinline__ bool is_same_time_tx_ready_continuation(
    ulong node,
    const ulong *parent,
    const ulong *child,
    const ulong *params,
    const ulong *fel_meta,
    const ulong *fel_records,
    const ulong *stream_state
) {
    return parent[E_KIND] == TX_COMPLETE &&
        child[E_TARGET] == node &&
        child[E_KIND] == TX_READY &&
        child[E_TIME] == parent[E_TIME] &&
        child[E_PHASE] == event_phase(TX_READY) &&
        child_precedes_lp_next_key(
            node,
            child,
            params,
            fel_meta,
            fel_records,
            stream_state
        );
}

__device__ __forceinline__ bool emit_child(
    ulong node,
    const ulong *parent,
    ulong target,
    ulong kind,
    ulong time,
    const ulong *packet,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong child[EVENT_WORDS];
    if (!build_child(
        node,
        parent,
        target,
        kind,
        time,
        packet,
        error,
        node_state,
        child
    )) {
        return false;
    }
    if (target == node) {
        return classified_push(
            node,
            child,
            params,
            error,
            fel_meta,
            fel_records,
            stream_state,
            stream_records,
            tcp_state
        );
    }
    return append_remote(
        node,
        child,
        error,
        params,
        remote_meta,
        remote_staging,
        stream_state,
        stream_records
    );
}

__device__ __forceinline__ bool checked_add(ulong left, ulong right, ulong &result) {
    result = left + right;
    return result >= left;
}

__device__ __forceinline__ bool u128_add(
    ulong left_low, ulong left_high, ulong right_low, ulong right_high,
    ulong &result_low, ulong &result_high
) {
    result_low = left_low + right_low;
    ulong carry = result_low < left_low ? 1ul : 0ul;
    result_high = left_high + right_high;
    if (result_high < left_high || result_high > NONE - carry) {
        return false;
    }
    result_high += carry;
    return true;
}

__device__ __forceinline__ bool u128_mul_u64(
    ulong left_low, ulong left_high, ulong right,
    ulong &result_low, ulong &result_high
) {
    if (left_high != 0 && __umul64hi(left_high, right) != 0) {
        return false;
    }
    result_low = left_low * right;
    ulong low_high = __umul64hi(left_low, right);
    ulong high_low = left_high * right;
    if (low_high > NONE - high_low) {
        return false;
    }
    result_high = low_high + high_low;
    return true;
}

__device__ __forceinline__ bool u128_mul(
    ulong left_low, ulong left_high, ulong right_low, ulong right_high,
    ulong &result_low, ulong &result_high
) {
    if ((left_high != 0 && right_high != 0) ||
        __umul64hi(left_low, right_high) != 0 || __umul64hi(left_high, right_low) != 0) {
        return false;
    }
    result_low = left_low * right_low;
    ulong high = __umul64hi(left_low, right_low);
    ulong cross = left_low * right_high;
    if (high > NONE - cross) {
        return false;
    }
    high += cross;
    cross = left_high * right_low;
    if (high > NONE - cross) {
        return false;
    }
    result_high = high + cross;
    return true;
}

__device__ __forceinline__ bool u128_from_mul_u64(
    ulong left, ulong right, ulong &result_low, ulong &result_high
) {
    result_low = left * right;
    result_high = __umul64hi(left, right);
    return true;
}

__device__ __forceinline__ bool u128_at_least(
    ulong left_low, ulong left_high, ulong right_low, ulong right_high
) {
    return left_high > right_high || (left_high == right_high && left_low >= right_low);
}

__device__ __forceinline__ void u128_sub(
    ulong left_low, ulong left_high, ulong right_low, ulong right_high,
    ulong &result_low, ulong &result_high
) {
    result_low = left_low - right_low;
    result_high = left_high - right_high - (left_low < right_low ? 1ul : 0ul);
}

__device__ __forceinline__ ulong saturating_add_u64(ulong left, ulong right) {
    ulong result = left + right;
    return result < left ? NONE : result;
}

__device__ __forceinline__ ulong saturating_mul_u64(ulong left, ulong right) {
    if (left != 0 && right > NONE / left) {
        return NONE;
    }
    return left * right;
}

__device__ __forceinline__ ulong u128_to_u64(unsigned __int128 value) {
    return value > (unsigned __int128)NONE ? NONE : ulong(value);
}

__device__ __forceinline__ ulong mul_div_u64(
    ulong value,
    ulong numerator,
    ulong denominator
) {
    return u128_to_u64(
        (static_cast<unsigned __int128>(value) * static_cast<unsigned __int128>(numerator)) /
        denominator
    );
}

__device__ __forceinline__ bool cube_le_u128(
    ulong value,
    unsigned __int128 bound
) {
    if (value == 0) {
        return true;
    }
    unsigned __int128 square = static_cast<unsigned __int128>(value) * value;
    return square <= bound / value;
}

__device__ __forceinline__ ulong floor_cube_root_u128(unsigned __int128 value) {
    ulong low = 0;
    ulong high = 1;
    while (high <= NONE / 2 && cube_le_u128(high, value)) {
        high *= 2;
    }
    if (cube_le_u128(high, value)) {
        return NONE;
    }
    while (low + 1 < high) {
        ulong middle = low + (high - low) / 2;
        if (cube_le_u128(middle, value)) {
            low = middle;
        } else {
            high = middle;
        }
    }
    return low;
}

__device__ __forceinline__ ulong cubic_k_ns(ulong w_max_scaled) {
    if (w_max_scaled == 0) {
        return 0;
    }
    // Wmax <= 2e15 makes the exact K radicand at most 111 bits. Candidate cubes are
    // conceptually 192 bits, but comparison divides the 128-bit bound before multiplying the
    // third factor. The general WFQ 320/512/640-bit machinery is unnecessary for this proof.
    unsigned __int128 radicand =
        static_cast<unsigned __int128>(w_max_scaled) * 3 * 1000000000000000000ul / 4;
    return floor_cube_root_u128(radicand);
}

__device__ __forceinline__ ulong cubic_magnitude(ulong distance) {
    constexpr ulong denominator = 5000000000000000000ul;
    // An unrestricted d^3 and 2*d^3 need 192 and 193 bits. Saturation lets us compare against a
    // 127-bit threshold before forming them: if the comparison succeeds, the exact cube and
    // scaled numerator fit in 128 bits; otherwise the scalar BigUint quotient necessarily
    // saturates to u64::MAX as well.
    unsigned __int128 threshold =
        (static_cast<unsigned __int128>(NONE) * denominator + (denominator - 1)) / 2;
    if (!cube_le_u128(distance, threshold)) {
        return NONE;
    }
    unsigned __int128 cube = static_cast<unsigned __int128>(distance) * distance * distance;
    return u128_to_u64(cube * 2 / denominator);
}

__device__ __forceinline__ ulong cubic_window_scaled(
    ulong w_max_scaled,
    ulong k_ns,
    ulong elapsed_ns
) {
    bool negative = elapsed_ns < k_ns;
    ulong distance = elapsed_ns < k_ns ? k_ns - elapsed_ns : elapsed_ns - k_ns;
    ulong magnitude = cubic_magnitude(distance);
    if (negative) {
        ulong reduced = w_max_scaled > magnitude ? w_max_scaled - magnitude : 0;
        return max(reduced, CUBIC_SCALE);
    }
    return min(max(saturating_add_u64(w_max_scaled, magnitude), CUBIC_SCALE), CUBIC_MAX_WINDOW);
}

__device__ __forceinline__ ulong tcp_friendly_window_scaled(
    ulong w_max_scaled,
    ulong elapsed_ns,
    ulong rtt_ns
) {
    ulong base = mul_div_u64(w_max_scaled, 7, 10);
    unsigned __int128 numerator =
        static_cast<unsigned __int128>(CUBIC_SCALE) * 9 * elapsed_ns;
    unsigned __int128 denominator = static_cast<unsigned __int128>(17) * max(rtt_ns, 1ul);
    ulong growth = u128_to_u64(numerator / denominator);
    return min(max(saturating_add_u64(base, growth), CUBIC_SCALE), CUBIC_MAX_WINDOW);
}

__device__ __forceinline__ ulong cubic_ack_step(ulong cwnd, ulong target) {
    ulong distance = cwnd < target ? target - cwnd : cwnd - target;
    ulong delta = u128_to_u64(
        static_cast<unsigned __int128>(distance) * CUBIC_SCALE / max(cwnd, CUBIC_SCALE)
    );
    return target >= cwnd ? saturating_add_u64(cwnd, delta) : (cwnd > delta ? cwnd - delta : 0);
}

__device__ __forceinline__ ulong controller_cwnd_bytes(const ulong *control) {
    if (control[CTL_KIND] == 0) {
        return control[CTL_CWND];
    }
    return u128_to_u64(
        static_cast<unsigned __int128>(control[CTL_CWND]) * max(control[CTL_MSS], 1ul) /
        CUBIC_SCALE
    );
}

__device__ __forceinline__ void controller_recovery_exit(ulong *control) {
    if (control[CTL_KIND] == 0) {
        control[CTL_CWND] = max(control[CTL_SSTHRESH], control[CTL_MSS]);
        control[CTL_EXTRA_0] = 0;
    } else {
        control[CTL_CWND] = min(max(control[CTL_SSTHRESH], CUBIC_SCALE), CUBIC_MAX_WINDOW);
    }
    control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
    control[CTL_DUP_ACKS] = 0;
    control[CTL_RECOVERY_HIGH] = 0;
}

__device__ __forceinline__ void controller_fast_retransmit(
    ulong *control,
    ulong flight,
    ulong now_ns
) {
    if (control[CTL_KIND] == 0) {
        ulong minimum = saturating_mul_u64(control[CTL_MSS], 2);
        control[CTL_SSTHRESH] = max(flight / 2, minimum);
        control[CTL_CWND] = saturating_add_u64(
            control[CTL_SSTHRESH], saturating_mul_u64(control[CTL_MSS], 3)
        );
        control[CTL_EXTRA_0] = 0;
    } else {
        ulong previous_max = control[CTL_W_LAST_MAX];
        ulong current = control[CTL_CWND];
        control[CTL_W_LAST_MAX] = current;
        control[CTL_EXTRA_0] =
            previous_max > 0 && current < previous_max ? mul_div_u64(current, 17, 20) : current;
        ulong flight_scaled = min(
            u128_to_u64(static_cast<unsigned __int128>(flight) * CUBIC_SCALE /
                max(control[CTL_MSS], 1ul)),
            CUBIC_MAX_WINDOW
        );
        ulong reduced = max(mul_div_u64(flight_scaled, 7, 10), CUBIC_SCALE);
        control[CTL_SSTHRESH] = max(reduced, 2 * CUBIC_SCALE);
        control[CTL_CWND] = min(reduced, CUBIC_MAX_WINDOW);
        control[CTL_EPOCH] = now_ns;
        control[CTL_K] = cubic_k_ns(control[CTL_EXTRA_0]);
    }
    control[CTL_PHASE] = TCP_FAST_RECOVERY;
}

__device__ __forceinline__ bool controller_duplicate_ack(
    ulong *control,
    ulong flight,
    ulong now_ns
) {
    control[CTL_DUP_ACKS] = saturating_add_u64(control[CTL_DUP_ACKS], 1);
    if (control[CTL_DUP_ACKS] == 3) {
        controller_fast_retransmit(control, flight, now_ns);
        return true;
    }
    if (control[CTL_DUP_ACKS] > 3 && control[CTL_PHASE] == TCP_FAST_RECOVERY) {
        control[CTL_CWND] = control[CTL_KIND] == 0
            ? saturating_add_u64(control[CTL_CWND], control[CTL_MSS])
            : min(saturating_add_u64(control[CTL_CWND], CUBIC_SCALE), CUBIC_MAX_WINDOW);
    }
    return false;
}

__device__ __forceinline__ void controller_new_ack(
    ulong *control,
    ulong acknowledged_bytes,
    ulong now_ns,
    ulong rtt_sample,
    ulong acknowledgment
) {
    control[CTL_DUP_ACKS] = 0;
    if (control[CTL_KIND] == 0) {
        if (control[CTL_PHASE] == TCP_SLOW_START) {
            control[CTL_CWND] = saturating_add_u64(
                control[CTL_CWND], min(control[CTL_MSS], acknowledged_bytes)
            );
            if (control[CTL_CWND] >= control[CTL_SSTHRESH]) {
                control[CTL_CWND] = control[CTL_SSTHRESH];
                control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
                control[CTL_EXTRA_0] = 0;
            }
        } else if (control[CTL_PHASE] == TCP_CONGESTION_AVOIDANCE) {
            control[CTL_EXTRA_0] = saturating_add_u64(control[CTL_EXTRA_0], acknowledged_bytes);
            while (control[CTL_EXTRA_0] >= max(control[CTL_CWND], 1ul)) {
                control[CTL_EXTRA_0] -= max(control[CTL_CWND], 1ul);
                control[CTL_CWND] = saturating_add_u64(control[CTL_CWND], control[CTL_MSS]);
            }
        } else if (control[CTL_RECOVERY_HIGH] != 0 && acknowledgment >= control[CTL_RECOVERY_HIGH]) {
            controller_recovery_exit(control);
        } else {
            control[CTL_CWND] = saturating_add_u64(control[CTL_SSTHRESH], control[CTL_MSS]);
        }
        return;
    }

    ulong sample = max(rtt_sample, 1ul);
    control[CTL_SRTT] = control[CTL_SRTT] == 0
        ? sample
        : u128_to_u64((static_cast<unsigned __int128>(control[CTL_SRTT]) * 7 + sample) / 8);
    if (control[CTL_PHASE] == TCP_SLOW_START) {
        ulong segments = acknowledged_bytes / max(control[CTL_MSS], 1ul) +
            ulong(acknowledged_bytes % max(control[CTL_MSS], 1ul) != 0);
        control[CTL_CWND] = min(
            saturating_add_u64(control[CTL_CWND], saturating_mul_u64(segments, CUBIC_SCALE)),
            CUBIC_MAX_WINDOW
        );
        if (control[CTL_CWND] >= control[CTL_SSTHRESH]) {
            control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
            control[CTL_EPOCH] = now_ns;
            if (control[CTL_EXTRA_0] == 0) {
                control[CTL_EXTRA_0] = control[CTL_CWND];
                control[CTL_K] = 0;
            }
        }
    } else if (control[CTL_PHASE] == TCP_CONGESTION_AVOIDANCE) {
        if (control[CTL_EPOCH] == NONE) {
            control[CTL_EPOCH] = now_ns;
            if (control[CTL_EXTRA_0] == 0) {
                control[CTL_EXTRA_0] = control[CTL_CWND];
                control[CTL_K] = 0;
            } else {
                control[CTL_K] = cubic_k_ns(control[CTL_EXTRA_0]);
            }
        }
        ulong elapsed = now_ns >= control[CTL_EPOCH] ? now_ns - control[CTL_EPOCH] : 0;
        ulong cubic_now = cubic_window_scaled(control[CTL_EXTRA_0], control[CTL_K], elapsed);
        ulong friendly = tcp_friendly_window_scaled(
            control[CTL_EXTRA_0], elapsed, max(control[CTL_SRTT], 1ul)
        );
        if (cubic_now < friendly) {
            control[CTL_CWND] = min(friendly, CUBIC_MAX_WINDOW);
        } else {
            ulong target = cubic_window_scaled(
                control[CTL_EXTRA_0], control[CTL_K],
                saturating_add_u64(elapsed, max(control[CTL_SRTT], 1ul))
            );
            control[CTL_CWND] = min(
                max(cubic_ack_step(control[CTL_CWND], target), CUBIC_SCALE),
                CUBIC_MAX_WINDOW
            );
        }
    } else if (control[CTL_RECOVERY_HIGH] != 0 && acknowledgment >= control[CTL_RECOVERY_HIGH]) {
        controller_recovery_exit(control);
    }
}

__device__ __forceinline__ void controller_timeout(ulong *control, ulong flight) {
    if (control[CTL_KIND] == 0) {
        control[CTL_SSTHRESH] = max(flight / 2, saturating_mul_u64(control[CTL_MSS], 2));
        control[CTL_CWND] = control[CTL_MSS];
        control[CTL_EXTRA_0] = 0;
    } else {
        ulong flight_scaled = min(
            u128_to_u64(static_cast<unsigned __int128>(flight) * CUBIC_SCALE /
                max(control[CTL_MSS], 1ul)),
            CUBIC_MAX_WINDOW
        );
        control[CTL_SSTHRESH] = min(
            max(mul_div_u64(flight_scaled, 7, 10), 2 * CUBIC_SCALE), CUBIC_MAX_WINDOW
        );
        control[CTL_CWND] = CUBIC_SCALE;
        control[CTL_EXTRA_0] = 0;
        control[CTL_W_LAST_MAX] = 0;
        control[CTL_EPOCH] = NONE;
        control[CTL_K] = 0;
    }
    control[CTL_PHASE] = TCP_SLOW_START;
    control[CTL_DUP_ACKS] = 0;
    control[CTL_RECOVERY_HIGH] = 0;
}

__device__ __forceinline__ ulong update_rto(
    ulong &srtt,
    ulong &rtt_var,
    ulong sample
) {
    sample = max(sample, 1ul);
    if (srtt == 0) {
        srtt = sample;
        rtt_var = sample / 2;
    } else {
        ulong deviation = srtt > sample ? srtt - sample : sample - srtt;
        rtt_var = u128_to_u64((static_cast<unsigned __int128>(rtt_var) * 3 + deviation) / 4);
        srtt = u128_to_u64((static_cast<unsigned __int128>(srtt) * 7 + sample) / 8);
    }
    ulong variance = max(saturating_mul_u64(rtt_var, 4), TCP_RTO_GRANULARITY);
    return min(max(saturating_add_u64(srtt, variance), TCP_MIN_RTO), TCP_MAX_RTO);
}

__device__ __forceinline__ void big_clear(uint *value, uint limbs) {
    for (uint limb = 0; limb < limbs; ++limb) {
        value[limb] = 0;
    }
}

__device__ __forceinline__ bool big_is_zero(const uint *value, uint limbs) {
    for (uint limb = 0; limb < limbs; ++limb) {
        if (value[limb] != 0) {
            return false;
        }
    }
    return true;
}

__device__ __forceinline__ void big_copy(
    const uint *source,
    uint *target,
    uint limbs
) {
    for (uint limb = 0; limb < limbs; ++limb) {
        target[limb] = source[limb];
    }
}

__device__ __forceinline__ void big_load(
    const ulong *source,
    ulong offset,
    uint *target
) {
    for (uint word = 0; word < 5; ++word) {
        ulong packed = source[offset + word];
        target[word * 2] = uint(packed);
        target[word * 2 + 1] = uint(packed >> 32);
    }
}

__device__ __forceinline__ void big_store(
    const uint *source,
    ulong *target,
    ulong offset
) {
    for (uint word = 0; word < 5; ++word) {
        target[offset + word] =
            ulong(source[word * 2]) | (ulong(source[word * 2 + 1]) << 32);
    }
}

__device__ __forceinline__ int big_compare(
    const uint *left,
    const uint *right,
    uint limbs
) {
    for (int limb = int(limbs) - 1; limb >= 0; --limb) {
        if (left[limb] != right[limb]) {
            return left[limb] < right[limb] ? -1 : 1;
        }
    }
    return 0;
}

__device__ __forceinline__ ulong big_remainder_u64(
    const uint *value,
    uint limbs,
    ulong divisor
) {
    ulong remainder = 0;
    for (int bit = int(limbs * 32) - 1; bit >= 0; --bit) {
        bool carry = (remainder >> 63) != 0;
        ulong shifted =
            (remainder << 1) |
            ulong((value[uint(bit) / 32] >> (uint(bit) % 32)) & 1u);
        if (carry || shifted >= divisor) {
            shifted -= divisor;
        }
        remainder = shifted;
    }
    return remainder;
}

__device__ __forceinline__ ulong big_div_u64(
    const uint *value,
    uint limbs,
    ulong divisor,
    uint *quotient
) {
    big_clear(quotient, limbs);
    ulong remainder = 0;
    for (int bit = int(limbs * 32) - 1; bit >= 0; --bit) {
        bool carry = (remainder >> 63) != 0;
        ulong shifted =
            (remainder << 1) |
            ulong((value[uint(bit) / 32] >> (uint(bit) % 32)) & 1u);
        if (carry || shifted >= divisor) {
            shifted -= divisor;
            quotient[uint(bit) / 32] |= 1u << (uint(bit) % 32);
        }
        remainder = shifted;
    }
    return remainder;
}

__device__ __forceinline__ ulong gcd_u64(ulong left, ulong right) {
    while (right != 0) {
        ulong remainder = left % right;
        left = right;
        right = remainder;
    }
    return left;
}

__device__ __forceinline__ void big_multiply(
    const uint *left,
    uint left_limbs,
    const uint *right,
    uint right_limbs,
    uint *product,
    uint product_limbs
) {
    big_clear(product, product_limbs);
    for (uint left_limb = 0; left_limb < left_limbs; ++left_limb) {
        ulong carry = 0;
        for (uint right_limb = 0; right_limb < right_limbs; ++right_limb) {
            uint output = left_limb + right_limb;
            ulong current =
                ulong(left[left_limb]) * ulong(right[right_limb]) +
                ulong(product[output]) + carry;
            product[output] = uint(current);
            carry = current >> 32;
        }
        product[left_limb + right_limbs] = uint(carry);
    }
}

__device__ __forceinline__ bool big_add(
    uint *target,
    const uint *addend,
    uint limbs
) {
    ulong carry = 0;
    for (uint limb = 0; limb < limbs; ++limb) {
        ulong sum = ulong(target[limb]) + ulong(addend[limb]) + carry;
        target[limb] = uint(sum);
        carry = sum >> 32;
    }
    return carry == 0;
}

__device__ __forceinline__ void u64_limbs(ulong value, uint *limbs) {
    limbs[0] = uint(value);
    limbs[1] = uint(value >> 32);
}

__device__ __forceinline__ void multiply_u64(ulong left, ulong right, uint *product) {
    uint left_limbs[2];
    uint right_limbs[2];
    u64_limbs(left, left_limbs);
    u64_limbs(right, right_limbs);
    big_multiply(left_limbs, 2, right_limbs, 2, product, 4);
}

__device__ __forceinline__ bool rational_compare(
    const uint *left_num,
    const uint *left_den,
    const uint *right_num,
    const uint *right_den,
    int &ordering
) {
    if (big_is_zero(left_den, BIG_LIMBS) || big_is_zero(right_den, BIG_LIMBS)) {
        return false;
    }
    uint left_product[PRODUCT_LIMBS];
    uint right_product[PRODUCT_LIMBS];
    big_multiply(
        left_num,
        BIG_LIMBS,
        right_den,
        BIG_LIMBS,
        left_product,
        PRODUCT_LIMBS
    );
    big_multiply(
        right_num,
        BIG_LIMBS,
        left_den,
        BIG_LIMBS,
        right_product,
        PRODUCT_LIMBS
    );
    ordering = big_compare(left_product, right_product, PRODUCT_LIMBS);
    return true;
}

__device__ __forceinline__ void rational_load(
    const ulong *state,
    ulong offset,
    uint *numerator,
    uint *denominator
) {
    big_load(state, offset, numerator);
    big_load(state, offset + 5, denominator);
}

__device__ __forceinline__ void rational_store(
    const uint *numerator,
    const uint *denominator,
    ulong *state,
    ulong offset
) {
    big_store(numerator, state, offset);
    big_store(denominator, state, offset + 5);
}

__device__ __forceinline__ void rational_zero(ulong *state, ulong offset) {
    for (uint word = 0; word < RATIONAL_WORDS; ++word) {
        state[offset + word] = 0;
    }
    state[offset + 5] = 1;
}

__device__ __forceinline__ void rational_copy(
    ulong *state,
    ulong source,
    ulong target
) {
    for (uint word = 0; word < RATIONAL_WORDS; ++word) {
        state[target + word] = state[source + word];
    }
}

__device__ __forceinline__ bool rational_add_small(
    const uint *input_num,
    const uint *input_den,
    const uint *small_num_input,
    ulong small_den_input,
    uint *output_num,
    uint *output_den
) {
    if (small_den_input == 0 || big_is_zero(input_den, BIG_LIMBS)) {
        return false;
    }
    uint small_num[4];
    big_copy(small_num_input, small_num, 4);
    ulong small_den = small_den_input;
    ulong small_gcd = gcd_u64(big_remainder_u64(small_num, 4, small_den), small_den);
    if (small_gcd > 1) {
        uint reduced[4];
        if (big_div_u64(small_num, 4, small_gcd, reduced) != 0) {
            return false;
        }
        big_copy(reduced, small_num, 4);
        small_den /= small_gcd;
    }

    ulong denominator_gcd =
        gcd_u64(big_remainder_u64(input_den, BIG_LIMBS, small_den), small_den);
    uint denominator_base[BIG_LIMBS];
    if (
        big_div_u64(
            input_den,
            BIG_LIMBS,
            denominator_gcd,
            denominator_base
        ) != 0
    ) {
        return false;
    }
    ulong left_scale = small_den / denominator_gcd;
    uint left_scale_limbs[2];
    u64_limbs(left_scale, left_scale_limbs);
    uint numerator[WIDE_LIMBS];
    big_multiply(
        input_num,
        BIG_LIMBS,
        left_scale_limbs,
        2,
        numerator,
        WIDE_LIMBS
    );
    uint right[WIDE_LIMBS];
    big_multiply(
        denominator_base,
        BIG_LIMBS,
        small_num,
        4,
        right,
        WIDE_LIMBS
    );
    if (!big_add(numerator, right, WIDE_LIMBS)) {
        return false;
    }

    ulong result_gcd =
        gcd_u64(big_remainder_u64(numerator, WIDE_LIMBS, denominator_gcd), denominator_gcd);
    uint reduced_num[WIDE_LIMBS];
    if (big_div_u64(numerator, WIDE_LIMBS, result_gcd, reduced_num) != 0) {
        return false;
    }
    ulong right_scale = small_den / result_gcd;
    uint right_scale_limbs[2];
    u64_limbs(right_scale, right_scale_limbs);
    uint reduced_den[WIDE_LIMBS];
    big_multiply(
        denominator_base,
        BIG_LIMBS,
        right_scale_limbs,
        2,
        reduced_den,
        WIDE_LIMBS
    );
    for (uint limb = BIG_LIMBS; limb < WIDE_LIMBS; ++limb) {
        if (reduced_num[limb] != 0 || reduced_den[limb] != 0) {
            return false;
        }
    }
    if (big_is_zero(reduced_den, BIG_LIMBS)) {
        return false;
    }
    big_copy(reduced_num, output_num, BIG_LIMBS);
    big_copy(reduced_den, output_den, BIG_LIMBS);
    return true;
}

__device__ __forceinline__ bool serialization_ns(
    ulong bytes,
    ulong rate,
    ulong &result
) {
    if (rate == 0) {
        return false;
    }
    ulong scale = 8000000000ul;
    ulong high = __umul64hi(bytes, scale);
    ulong low = bytes * scale;
    ulong quotient = 0;
    ulong remainder = 0;
    if (high == 0) {
        quotient = low / rate;
        remainder = low % rate;
    } else {
        if (high >= rate) {
            return false;
        }
        remainder = high;
        for (int bit = 63; bit >= 0; --bit) {
            bool carry = (remainder >> 63) != 0;
            ulong shifted = (remainder << 1) | ((low >> uint(bit)) & 1ul);
            if (carry || shifted >= rate) {
                shifted -= rate;
                quotient |= 1ul << uint(bit);
            }
            remainder = shifted;
        }
    }
    if (remainder != 0) {
        if (quotient == NONE) {
            return false;
        }
        quotient += 1;
    }
    result = quotient;
    return true;
}

__device__ __forceinline__ bool scheduler_active_weight_sum(
    ulong node_base,
    const ulong *scheduler_state,
    ulong &weight_sum
) {
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    weight_sum = 0;
    for (ulong class_index = 0; class_index < class_count; ++class_index) {
        ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
        if (scheduler_state[class_base + SC_ACTIVE] == 0) {
            continue;
        }
        ulong weight = scheduler_state[class_base + SC_VALUE];
        if (weight_sum > NONE - weight) {
            return false;
        }
        weight_sum += weight;
    }
    return true;
}

// P14 Lane B T4: a nonzero `paused_mask` hides the packets of paused PFC priorities, so DRR and WRR
// select over exactly the scalar eligible-packet list. Zero leaves every packet eligible.
// Scalar `FlowDescriptor::packet_priority` (P15): the flow's class word holds the data class in bits
// 0..8 and the feedback class's difference in bits 8..16; a CNP, RoCE ACK or RoCE NACK takes the
// feedback class. The word equals the data class when the two agree.
__device__ __forceinline__ ulong pfc_packet_priority(
    const ulong *packet,
    const ulong *params,
    const ulong *scheduler_state
) {
    ulong word = scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + packet[PK_FLOW]];
    ulong kind = packet[PK_KIND] & PK_KIND_MASK;
    if (kind == DCQCN_CNP_PACKET || kind == ROCE_ACK_PACKET || kind == ROCE_NACK_PACKET) {
        word ^= word >> 8;
    }
    return word & 0xfful;
}

// A flow's data class (the class a queue pair's pacer pauses on).
__device__ __forceinline__ ulong pfc_flow_data_class(
    ulong flow,
    const ulong *params,
    const ulong *scheduler_state
) {
    return scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + flow] & 0xfful;
}

// P16 H4 (ruling G9): the first word of class `priority`'s parked bitset in a host PFC row whose
// queue-pair list `[Q, flow_0 .. flow_{Q-1}]` starts at `list`. The eight classes' bitsets follow
// the list, class-major, `ceil(Q / 64)` words each (`executor/src/device_pfc.rs`).
__device__ __forceinline__ ulong pfc_parked_bitset(ulong list, ulong pairs, ulong priority) {
    return list + 1 + pairs + priority * ((pairs + 63) / 64);
}

// P16 H4: sets the parked bit of a queue pair a paused tick parked, in its data class's bitset at
// its host's PFC row `pfc_row`. The pair's slot in the row's list is bits 16.. of its class word.
__device__ __forceinline__ void pfc_mark_parked(
    ulong pfc_row,
    ulong flow,
    const ulong *params,
    ulong *scheduler_state
) {
    ulong word = scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + flow];
    ulong slot = word >> 16;
    ulong list = scheduler_state[pfc_row + 4];
    ulong bitset = pfc_parked_bitset(list, scheduler_state[list], word & 0xfful);
    scheduler_state[bitset + slot / 64] |= 1ul << (slot % 64);
}

template <bool MECHANISMS>
__device__ __forceinline__ bool scheduler_first_packet_for_class(
    ulong node,
    ulong class_count,
    ulong class_index,
    const ulong *queue_meta,
    const ulong *queue_records,
    const ulong *params,
    const ulong *scheduler_state,
    ulong paused_mask,
    ulong &position,
    ulong &size
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[meta_base];
    ulong capacity = queue_meta[meta_base + 1];
    ulong head = queue_meta[meta_base + 2];
    ulong count = queue_meta[meta_base + 3];
    for (ulong logical = 0; logical < count; ++logical) {
        ulong physical = (head + logical) % max(capacity, 1ul);
        ulong record_base = (offset + physical) * EVENT_WORDS;
        if (MECHANISMS && paused_mask != 0 &&
            ((paused_mask >> pfc_packet_priority(
                queue_records + record_base, params, scheduler_state)) & 1ul) != 0) {
            continue;
        }
        if (queue_records[record_base + PK_FLOW] % class_count == class_index) {
            position = logical;
            size = queue_records[record_base + PK_SIZE];
            return true;
        }
    }
    return false;
}

template <bool MECHANISMS>
__device__ __forceinline__ bool drr_select_position(
    ulong node,
    ulong *error,
    const ulong *queue_meta,
    const ulong *queue_records,
    ulong *scheduler_state,
    const ulong *params,
    ulong paused_mask,
    ulong &position
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    ulong current = scheduler_state[node_base + S_LAST_UPDATED];
    if (class_count == 0 || current >= class_count) {
        set_semantic_error(error, 33, node);
        return false;
    }

    // First finish the scalar cursor's current, possibly partial, scan. No deficit is added
    // until that scan wraps from the last class back to class zero.
    for (ulong class_index = current; class_index < class_count; ++class_index) {
        ulong size = 0;
        ulong candidate = 0;
        ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
        ulong deficit = scheduler_state[class_base + SC_ACTIVE];
        if (
            scheduler_first_packet_for_class<MECHANISMS>(
                node,
                class_count,
                class_index,
                queue_meta,
                queue_records,
                params,
                scheduler_state,
                paused_mask,
                candidate,
                size
            ) &&
            deficit > 0 &&
            size <= deficit
        ) {
            scheduler_state[class_base + SC_ACTIVE] = deficit - size;
            scheduler_state[node_base + S_LAST_UPDATED] = class_index;
            position = candidate;
            return true;
        }
    }

    // A class with enough saved credit resumes on the first wrap without a new grant.
    // Compute the first selectable round directly; this is exact even when it is u64::MAX.
    ulong selected_class = NONE;
    ulong selected_position = 0;
    ulong selected_size = 0;
    ulong minimum_rounds = NONE;
    for (ulong class_index = 0; class_index < class_count; ++class_index) {
        ulong candidate = 0;
        ulong size = 0;
        if (!scheduler_first_packet_for_class<MECHANISMS>(
            node,
            class_count,
            class_index,
            queue_meta,
            queue_records,
            params,
            scheduler_state,
            paused_mask,
            candidate,
            size
        )) {
            continue;
        }
        ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
        ulong quantum = scheduler_state[class_base + SC_VALUE];
        ulong deficit = scheduler_state[class_base + SC_ACTIVE];
        if (quantum == 0) {
            set_semantic_error(error, 33, node);
            return false;
        }
        ulong rounds = 1;
        if (size > deficit) {
            ulong needed = size - deficit;
            rounds = needed / quantum;
            if (needed % quantum != 0) {
                rounds += 1;
            }
        }
        if (selected_class == NONE || rounds < minimum_rounds) {
            selected_class = class_index;
            selected_position = candidate;
            selected_size = size;
            minimum_rounds = rounds;
        }
    }
    if (selected_class == NONE) {
        set_semantic_error(error, 33, node);
        return false;
    }

    for (ulong class_index = 0; class_index < class_count; ++class_index) {
        ulong ignored_position = 0;
        ulong head_size = 0;
        ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
        if (!scheduler_first_packet_for_class<MECHANISMS>(
            node,
            class_count,
            class_index,
            queue_meta,
            queue_records,
            params,
            scheduler_state,
            paused_mask,
            ignored_position,
            head_size
        )) {
            // A paused backlog retains its credit without gaining more.
            continue;
        }
        ulong quantum = scheduler_state[class_base + SC_VALUE];
        ulong deficit = scheduler_state[class_base + SC_ACTIVE];
        if (deficit >= head_size) {
            continue;
        }
        if (quantum == 0 || minimum_rounds > (NONE - deficit) / quantum) {
            set_semantic_error(error, 33, node);
            return false;
        }
        scheduler_state[class_base + SC_ACTIVE] = deficit + minimum_rounds * quantum;
    }
    ulong selected_base = class_offset + selected_class * SCHEDULER_CLASS_WORDS;
    ulong selected_deficit = scheduler_state[selected_base + SC_ACTIVE];
    if (selected_size > selected_deficit) {
        set_semantic_error(error, 33, node);
        return false;
    }
    scheduler_state[selected_base + SC_ACTIVE] = selected_deficit - selected_size;
    scheduler_state[node_base + S_LAST_UPDATED] = selected_class;
    position = selected_position;
    return true;
}

template <bool MECHANISMS>
__device__ __forceinline__ bool wrr_select_position(
    ulong node,
    ulong *error,
    const ulong *queue_meta,
    const ulong *queue_records,
    ulong *scheduler_state,
    const ulong *params,
    ulong paused_mask,
    ulong &position
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    ulong current = scheduler_state[node_base + S_LAST_UPDATED];
    if (class_count == 0 || current >= class_count) {
        set_semantic_error(error, 34, node);
        return false;
    }
    // One scan may reset exhausted nonempty classes; a second scan must then select one.
    for (uint pass = 0; pass < 2; ++pass) {
        for (ulong scanned = 0; scanned < class_count; ++scanned) {
            ulong class_base = class_offset + current * SCHEDULER_CLASS_WORDS;
            ulong weight = scheduler_state[class_base + SC_VALUE];
            ulong sent = scheduler_state[class_base + SC_ACTIVE];
            if (weight == 0 || sent > weight) {
                set_semantic_error(error, 34, node);
                return false;
            }
            ulong candidate = 0;
            ulong ignored_size = 0;
            if (
                sent < weight &&
                scheduler_first_packet_for_class<MECHANISMS>(
                    node,
                    class_count,
                    current,
                    queue_meta,
                    queue_records,
                    params,
                    scheduler_state,
                    paused_mask,
                    candidate,
                    ignored_size
                )
            ) {
                scheduler_state[class_base + SC_ACTIVE] = sent + 1;
                scheduler_state[node_base + S_LAST_UPDATED] = current;
                position = candidate;
                return true;
            }
            scheduler_state[class_base + SC_ACTIVE] = 0;
            current = (current + 1) % class_count;
            scheduler_state[node_base + S_LAST_UPDATED] = current;
        }
    }
    set_semantic_error(error, 34, node);
    return false;
}

// `splitmix::mix`: SplitMix64's output function (the ECN ramp's draw, `ecn_ramp.rs`).
__device__ __forceinline__ ulong splitmix64(ulong value) {
    value += 0x9e3779b97f4a7c15ull;
    value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ull;
    value = (value ^ (value >> 27)) * 0x94d049bb133111ebull;
    return value ^ (value >> 31);
}

template <bool MECHANISMS>
__device__ __forceinline__ bool switch_admission_action(
    ulong node,
    const ulong *packet,
    ulong taildrop_capacity,
    ulong *error,
    const ulong *queue_meta,
    const ulong *scheduler_state,
    ulong &action
) {
    ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
    ulong policy = scheduler_state[scheduler_base + S_AQM_KIND];
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong waiting = queue_meta[meta_base + 3];
    ulong queued_bytes = queue_meta[meta_base + 4];
    if (queued_bytes > NONE - packet[PK_SIZE]) {
        action = 2;
        return true;
    }
    if (policy == AQM_TAILDROP) {
        action = taildrop_capacity != 0 && waiting >= taildrop_capacity ? 2 : 0;
        return true;
    }
    // P16 ecnramp (ruling 1a): the ECN ramp, step included, is a mechanism, guarded like every
    // other one. The plain build admits by TailDrop alone (the host selects the mechanisms build
    // for any ECN queue, `MECHANISM_ECN`); any other policy word is malformed.
    if (MECHANISMS && policy == AQM_ECN) {
        // `ecn_ramp_decision`: tail drop past the byte capacity; no draw for a packet that is not
        // ECN-capable data; no mark below kmin; a mark at or above kmax; in between a mark iff
        // mulhi(u, span) < pmax_num * (d - kmin), u = mix(queue_key ^ payload).
        ulong post_bytes = queued_bytes + packet[PK_SIZE];
        ulong capacity = scheduler_state[scheduler_base + S_AQM_CAPACITY];
        ulong kmin = scheduler_state[scheduler_base + S_AQM_KMIN];
        ulong record = scheduler_state[scheduler_base + S_AQM_RECORD];
        if (post_bytes > capacity) {
            action = 2;
            return true;
        }
        ulong kind = packet[PK_KIND] & PK_KIND_MASK;
        if ((kind != DATA_PACKET && kind != TCP_DATA_PACKET && kind != ROCE_DATA_PACKET) ||
            post_bytes < kmin) {
            action = 0;
            return true;
        }
        ulong kmax = scheduler_state[record + AQM_RECORD_KMAX];
        if (post_bytes >= kmax) {
            action = 1;
            return true;
        }
        ulong draw = splitmix64(scheduler_state[record + AQM_RECORD_QUEUE_KEY] ^ packet[PK_ID]);
        ulong bound = scheduler_state[record + AQM_RECORD_PMAX_NUMERATOR] * (post_bytes - kmin);
        action = __umul64hi(draw, scheduler_state[record + AQM_RECORD_SPAN]) < bound ? 1 : 0;
        return true;
    }
    set_semantic_error(error, 58, node);
    return false;
}

__device__ __forceinline__ void local_rational_zero(uint *numerator, uint *denominator) {
    big_clear(numerator, BIG_LIMBS);
    big_clear(denominator, BIG_LIMBS);
    denominator[0] = 1;
}

// Work is stored in 16 limbs. A comparison or subtraction multiplies by
// a 10-limb finish component and a two-limb weight before reducing.
constexpr uint WFQ_PRODUCT = WIDE_LIMBS + BIG_LIMBS + 2;

__device__ __forceinline__ void wfq_subtract(uint *a, const uint *b, uint count) {
    ulong borrow = 0;
    for (uint i = 0; i < count; ++i) {
        ulong sub = ulong(b[i]) + borrow;
        borrow = ulong(a[i]) < sub;
        a[i] -= uint(sub);
    }
}

// Long division for cross-cancellation at a virtual departure. Unlike
// rational_add_small, both denominators can span the full checkpoint width.
__device__ __noinline__ void wfq_divide(
    const uint *value, const uint *divisor,
    uint *quotient, uint *remainder, uint count
) {
    big_clear(remainder, count);
    if (big_is_zero(divisor + 1, count - 1)) {
        remainder[0] = big_div_u32(value, count, divisor[0], quotient);
        return;
    }
    big_clear(quotient, count);
    for (int bit = int(count * 32) - 1; bit >= 0; --bit) {
        uint carry = (value[bit / 32] >> (bit % 32)) & 1u;
        for (uint i = 0; i < count; ++i) {
            uint high = remainder[i] >> 31;
            remainder[i] = (remainder[i] << 1) | carry;
            carry = high;
        }
        if (big_compare(remainder, divisor, count) >= 0) {
            wfq_subtract(remainder, divisor, count);
            quotient[bit / 32] |= 1u << (bit % 32);
        }
    }
}

__device__ __noinline__ bool wfq_reduce(
    const uint *num, const uint *den,
    uint *out_num, uint *out_den, uint width
) {
    uint count = WFQ_PRODUCT;
    while (count > 1 && (num[count - 1] | den[count - 1]) == 0) {
        --count;
    }
    if (big_is_zero(den, count)) {
        return false;
    }
    // Intermediate work need not be canonical until it would exceed the
    // scratch space. Always reduce the result stored in scheduler state.
    if (width == WIDE_LIMBS && count <= width) {
        big_copy(num, out_num, width);
        big_copy(den, out_den, width);
        return true;
    }
    uint a[WFQ_PRODUCT], b[WFQ_PRODUCT], quotient[WFQ_PRODUCT], remainder[WFQ_PRODUCT];
    big_copy(num, a, count);
    big_copy(den, b, count);
    while (!big_is_zero(b, count)) {
        wfq_divide(a, b, quotient, remainder, count);
        big_copy(b, a, count);
        big_copy(remainder, b, count);
    }
    wfq_divide(num, a, quotient, remainder, count);
    wfq_divide(den, a, b, remainder, count);
    if (count > width && (!big_is_zero(quotient + width, count - width) ||
                          !big_is_zero(b + width, count - width))) {
        return false;
    }
    big_clear(out_num, width);
    big_clear(out_den, width);
    big_copy(quotient, out_num, min(count, width));
    big_copy(b, out_den, min(count, width));
    return true;
}

// W is the weight of all classes with F > V. Carry A = W*V + remaining
// service in bits. If A/W crosses the next finish F, remove all weight D
// ending there: A -= D*F, W -= D. This avoids rounding the crossing time
// or narrowing a speculative A/W that may exceed the final tag width.
__device__ __noinline__ bool wfq_fluid_time(
    ulong node_base, ulong elapsed, ulong rate, const ulong *state,
    uint *num, uint *den
) {
    ulong classes = state[node_base + S_CLASS_COUNT];
    ulong offset = state[node_base + S_CLASS_OFFSET];
    uint work_num[WIDE_LIMBS], work_den[WIDE_LIMBS];
    bool first = true;
    for (;;) {
        ulong weight = 0, departing = 0;
        uint next_num[BIG_LIMBS], next_den[BIG_LIMBS];
        for (ulong i = 0; i < classes; ++i) {
            ulong base = offset + i * SCHEDULER_CLASS_WORDS;
            uint fn[BIG_LIMBS], fd[BIG_LIMBS];
            rational_load(state, base + SC_FINISH, fn, fd);
            int order;
            if (!rational_compare(fn, fd, num, den, order)) {
                return false;
            }
            if (order <= 0) {
                continue;
            }
            ulong w = state[base + SC_VALUE];
            if (w == 0 || w > NONE / 1000000000ul - weight) {
                return false;
            }
            weight += w;
            order = -1;
            if (departing != 0 && !rational_compare(fn, fd, next_num, next_den, order)) {
                return false;
            }
            if (order < 0) {
                big_copy(fn, next_num, BIG_LIMBS);
                big_copy(fd, next_den, BIG_LIMBS);
                departing = w;
            } else if (order == 0) {
                departing += w;
            }
        }
        if (weight == 0) {
            return true;
        }
        uint scale[2];
        if (first) {
            uint bits[4], service[WIDE_LIMBS];
            multiply_u64(elapsed, rate, bits);
            big_multiply(den, BIG_LIMBS, bits, 4, service, WIDE_LIMBS);
            u64_limbs(weight * 1000000000ul, scale);
            big_multiply(num, BIG_LIMBS, scale, 2, work_num, WIDE_LIMBS);
            if (!big_add(work_num, service, WIDE_LIMBS)) {
                return false;
            }
            u64_limbs(1000000000ul, scale);
            big_multiply(den, BIG_LIMBS, scale, 2, work_den, WIDE_LIMBS);
            first = false;
        }

        uint left[WFQ_PRODUCT], right[WFQ_PRODUCT], product[WIDE_LIMBS + BIG_LIMBS];
        big_multiply(work_num, WIDE_LIMBS, next_den, BIG_LIMBS, left, WFQ_PRODUCT);
        big_multiply(work_den, WIDE_LIMBS, next_num, BIG_LIMBS, product, WIDE_LIMBS + BIG_LIMBS);
        u64_limbs(weight, scale);
        big_multiply(product, WIDE_LIMBS + BIG_LIMBS, scale, 2, right, WFQ_PRODUCT);
        int order = big_compare(left, right, WFQ_PRODUCT);
        if (order < 0) {
            big_multiply(work_den, WIDE_LIMBS, scale, 2, right, WFQ_PRODUCT);
            big_clear(left, WFQ_PRODUCT);
            big_copy(work_num, left, WIDE_LIMBS);
            return wfq_reduce(left, right, num, den, BIG_LIMBS);
        }
        big_copy(next_num, num, BIG_LIMBS);
        big_copy(next_den, den, BIG_LIMBS);
        if (order == 0 || weight == departing) {
            return true;
        }
        u64_limbs(departing, scale);
        big_multiply(product, WIDE_LIMBS + BIG_LIMBS, scale, 2, right, WFQ_PRODUCT);
        wfq_subtract(left, right, WFQ_PRODUCT);
        big_multiply(work_den, WIDE_LIMBS, next_den, BIG_LIMBS, right, WFQ_PRODUCT);
        if (!wfq_reduce(left, right, work_num, work_den, WIDE_LIMBS)) {
            return false;
        }
    }
}

__device__ __forceinline__ bool wfq_advanced_virtual_time(
    ulong node,
    ulong time,
    ulong rate,
    ulong *error,
    ulong *scheduler_state,
    uint *numerator,
    uint *denominator
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong last_updated = scheduler_state[node_base + S_LAST_UPDATED];
    if (time < last_updated) {
        set_semantic_error(error, 26, node);
        return false;
    }
    rational_load(
        scheduler_state,
        node_base + S_VIRTUAL_TIME,
        numerator,
        denominator
    );
    ulong elapsed = time - last_updated;
    if (elapsed == 0) {
        return true;
    }
    if (!wfq_fluid_time(node_base, elapsed, rate, scheduler_state, numerator, denominator)) {
        set_wfq_arithmetic_error(error, node);
        return false;
    }
    return true;
}

__device__ __forceinline__ bool sp_queue_insert(
    ulong node,
    const ulong *record,
    ulong *error,
    ulong *queue_meta,
    ulong *queue_records,
    const ulong *scheduler_state
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[meta_base];
    ulong capacity = queue_meta[meta_base + 1];
    ulong head = queue_meta[meta_base + 2];
    ulong count = queue_meta[meta_base + 3];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_QUEUE, node, capacity, count + 1);
        return false;
    }
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    if (class_count == 0) {
        set_semantic_error(error, 27, node);
        return false;
    }
    ulong incoming_class = record[PK_FLOW] % class_count;
    ulong incoming_priority =
        scheduler_state[
            class_offset + incoming_class * SCHEDULER_CLASS_WORDS + SC_VALUE
        ];
    ulong insertion = count;
    for (ulong logical = 0; logical < count; ++logical) {
        ulong physical = (head + logical) % max(capacity, 1ul);
        ulong record_base = (offset + physical) * EVENT_WORDS;
        ulong queued_class = queue_records[record_base + PK_FLOW] % class_count;
        ulong queued_priority =
            scheduler_state[
                class_offset + queued_class * SCHEDULER_CLASS_WORDS + SC_VALUE
            ];
        if (queued_priority < incoming_priority) {
            insertion = logical;
            break;
        }
    }
    for (ulong logical = count; logical > insertion; --logical) {
        ulong source = offset + (head + logical - 1) % max(capacity, 1ul);
        ulong target = offset + (head + logical) % max(capacity, 1ul);
        copy_device_record(queue_records, source, queue_records, target);
    }
    copy_thread_to_device(
        record,
        queue_records,
        offset + (head + insertion) % max(capacity, 1ul)
    );
    queue_meta[meta_base + 3] = count + 1;
    return true;
}

__device__ __forceinline__ bool wfq_queue_insert(
    ulong node,
    const ulong *record,
    const uint *finish_num,
    const uint *finish_den,
    ulong *error,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *scheduler_state
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[meta_base];
    ulong capacity = queue_meta[meta_base + 1];
    ulong head = queue_meta[meta_base + 2];
    ulong count = queue_meta[meta_base + 3];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_QUEUE, node, capacity, count + 1);
        return false;
    }
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong tag_offset = scheduler_state[node_base + S_QUEUE_TAG_OFFSET];
    ulong insertion = count;
    for (ulong logical = 0; logical < count; ++logical) {
        ulong physical = (head + logical) % max(capacity, 1ul);
        uint queued_num[BIG_LIMBS];
        uint queued_den[BIG_LIMBS];
        rational_load(
            scheduler_state,
            tag_offset + physical * RATIONAL_WORDS,
            queued_num,
            queued_den
        );
        int ordering;
        if (!rational_compare(queued_num, queued_den, finish_num, finish_den, ordering)) {
            set_wfq_arithmetic_error(error, node);
            return false;
        }
        if (ordering > 0) {
            insertion = logical;
            break;
        }
    }
    for (ulong logical = count; logical > insertion; --logical) {
        ulong source_physical = (head + logical - 1) % max(capacity, 1ul);
        ulong target_physical = (head + logical) % max(capacity, 1ul);
        copy_device_record(
            queue_records,
            offset + source_physical,
            queue_records,
            offset + target_physical
        );
        rational_copy(
            scheduler_state,
            tag_offset + source_physical * RATIONAL_WORDS,
            tag_offset + target_physical * RATIONAL_WORDS
        );
    }
    ulong destination = (head + insertion) % max(capacity, 1ul);
    copy_thread_to_device(record, queue_records, offset + destination);
    rational_store(
        finish_num,
        finish_den,
        scheduler_state,
        tag_offset + destination * RATIONAL_WORDS
    );
    queue_meta[meta_base + 3] = count + 1;
    return true;
}

__device__ __forceinline__ bool wfq_enqueue(
    ulong node,
    const ulong *record,
    ulong rate,
    ulong *error,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *scheduler_state
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    if (class_count == 0 || record[E_TIME] < scheduler_state[node_base + S_LAST_UPDATED]) {
        set_semantic_error(error, 28, node);
        return false;
    }
    ulong class_index = record[PK_FLOW] % class_count;
    ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
    ulong weight = scheduler_state[class_base + SC_VALUE];
    ulong active = scheduler_state[class_base + SC_ACTIVE];
    if (weight == 0 || active == NONE) {
        set_semantic_error(error, 29, node);
        return false;
    }

    ulong active_weight_sum;
    if (!scheduler_active_weight_sum(node_base, scheduler_state, active_weight_sum)) {
        set_wfq_arithmetic_error(error, node);
        return false;
    }
    bool idle = active_weight_sum == 0;
    uint virtual_num[BIG_LIMBS];
    uint virtual_den[BIG_LIMBS];
    if (idle) {
        local_rational_zero(virtual_num, virtual_den);
    } else if (
        !wfq_advanced_virtual_time(
            node,
            record[E_TIME],
            rate,
            error,
            scheduler_state,
            virtual_num,
            virtual_den
        )
    ) {
        return false;
    }

    uint start_num[BIG_LIMBS];
    uint start_den[BIG_LIMBS];
    if (idle) {
        local_rational_zero(start_num, start_den);
    } else {
        uint class_num[BIG_LIMBS];
        uint class_den[BIG_LIMBS];
        rational_load(
            scheduler_state,
            class_base + SC_FINISH,
            class_num,
            class_den
        );
        int ordering;
        if (!rational_compare(virtual_num, virtual_den, class_num, class_den, ordering)) {
            set_wfq_arithmetic_error(error, node);
            return false;
        }
        if (ordering >= 0) {
            big_copy(virtual_num, start_num, BIG_LIMBS);
            big_copy(virtual_den, start_den, BIG_LIMBS);
        } else {
            big_copy(class_num, start_num, BIG_LIMBS);
            big_copy(class_den, start_den, BIG_LIMBS);
        }
    }

    uint service[4];
    multiply_u64(record[PK_SIZE], 8, service);
    uint finish_num[BIG_LIMBS];
    uint finish_den[BIG_LIMBS];
    if (
        !rational_add_small(
            start_num,
            start_den,
            service,
            weight,
            finish_num,
            finish_den
        )
    ) {
        set_wfq_arithmetic_error(error, node);
        return false;
    }
    if (
        !wfq_queue_insert(
            node,
            record,
            finish_num,
            finish_den,
            error,
            queue_meta,
            queue_records,
            scheduler_state
        )
    ) {
        return false;
    }

    if (idle) {
        rational_zero(scheduler_state, node_base + S_VIRTUAL_TIME);
        for (ulong reset_class = 0; reset_class < class_count; ++reset_class) {
            rational_zero(
                scheduler_state,
                class_offset + reset_class * SCHEDULER_CLASS_WORDS + SC_FINISH
            );
        }
    } else {
        rational_store(
            virtual_num,
            virtual_den,
            scheduler_state,
            node_base + S_VIRTUAL_TIME
        );
    }
    rational_store(
        finish_num,
        finish_den,
        scheduler_state,
        class_base + SC_FINISH
    );
    scheduler_state[class_base + SC_ACTIVE] = active + 1;
    scheduler_state[node_base + S_LAST_UPDATED] = record[E_TIME];
    return true;
}

__device__ __forceinline__ bool wfq_complete(
    ulong node,
    const ulong *record,
    ulong rate,
    ulong *error,
    ulong *scheduler_state
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    if (class_count == 0) {
        set_semantic_error(error, 30, node);
        return false;
    }
    ulong class_index = record[PK_FLOW] % class_count;
    ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
    ulong active = scheduler_state[class_base + SC_ACTIVE];
    if (active == 0) {
        set_semantic_error(error, 31, node);
        return false;
    }
    uint virtual_num[BIG_LIMBS];
    uint virtual_den[BIG_LIMBS];
    if (
        !wfq_advanced_virtual_time(
            node,
            record[E_TIME],
            rate,
            error,
            scheduler_state,
            virtual_num,
            virtual_den
        )
    ) {
        return false;
    }

    scheduler_state[class_base + SC_ACTIVE] = active - 1;
    bool any_active = false;
    for (ulong other = 0; other < class_count; ++other) {
        ulong other_base = class_offset + other * SCHEDULER_CLASS_WORDS;
        any_active = any_active || scheduler_state[other_base + SC_ACTIVE] != 0;
    }
    rational_zero(scheduler_state, node_base + S_IN_SERVICE_TAG);
    if (any_active) {
        rational_store(
            virtual_num,
            virtual_den,
            scheduler_state,
            node_base + S_VIRTUAL_TIME
        );
    } else {
        rational_zero(scheduler_state, node_base + S_VIRTUAL_TIME);
        rational_zero(scheduler_state, class_base + SC_FINISH);
    }
    scheduler_state[node_base + S_LAST_UPDATED] = record[E_TIME];
    return true;
}

__device__ __forceinline__ bool flow_route(
    const ulong *packet,
    const ulong *flows,
    ulong &offset,
    ulong &length,
    ulong &terminal
) {
    ulong flow_base = packet[PK_FLOW] * FLOW_WORDS;
    ulong kind = packet[PK_KIND] & PK_KIND_MASK;
    if (kind == DATA_PACKET || kind == TCP_DATA_PACKET) {
        offset = flows[flow_base + 2];
        length = flows[flow_base + 3];
        terminal = flows[flow_base + 1];
    } else {
        offset = flows[flow_base + 4];
        length = flows[flow_base + 5];
        terminal = flows[flow_base];
    }
    return true;
}

__device__ __forceinline__ bool packet_egress(
    ulong node,
    const ulong *packet,
    const ulong *flows,
    const ulong *routes,
    const ulong *links,
    ulong &egress
) {
    ulong offset;
    ulong length;
    ulong terminal;
    flow_route(packet, flows, offset, length, terminal);
    for (ulong index = 0; index < length; ++index) {
        ulong link = routes[offset + index];
        if (links[link * LINK_WORDS] == node) {
            egress = link;
            return true;
        }
    }
    if (terminal == node) {
        egress = NONE;
        return true;
    }
    return false;
}

__device__ __forceinline__ bool packet_remote_target(
    const ulong *packet,
    ulong egress,
    const ulong *flows,
    const ulong *routes,
    const ulong *links,
    ulong &target
) {
    ulong offset;
    ulong length;
    ulong terminal;
    flow_route(packet, flows, offset, length, terminal);
    for (ulong index = 0; index < length; ++index) {
        if (routes[offset + index] == egress) {
            if (index + 1 < length) {
                ulong next = routes[offset + index + 1];
                target = links[next * LINK_WORDS];
            } else {
                target = terminal;
            }
            return true;
        }
    }
    return false;
}

// P15: the mechanisms build's copies, where RoCE data (kind 7) also rides the forward route. The
// plain build keeps the originals above unchanged.
__device__ __forceinline__ bool flow_route_mechanisms(
    const ulong *packet,
    const ulong *flows,
    ulong &offset,
    ulong &length,
    ulong &terminal
) {
    ulong flow_base = packet[PK_FLOW] * FLOW_WORDS;
    ulong kind = packet[PK_KIND] & PK_KIND_MASK;
    if (kind == DATA_PACKET || kind == TCP_DATA_PACKET || kind == ROCE_DATA_PACKET) {
        offset = flows[flow_base + 2];
        length = flows[flow_base + 3];
        terminal = flows[flow_base + 1];
    } else {
        offset = flows[flow_base + 4];
        length = flows[flow_base + 5];
        terminal = flows[flow_base];
    }
    return true;
}

__device__ __forceinline__ bool packet_egress_mechanisms(
    ulong node,
    const ulong *packet,
    const ulong *flows,
    const ulong *routes,
    const ulong *links,
    ulong &egress
) {
    ulong offset;
    ulong length;
    ulong terminal;
    flow_route_mechanisms(packet, flows, offset, length, terminal);
    for (ulong index = 0; index < length; ++index) {
        ulong link = routes[offset + index];
        if (links[link * LINK_WORDS] == node) {
            egress = link;
            return true;
        }
    }
    if (terminal == node) {
        egress = NONE;
        return true;
    }
    return false;
}

__device__ __forceinline__ bool packet_remote_target_mechanisms(
    const ulong *packet,
    ulong egress,
    const ulong *flows,
    const ulong *routes,
    const ulong *links,
    ulong &target
) {
    ulong offset;
    ulong length;
    ulong terminal;
    flow_route_mechanisms(packet, flows, offset, length, terminal);
    for (ulong index = 0; index < length; ++index) {
        if (routes[offset + index] == egress) {
            if (index + 1 < length) {
                ulong next = routes[offset + index + 1];
                target = links[next * LINK_WORDS];
            } else {
                target = terminal;
            }
            return true;
        }
    }
    return false;
}

__device__ __forceinline__ void packet_clear(ulong *packet) {
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        packet[word] = 0;
    }
}

__device__ __forceinline__ bool allocate_tcp_payload(
    ulong node,
    ulong *node_state,
    const ulong *params,
    ulong &payload
) {
    ulong node_base = node * NODE_WORDS;
    ulong sequence = node_state[node_base + N_NEXT_PAYLOAD];
    if (sequence == NONE || sequence > (NONE - node) / params[P_NODE_COUNT]) {
        return false;
    }
    payload = sequence * params[P_NODE_COUNT] + node;
    node_state[node_base + N_NEXT_PAYLOAD] = sequence + 1;
    return true;
}

__device__ __forceinline__ void tcp_record_copy(
    const ulong *packet,
    ulong *target
) {
    target[0] = packet[PK_ID];
    target[1] = packet[PK_SIZE];
    target[2] = packet[PK_META_0];
    target[3] = packet[PK_META_1];
    target[4] = packet[PK_META_2];
}

// Absolute word index of logical ledger record `logical`. Logical order — the canonical order the
// readback decodes and the frozen hashes cover — is unchanged by the ring; only the physical slot
// moves. `head + logical <= 2 * capacity - 1` at every call site, so one conditional subtraction
// is a complete modulo.
__device__ __forceinline__ ulong tcp_ledger_slot(
    ulong offset,
    ulong capacity,
    ulong head,
    ulong logical
) {
    ulong span = capacity == 0 ? 1 : capacity;
    ulong physical = head + logical;
    if (physical >= span) {
        physical -= span;
    }
    return offset + physical * TCP_LEDGER_RECORD_WORDS;
}

// First logical index whose sequence is >= `sequence`, by binary search over the ring window.
//
// Equivalent to the pre-ring linear scan: the ledger is strictly ascending in sequence and
// duplicate-free, because inserts replace on an exact sequence match and a partial cumulative ACK
// re-keys the head record to an acknowledgement that stays below the next record's start.
__device__ __forceinline__ ulong tcp_ledger_lower_bound(
    ulong offset,
    ulong capacity,
    ulong head,
    ulong count,
    ulong sequence,
    const ulong *tcp_state
) {
    ulong low = 0;
    ulong high = count;
    while (low < high) {
        ulong mid = low + (high - low) / 2;
        if (tcp_state[tcp_ledger_slot(offset, capacity, head, mid) + 2] < sequence) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    return low;
}

__device__ __forceinline__ bool tcp_ledger_find(
    ulong flow,
    ulong sequence,
    const ulong *params,
    const ulong *tcp_state,
    ulong &record
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + SOURCE_FLOW_ROW(flow, params) * TCP_LEDGER_META_WORDS;
    ulong offset = tcp_state[meta];
    ulong capacity = tcp_state[meta + 1];
    ulong count = tcp_state[meta + 2];
    ulong head = tcp_state[meta + TCP_LEDGER_META_HEAD];
    ulong index = tcp_ledger_lower_bound(offset, capacity, head, count, sequence, tcp_state);
    if (index < count) {
        ulong candidate = tcp_ledger_slot(offset, capacity, head, index);
        if (tcp_state[candidate + 2] == sequence) {
            record = candidate;
            return true;
        }
    }
    return false;
}

__device__ __forceinline__ bool tcp_ledger_insert(
    ulong flow,
    const ulong *packet,
    ulong *error,
    const ulong *params,
    ulong *tcp_state
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + SOURCE_FLOW_ROW(flow, params) * TCP_LEDGER_META_WORDS;
    ulong offset = tcp_state[meta];
    ulong capacity = tcp_state[meta + 1];
    ulong count = tcp_state[meta + 2];
    ulong head = tcp_state[meta + TCP_LEDGER_META_HEAD];
    ulong sequence = packet[PK_META_0];
    ulong insertion = tcp_ledger_lower_bound(offset, capacity, head, count, sequence, tcp_state);
    if (insertion < count) {
        ulong existing = tcp_ledger_slot(offset, capacity, head, insertion);
        if (tcp_state[existing + 2] == sequence) {
            if (tcp_state[existing + 1] != packet[PK_SIZE]) {
                set_semantic_error(error, 40, NONE);
                return false;
            }
            // Mutation site R1: in-place replace. Count, head and high-water are unchanged.
            tcp_record_copy(packet, tcp_state + existing);
            return true;
        }
    }
    if (count >= capacity) {
        set_capacity_error(error, ARENA_TCP_SEGMENT_LEDGER, flow, capacity, count + 1);
        return false;
    }
    ulong target;
    if (insertion == count) {
        // Mutation site R2: monotone append, O(1). This is the frontier's hot path.
        target = tcp_ledger_slot(offset, capacity, head, count);
    } else if (insertion == 0) {
        // Mutation site R3: prefix insert retreats the head, O(1).
        ulong retreated = (head == 0 ? capacity : head) - 1;
        tcp_state[meta + TCP_LEDGER_META_HEAD] = retreated;
        target = offset + retreated * TCP_LEDGER_RECORD_WORDS;
    } else {
        // Mutation site R4: interior insert still shifts, but inside the ring window.
        for (ulong index = count; index > insertion; --index) {
            ulong destination = tcp_ledger_slot(offset, capacity, head, index);
            ulong source = tcp_ledger_slot(offset, capacity, head, index - 1);
            for (uint word = 0; word < TCP_LEDGER_RECORD_WORDS; ++word) {
                tcp_state[destination + word] = tcp_state[source + word];
            }
        }
        target = tcp_ledger_slot(offset, capacity, head, insertion);
    }
    tcp_record_copy(packet, tcp_state + target);
    // Mutation site R5: the only site that raises `count`, hence the only site that can raise the
    // high-water word. High-water is a max over a deterministic execution, so it is pure state.
    ulong grown = count + 1;
    tcp_state[meta + 2] = grown;
    if (grown > tcp_state[meta + TCP_LEDGER_META_HIGH_WATER]) {
        tcp_state[meta + TCP_LEDGER_META_HIGH_WATER] = grown;
    }
    return true;
}

__device__ __forceinline__ bool tcp_ledger_acknowledge(
    ulong flow,
    ulong acknowledgment,
    ulong *error,
    const ulong *params,
    ulong *tcp_state
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + SOURCE_FLOW_ROW(flow, params) * TCP_LEDGER_META_WORDS;
    ulong offset = tcp_state[meta];
    ulong capacity = tcp_state[meta + 1];
    ulong count = tcp_state[meta + 2];
    ulong head = tcp_state[meta + TCP_LEDGER_META_HEAD];
    ulong keep = 0;
    while (keep < count) {
        ulong record = tcp_ledger_slot(offset, capacity, head, keep);
        ulong sequence = tcp_state[record + 2];
        ulong size = tcp_state[record + 1];
        if (sequence > NONE - size) {
            set_semantic_error(error, 42, NONE);
            return false;
        }
        if (sequence + size > acknowledgment) {
            break;
        }
        keep += 1;
    }
    if (keep < count) {
        ulong first = tcp_ledger_slot(offset, capacity, head, keep);
        ulong sequence = tcp_state[first + 2];
        if (sequence < acknowledgment) {
            ulong acknowledged = acknowledgment - sequence;
            if (acknowledged < tcp_state[first + 1]) {
                // Mutation site R6: partial cumulative ACK re-keys the head record in place.
                tcp_state[first + 1] -= acknowledged;
                tcp_state[first + 2] = acknowledgment;
            } else {
                keep += 1;
            }
        }
    }
    // Mutation site R7: prefix removal advances the head. The O(n) compaction this replaces was
    // the whole reason the ring conversion was folded into T20i.
    ulong span = capacity == 0 ? 1 : capacity;
    ulong advanced = head + keep;
    if (advanced >= span) {
        advanced -= span;
    }
    tcp_state[meta + TCP_LEDGER_META_HEAD] = advanced;
    tcp_state[meta + 2] = count - keep;
    return true;
}

__device__ __forceinline__ bool tcp_receive_range(
    ulong flow,
    ulong start,
    ulong end,
    ulong *error,
    const ulong *params,
    ulong *tcp_state
) {
    ulong row = params[P_TCP_RECEIVER_OFFSET] + TARGET_FLOW_ROW(flow, params) * TCP_RECEIVER_WORDS;
    ulong next = tcp_state[row + 3];
    if (end <= start || end <= next) {
        return true;
    }
    ulong offset = tcp_state[row + 4];
    ulong capacity = tcp_state[row + 5];
    ulong count = tcp_state[row + 6];
    if (count >= capacity) {
        set_capacity_error(error, ARENA_TCP_RECEIVER, flow, capacity, count + 1);
        return false;
    }
    ulong insertion = count;
    while (insertion != 0) {
        ulong previous = insertion - 1;
        ulong previous_start = tcp_state[offset + previous * 2];
        ulong previous_end = tcp_state[offset + previous * 2 + 1];
        if (previous_start < start || (previous_start == start && previous_end <= end)) {
            break;
        }
        tcp_state[offset + insertion * 2] = previous_start;
        tcp_state[offset + insertion * 2 + 1] = previous_end;
        insertion = previous;
    }
    tcp_state[offset + insertion * 2] = start;
    tcp_state[offset + insertion * 2 + 1] = end;
    count += 1;

    ulong merged = 0;
    for (ulong index = 0; index < count; ++index) {
        ulong range_start = tcp_state[offset + index * 2];
        ulong range_end = tcp_state[offset + index * 2 + 1];
        if (merged != 0 && range_start <= tcp_state[offset + (merged - 1) * 2 + 1]) {
            tcp_state[offset + (merged - 1) * 2 + 1] =
                max(tcp_state[offset + (merged - 1) * 2 + 1], range_end);
        } else {
            tcp_state[offset + merged * 2] = range_start;
            tcp_state[offset + merged * 2 + 1] = range_end;
            merged += 1;
        }
    }
    ulong kept = 0;
    for (ulong index = 0; index < merged; ++index) {
        ulong range_start = tcp_state[offset + index * 2];
        ulong range_end = tcp_state[offset + index * 2 + 1];
        if (range_start <= next) {
            next = max(next, range_end);
        } else {
            tcp_state[offset + kept * 2] = range_start;
            tcp_state[offset + kept * 2 + 1] = range_end;
            kept += 1;
        }
    }
    tcp_state[row + 3] = next;
    tcp_state[row + 6] = kept;
    return true;
}

template <bool MECHANISMS>
__device__ __forceinline__ bool tcp_enqueue_attempt(
    ulong node,
    ulong flow,
    ulong sequence,
    ulong size_bytes,
    ulong now_ns,
    bool retransmission,
    const ulong *parent,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *tcp_state
) {
    ulong payload;
    if (!allocate_tcp_payload(node, node_state, params, payload)) {
        set_semantic_error(error, 44, node);
        return false;
    }
    ulong packet[EVENT_WORDS];
    packet_clear(packet);
    packet[E_TIME] = parent[E_TIME];
    packet[E_PHASE] = 1;
    packet[PK_ID] = payload;
    packet[PK_FLOW] = flow;
    packet[PK_SIZE] = size_bytes;
    packet[PK_KIND] = TCP_DATA_PACKET;
    packet[PK_META_0] = sequence;
    packet[PK_META_1] = now_ns;
    packet[PK_META_2] = ulong(retransmission);
    if (!tcp_ledger_insert(flow, packet, error, params, tcp_state) ||
        !source_queue_insert<MECHANISMS>(node, packet, error, queue_meta, queue_records) ||
        !record_sourced(node, packet, error, params, summary, observation_meta, observed)) {
        return false;
    }
    ulong generator = SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    generators[generator + G_TCP_LAST_ATTEMPT] = payload;
    if (!retransmission) {
        if (generators[generator + G_PACKETS] == NONE ||
            generators[generator + G_BYTES] > NONE - size_bytes) {
            set_semantic_error(error, 45, node);
            return false;
        }
        generators[generator + G_PACKETS] += 1;
        generators[generator + G_BYTES] += size_bytes;
    }
    ulong node_base = node * NODE_WORDS;
    if (node_state[node_base + N_COUNTER_0] == NONE) {
        set_semantic_error(error, 46, node);
        return false;
    }
    node_state[node_base + N_COUNTER_0] += 1;
    return true;
}

template <bool MECHANISMS>
__device__ __forceinline__ bool prepare_tcp_attempts(
    ulong node,
    ulong flow,
    const ulong *parent,
    bool retransmit,
    ulong retransmit_sequence,
    bool fill_window,
    bool preserve_scheduled_send,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *tcp_state
) {
    ulong generator = SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (retransmit && retransmit_sequence < generators[generator + G_TCP_TOTAL]) {
        ulong record;
        if (!tcp_ledger_find(flow, retransmit_sequence, params, tcp_state, record)) {
            set_semantic_error(error, 47, node);
            return false;
        }
        ulong size = tcp_state[record + 1];
        if (!tcp_enqueue_attempt<MECHANISMS>(
            node, flow, retransmit_sequence, size, parent[E_TIME], true, parent, error,
            params, node_state, generators, queue_meta, queue_records, summary,
            observation_meta, observed, tcp_state
        )) {
            return false;
        }
    }

    if (fill_window) {
        while (true) {
            ulong cwnd = controller_cwnd_bytes(generators + generator + G_CONTROL);
            ulong flight = generators[generator + G_TCP_FLIGHT];
            ulong allowance = cwnd > flight ? cwnd - flight : 0;
            ulong sequence = generators[generator + G_TCP_NEXT];
            ulong total = generators[generator + G_TCP_TOTAL];
            if (allowance == 0 || sequence >= total) {
                break;
            }
            ulong size = min(min(generators[generator + G_TCP_MSS], total - sequence), allowance);
            if (size == 0 || sequence > NONE - size || flight > NONE - size) {
                set_semantic_error(error, 48, node);
                return false;
            }
            generators[generator + G_TCP_NEXT] = sequence + size;
            generators[generator + G_TCP_FLIGHT] = flight + size;
            if (!tcp_enqueue_attempt<MECHANISMS>(
                node, flow, sequence, size, parent[E_TIME], false, parent, error, params,
                node_state, generators, queue_meta, queue_records, summary, observation_meta,
                observed, tcp_state
            )) {
                return false;
            }
        }
    }

    generators[generator + G_OUTSTANDING] = generators[generator + G_TCP_FLIGHT];
    generators[generator + G_UNACKNOWLEDGED] = generators[generator + G_TCP_FLIGHT];
    if (!preserve_scheduled_send) {
        generators[generator + G_STATUS] =
            generators[generator + G_TCP_HIGHEST_ACK] >= generators[generator + G_TCP_TOTAL] ? 2 : 1;
    }

    bool install_timer = !preserve_scheduled_send &&
        generators[generator + G_TCP_TIMER_ACTIVE] == 0 &&
        generators[generator + G_TCP_FLIGHT] != 0;
    if (install_timer) {
        if (generators[generator + G_TCP_TIMER_GENERATION] == NONE) {
            set_semantic_error(error, 49, node);
            return false;
        }
        ulong deadline;
        if (!checked_add(parent[E_TIME], generators[generator + G_TCP_RTO], deadline)) {
            set_semantic_error(error, 50, node);
            return false;
        }
        generators[generator + G_TCP_TIMER_GENERATION] += 1;
        generators[generator + G_TCP_TIMER_ACTIVE] = 1;
        generators[generator + G_TCP_TIMER_ATTEMPT] = generators[generator + G_TCP_LAST_ATTEMPT];
        generators[generator + G_TCP_TIMER_SEQUENCE] = generators[generator + G_TCP_HIGHEST_ACK];
        generators[generator + G_TCP_TIMER_DEADLINE] = deadline;
        generators[generator + G_TCP_TIMER_STORED_GENERATION] =
            generators[generator + G_TCP_TIMER_GENERATION];
        generators[generator + G_TCP_TIMER_RTO] = generators[generator + G_TCP_RTO];
        ulong timer_packet[EVENT_WORDS];
        packet_clear(timer_packet);
        timer_packet[PK_ID] = generators[generator + G_TCP_LAST_ATTEMPT];
        timer_packet[PK_FLOW] = flow;
        timer_packet[PK_KIND] = TCP_DATA_PACKET;
        if (!emit_child(
            node, parent, node, RETRANSMISSION_TIMEOUT, deadline, timer_packet, error, params,
            node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state,
            stream_records,
            tcp_state)) {
            return false;
        }
    }

    ulong node_base = node * NODE_WORDS;
    if (queue_meta[node * QUEUE_META_WORDS + 3] != 0 &&
        node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0) {
        ulong ready[EVENT_WORDS];
        if (!queue_front(node, queue_meta, queue_records, ready)) {
            set_semantic_error(error, 51, node);
            return false;
        }
        node_state[node_base + N_READY_PENDING] = 1;
        return emit_child(
            node, parent, node, TX_READY, parent[E_TIME], ready, error, params, node_state,
            fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
            tcp_state);
    }
    return true;
}

// ---------------------------------------------------------------------------------------------
// DCQCN: the Mellanox-form reaction point (P16) and the notification point. Transliterated from
// `executor/src/dcqcn.rs` (`DcqcnController`) and the scalar drivers `host_dcqcn_{data,cnp}_arrival`
// and `host_dcqcn_pacing_timer`, word for word with `cuda_kernels.cu`. The controller has no timer
// event: `dcqcn_materialize` applies the due rate-increase and rate-decrease instants before an
// exclusive bound, alpha ticks are applied where alpha is read, and an instant at NONE never fires.
// Alpha is Q63; every step is u64 arithmetic with one 64x64 high product (`__umul64hi`).
//
// Register gate (P14 Lane B T2, the D5 SASS gate): the three controller transitions
// (`dcqcn_materialize`, `dcqcn_on_feedback`, `dcqcn_settle`) stay out of line; the drivers inline.
// ---------------------------------------------------------------------------------------------

// floor(a * b / 2^63) for a, b <= 2^63.
__device__ __forceinline__ ulong dcqcn_mul_shr63(ulong a, ulong b) {
    return (__umul64hi(a, b) << 1) | ((a * b) >> 63);
}

__device__ __forceinline__ ulong dcqcn_increase_due(const ulong *row) {
    return (row[G_DCQCN_STATE] & DCQCN_INCREASE_ARMED_BIT) != 0 ? row[G_DCQCN_NEXT_INCREASE] : NONE;
}

__device__ __forceinline__ ulong dcqcn_decrease_due(const ulong *row) {
    return (row[G_DCQCN_STATE] & DCQCN_DECREASE_PENDING_BIT) != 0 ? row[G_DCQCN_NEXT_DECREASE] : NONE;
}

// `DcqcnController::due_ns`.
__device__ __forceinline__ ulong dcqcn_due(const ulong *row) {
    return min(dcqcn_increase_due(row), dcqcn_decrease_due(row));
}

// `alpha_through`: every alpha tick with time <= `time`.
__device__ __forceinline__ void dcqcn_alpha_through(ulong *row, ulong time) {
    ulong next = row[G_DCQCN_NEXT_ALPHA];
    if (next > time || next == NONE) {
        return;
    }
    ulong interval = row[G_DCQCN_ALPHA_INTERVAL];
    ulong ticks = (time - next) / interval + 1;
    ulong g = row[G_DCQCN_G];
    ulong retained = DCQCN_ALPHA_ONE - g;
    ulong state = row[G_DCQCN_STATE];
    ulong alpha = dcqcn_mul_shr63(retained, row[G_DCQCN_ALPHA]);
    if ((state & DCQCN_ALPHA_PENDING_BIT) != 0) {
        alpha += g;
    }
    row[G_DCQCN_STATE] = state & ~DCQCN_ALPHA_PENDING_BIT;
    for (ulong remaining = ticks - 1; remaining != 0 && alpha != 0; --remaining) {
        alpha = dcqcn_mul_shr63(retained, alpha);
    }
    row[G_DCQCN_ALPHA] = alpha;
    // next + ticks * interval, saturating at NONE.
    ulong span = ticks * interval;
    row[G_DCQCN_NEXT_ALPHA] = __umul64hi(ticks, interval) != 0 || span > NONE - next ? NONE : next + span;
}

// `decrease_check` at an instant where a decrease is pending.
__device__ __forceinline__ void dcqcn_decrease_check(ulong *row, ulong time) {
    row[G_DCQCN_NEXT_DECREASE] = saturating_add_u64(time, row[G_DCQCN_DECREASE_INTERVAL]);
    ulong state = row[G_DCQCN_STATE];
    ulong current = row[G_DCQCN_CURRENT_RATE];
    if ((row[G_DCQCN_STEPS_CLAMP] & DCQCN_CLAMP_BIT) != 0 || (state & DCQCN_STAGE_MASK) != 0) {
        row[G_DCQCN_TARGET_RATE] = current;
    }
    ulong alpha = row[G_DCQCN_ALPHA];
    // R - ceil(R * alpha / 2^64) = floor(R * (1 - alpha / 2)).
    ulong reduction = __umul64hi(current, alpha) + ((current * alpha) != 0 ? 1ul : 0ul);
    row[G_DCQCN_CURRENT_RATE] = max(current - reduction, row[G_DCQCN_MIN_RATE]);
    row[G_DCQCN_STATE] = (state & ~(DCQCN_STAGE_MASK | DCQCN_DECREASE_PENDING_BIT)) |
        DCQCN_INCREASE_ARMED_BIT;
    row[G_DCQCN_NEXT_INCREASE] = saturating_add_u64(time, row[G_DCQCN_INCREASE_INTERVAL]);
}

// `increase_fire`.
__device__ __forceinline__ void dcqcn_increase_fire(ulong *row, ulong time) {
    row[G_DCQCN_NEXT_INCREASE] = saturating_add_u64(time, row[G_DCQCN_INCREASE_INTERVAL]);
    ulong state = row[G_DCQCN_STATE];
    ulong stage = state & DCQCN_STAGE_MASK;
    ulong steps = row[G_DCQCN_STEPS_CLAMP] & DCQCN_STAGE_MASK;
    if (stage >= steps) {
        ulong step = stage == steps ? row[G_DCQCN_ADDITIVE_RATE] : row[G_DCQCN_HYPER_RATE];
        row[G_DCQCN_TARGET_RATE] =
            min(saturating_add_u64(row[G_DCQCN_TARGET_RATE], step), row[G_DCQCN_MAX_RATE]);
    }
    row[G_DCQCN_CURRENT_RATE] = (row[G_DCQCN_CURRENT_RATE] >> 1) + (row[G_DCQCN_TARGET_RATE] >> 1);
    if (stage <= steps) {
        row[G_DCQCN_STATE] = state + 1;
    }
}

// `DcqcnController::materialize`: every rate-increase and rate-decrease instant before `bound`,
// increase first at equal time, with the alpha ticks each cut reads.
__device__ __noinline__ void dcqcn_materialize(ulong *row, ulong bound) {
    while (true) {
        ulong increase = dcqcn_increase_due(row);
        ulong decrease = dcqcn_decrease_due(row);
        if (min(increase, decrease) >= bound) {
            return;
        }
        if (increase <= decrease) {
            dcqcn_increase_fire(row, increase);
        } else {
            dcqcn_alpha_through(row, decrease);
            dcqcn_decrease_check(row, decrease);
        }
    }
}

// The first instant of the decrease grid at or after `time`.
__device__ __forceinline__ ulong dcqcn_first_decrease_at_or_after(const ulong *row, ulong time) {
    ulong anchor = row[G_DCQCN_NEXT_DECREASE];
    if (anchor >= time || anchor == NONE) {
        return anchor;
    }
    ulong interval = row[G_DCQCN_DECREASE_INTERVAL];
    ulong span = time - anchor;
    ulong steps = span / interval + (span % interval != 0 ? 1ul : 0ul);
    ulong offset = steps * interval;
    return __umul64hi(steps, interval) != 0 || offset > NONE - anchor ? NONE : anchor + offset;
}

// `DcqcnController::on_feedback`: a CNP, or an ACK or NACK carrying the ECN echo, at `now`.
__device__ __noinline__ void dcqcn_on_feedback(ulong *row, ulong now) {
    ulong state = row[G_DCQCN_STATE];
    if ((state & DCQCN_ARMED_BIT) == 0) {
        row[G_DCQCN_ALPHA] = DCQCN_ALPHA_ONE;
        row[G_DCQCN_STATE] = (state & ~DCQCN_ALPHA_PENDING_BIT) | DCQCN_ARMED_BIT |
            DCQCN_DECREASE_PENDING_BIT;
        row[G_DCQCN_NEXT_ALPHA] = saturating_add_u64(now, row[G_DCQCN_ALPHA_INTERVAL]);
        row[G_DCQCN_NEXT_DECREASE] =
            saturating_add_u64(saturating_add_u64(now, row[G_DCQCN_DECREASE_INTERVAL]), 1);
        return;
    }
    dcqcn_materialize(row, now);
    if (now != 0) {
        dcqcn_alpha_through(row, now - 1);
    }
    state = row[G_DCQCN_STATE] | DCQCN_ALPHA_PENDING_BIT;
    if ((state & DCQCN_DECREASE_PENDING_BIT) == 0) {
        state |= DCQCN_DECREASE_PENDING_BIT;
        row[G_DCQCN_NEXT_DECREASE] = dcqcn_first_decrease_at_or_after(row, now);
    }
    row[G_DCQCN_STATE] = state;
}

// `DcqcnController::settle`: the freeze at the transition that completes the flow.
__device__ __noinline__ void dcqcn_settle(ulong *row, ulong bound) {
    if ((row[G_DCQCN_STATE] & DCQCN_ARMED_BIT) == 0) {
        return;
    }
    dcqcn_materialize(row, bound);
    if (bound != 0) {
        dcqcn_alpha_through(row, bound - 1);
    }
    row[G_DCQCN_NEXT_DECREASE] = dcqcn_first_decrease_at_or_after(row, bound);
}

// A transition's due instants (`scalar::dcqcn_materialize`): one comparison when nothing is due.
__device__ __forceinline__ void dcqcn_materialize_if_due(ulong *row, bool frozen, ulong bound) {
    if (!frozen && dcqcn_due(row) < bound) {
        dcqcn_materialize(row, bound);
    }
}

// Predict the pending tick without accruing credit. DCQCN uses a unit denominator.
__device__ __forceinline__ ulong dcqcn_tick_status(const ulong *row, ulong size) {
    ulong tick_low, tick_high, cost_low, cost_high, credit_low, credit_high;
    u128_from_mul_u64(row[G_RATE_NUMERATOR], row[G_RATE_INTERVAL], tick_low, tick_high);
    u128_from_mul_u64(size, 8ul * DCQCN_SCALE, cost_low, cost_high);
    bool scheduled = u128_add(
            row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
            credit_low, credit_high) &&
        u128_at_least(credit_low, credit_high, cost_low, cost_high);
    return scheduled ? 0 : 1;
}

// `host_dcqcn_pacing_timer`: the T25 rate tick paced at the controller's current rate. The
// controller's due instants at or before the tick apply first (bound now + 1), and the tick that
// finishes or stops the flow freezes the controller (P16 rulings D2 and D11).
__device__ __forceinline__ bool dcqcn_pacing_timer(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    ulong status = row[G_STATUS];
    if ((status != 0 && status != 1) || row[G_PAYLOAD] != event[E_PAYLOAD] ||
        row[G_DEPARTURE] != event[E_TIME]) {
        return true;
    }
    ulong bound = saturating_add_u64(event[E_TIME], 1);
    dcqcn_materialize_if_due(row, false, bound);
    ulong scale_low;
    ulong scale_high;
    ulong tick_low;
    ulong tick_high;
    ulong cost_low;
    ulong cost_high;
    u128_from_mul_u64(row[G_RATE_DENOMINATOR], 1000000000ul, scale_low, scale_high);
    u128_from_mul_u64(row[G_DCQCN_CURRENT_RATE], row[G_RATE_INTERVAL], tick_low, tick_high);
    if (!u128_mul(event[PK_SIZE] << 3, event[PK_SIZE] >> 61, scale_low, scale_high,
            cost_low, cost_high)) {
        set_semantic_error(error, 62, node);
        return false;
    }
    ulong credit_low;
    ulong credit_high;
    if (!u128_add(row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
            credit_low, credit_high)) {
        set_semantic_error(error, 62, node);
        return false;
    }
    bool emitted = u128_at_least(credit_low, credit_high, cost_low, cost_high);
    if (emitted) {
        u128_sub(credit_low, credit_high, cost_low, cost_high, credit_low, credit_high);
        if (row[G_PACKETS] == NONE || row[G_BYTES] > NONE - event[PK_SIZE] ||
            node_state[node_base + N_COUNTER_0] == NONE) {
            set_semantic_error(error, 62, node);
            return false;
        }
        row[G_PACKETS] += 1;
        row[G_BYTES] += event[PK_SIZE];
        node_state[node_base + N_COUNTER_0] += 1;
    }
    row[G_RATE_CREDIT_LOW] = credit_low;
    row[G_RATE_CREDIT_HIGH] = credit_high;
    row[G_RATE_NUMERATOR] = row[G_DCQCN_CURRENT_RATE];

    bool finished = row[G_BYTES] >= row[G_RATE_TOTAL];
    ulong candidate = 0;
    if (!finished && !checked_add(event[E_TIME], row[G_RATE_INTERVAL], candidate)) {
        set_semantic_error(error, 62, node);
        return false;
    }
    if (!finished && candidate <= params[P_STOP_TIME]) {
        ulong payload = event[PK_ID];
        ulong size = event[PK_SIZE];
        if (emitted) {
            if (!allocate_tcp_payload(node, node_state, params, payload)) {
                set_semantic_error(error, 62, node);
                return false;
            }
            size = min(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL] - row[G_BYTES]);
        }
        row[G_STATUS] = dcqcn_tick_status(row, size);
        row[G_DEPARTURE] = candidate;
        row[G_PAYLOAD] = payload;
        ulong next_packet[EVENT_WORDS];
        packet_clear(next_packet);
        next_packet[PK_ID] = payload;
        next_packet[PK_FLOW] = flow;
        next_packet[PK_SIZE] = size;
        next_packet[PK_KIND] = DATA_PACKET;
        if (!emit_child(
                node, event, node, PACING_TIMER, candidate, next_packet, error, params,
                node_state, fel_meta, fel_records, remote_meta, remote_staging,
                stream_state, stream_records, tcp_state)) {
            return false;
        }
    } else {
        row[G_STATUS] = finished ? 2 : 3;
        if (!finished) {
            row[G_DEPARTURE] = candidate;
        }
        dcqcn_settle(row, bound);
    }
    if (!emitted) {
        return true;
    }
    ulong sourced_packet[EVENT_WORDS];
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        sourced_packet[word] = event[word];
    }
    sourced_packet[E_PHASE] = 1;
    if (!source_queue_insert<true>(node, sourced_packet, error, queue_meta, queue_records) ||
        !record_sourced(node, event, error, params, summary, observation_meta, observed)) {
        return false;
    }
    if (node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0) {
        node_state[node_base + N_READY_PENDING] = 1;
        return emit_child(
            node, event, node, TX_READY, event[E_TIME], event, error, params,
            node_state, fel_meta, fel_records, remote_meta, remote_staging,
            stream_state, stream_records, tcp_state);
    }
    return true;
}

// `host_dcqcn_cnp_arrival`: a feedback of the Mellanox-form controller, ignored once the flow has
// finished or stopped (its controller is frozen, P16 ruling D11).
__device__ __forceinline__ bool dcqcn_cnp_arrival(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *generators,
    const ulong *flows,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *arrivals
) {
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        row[G_VALID] == 0 || row[G_OWNER] != node || row[G_FEEDBACK] == NONE) {
        set_semantic_error(error, 66, node);
        return false;
    }
    row[G_FEEDBACK] += 1;
    if (row[G_KIND] != GENERATOR_KIND_DCQCN) {
        set_semantic_error(error, 67, node);
        return false;
    }
    if (row[G_STATUS] == 0 || row[G_STATUS] == 1) {
        dcqcn_on_feedback(row, event[E_TIME]);
        if (row[G_RATE_NUMERATOR] != row[G_DCQCN_CURRENT_RATE]) {
            row[G_RATE_NUMERATOR] = row[G_DCQCN_CURRENT_RATE];
            ulong size = min(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL] - row[G_BYTES]);
            row[G_STATUS] = dcqcn_tick_status(row, size);
        }
    }
    return record_arrival(
        node, event, 3, error, params, summary, observation_meta, observed, arrivals);
}

// `host_dcqcn_data_arrival`: delivery at the notification point, which sources one CNP for a CE
// packet once the per-flow CNP interval has elapsed. The CNP is ordinary reverse-route feedback.
__device__ __forceinline__ bool dcqcn_data_arrival(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *arrivals,
    ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong *receiver = tcp_state + params[P_TCP_RECEIVER_OFFSET] +
        TARGET_FLOW_ROW(event[PK_FLOW], params) * TCP_RECEIVER_WORDS;
    if (node_state[node_base + N_COUNTER_2] == NONE) {
        set_semantic_error(error, 68, node);
        return false;
    }
    node_state[node_base + N_COUNTER_2] += 1;
    ulong earliest;
    bool interval_open = receiver[0] == DCQCN_RECEIVER_NO_CNP ||
        (checked_add(receiver[DR_LAST_CNP], receiver[DR_CNP_INTERVAL], earliest) &&
            event[E_TIME] >= earliest);
    if ((event[PK_KIND] & PK_ECN_FLAG) == 0 || !interval_open) {
        return record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals);
    }
    ulong payload;
    if (!allocate_tcp_payload(node, node_state, params, payload) ||
        node_state[node_base + N_COUNTER_0] == NONE) {
        set_semantic_error(error, 69, node);
        return false;
    }
    node_state[node_base + N_COUNTER_0] += 1;
    receiver[0] = DCQCN_RECEIVER_LAST_CNP;
    receiver[DR_LAST_CNP] = event[E_TIME];
    bool schedule_ready = node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0;
    if (schedule_ready) {
        node_state[node_base + N_READY_PENDING] = 1;
    }
    if (!record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    ulong cnp[EVENT_WORDS];
    packet_clear(cnp);
    cnp[E_TIME] = event[E_TIME];
    cnp[E_PHASE] = 1;
    cnp[PK_ID] = payload;
    cnp[PK_FLOW] = event[PK_FLOW];
    cnp[PK_SIZE] = receiver[DR_CNP_SIZE];
    cnp[PK_KIND] = DCQCN_CNP_PACKET;
    cnp[PK_META_0] = event[PK_ID];
    if (!source_queue_insert<true>(node, cnp, error, queue_meta, queue_records) ||
        !record_sourced(node, cnp, error, params, summary, observation_meta, observed)) {
        return false;
    }
    if (!schedule_ready) {
        return true;
    }
    return emit_child(
        node, event, node, TX_READY, event[E_TIME], cnp, error, params, node_state,
        fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
        tcp_state);
}

// ---------------------------------------------------------------------------------------------
// PFC per-priority link pause (P14 Lane B T4). Transliterated from the scalar switch paths:
// `switch_pfc_remote_arrival`, the PFC arms of `switch_remote_arrival` (overflow drop, XOFF),
// `switch_tx_ready` (first-unpaused selection, XON on dequeue), `switch_tx_complete` and
// `emit_pfc_frame`. Semantics are the T25 ones: edge-triggered XOFF/XON, no timed pause.
//
// Every PFC word of an LP's queue row is owned by that LP: the pause bitsets are written only by
// the controlled upstream LP on frame arrival, and each ingress record only by the downstream LP
// that monitors it. The flow-priority table is immutable image data.
// ---------------------------------------------------------------------------------------------

// The LP's PFC queue row, or NONE when the image or this queue carries no PFC state.
__device__ __forceinline__ ulong pfc_queue_row(
    ulong node,
    const ulong *params,
    const ulong *scheduler_state
) {
    ulong region = params[P_PFC_OFFSET];
    return region == NONE ? NONE : scheduler_state[region + node];
}

// Scalar `PfcQueueState::is_paused`: some controller still asserts pause for the priority.
__device__ __forceinline__ bool pfc_priority_paused(
    ulong row,
    ulong priority,
    const ulong *scheduler_state
) {
    ulong words = scheduler_state[row + 2];
    ulong base = scheduler_state[row + 3] + priority * words;
    for (ulong word = 0; word < words; ++word) {
        if (scheduler_state[base + word] != 0) {
            return true;
        }
    }
    return false;
}

__device__ __noinline__ ulong pfc_paused_mask(ulong row, const ulong *scheduler_state) {
    ulong mask = 0;
    for (ulong priority = 0; priority < 8; ++priority) {
        if (pfc_priority_paused(row, priority, scheduler_state)) {
            mask |= 1ul << priority;
        }
    }
    return mask;
}

// Logical position of the first queued packet whose priority is not paused, or NONE.
__device__ __noinline__ ulong pfc_first_eligible(
    ulong node,
    ulong paused_mask,
    const ulong *queue_meta,
    const ulong *queue_records,
    const ulong *params,
    const ulong *scheduler_state
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[meta_base];
    ulong capacity = queue_meta[meta_base + 1];
    ulong head = queue_meta[meta_base + 2];
    ulong count = queue_meta[meta_base + 3];
    for (ulong logical = 0; logical < count; ++logical) {
        ulong record_base = (offset + (head + logical) % max(capacity, 1ul)) * EVENT_WORDS;
        ulong priority =
            pfc_packet_priority(queue_records + record_base, params, scheduler_state);
        if (((paused_mask >> priority) & 1ul) == 0) {
            return logical;
        }
    }
    return NONE;
}

__device__ __forceinline__ void pfc_copy_queue_record(
    ulong node,
    ulong logical,
    const ulong *queue_meta,
    const ulong *queue_records,
    ulong *record
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong physical = (queue_meta[meta_base + 2] + logical) % max(queue_meta[meta_base + 1], 1ul);
    copy_device_to_thread(queue_records, queue_meta[meta_base] + physical, record);
}

// Scalar `packet_incoming_link_at`: the route hop that delivers the packet to this LP.
__device__ __noinline__ ulong packet_incoming_link(
    ulong node,
    const ulong *packet,
    const ulong *flows,
    const ulong *routes,
    const ulong *links
) {
    ulong offset;
    ulong length;
    ulong terminal;
    flow_route_mechanisms(packet, flows, offset, length, terminal);
    for (ulong index = 0; index < length; ++index) {
        ulong target = index + 1 < length
            ? links[routes[offset + index + 1] * LINK_WORDS] : terminal;
        if (target == node) {
            return routes[offset + index];
        }
    }
    return NONE;
}

// The row's ingress monitor for `link` when it controls `priority`, or NONE. A zero XOFF disables
// the priority, which the scalar monitor treats exactly as no monitor.
__device__ __noinline__ ulong pfc_enabled_ingress(
    ulong row,
    ulong link,
    ulong priority,
    const ulong *scheduler_state
) {
    ulong count = scheduler_state[row + 1];
    ulong base = scheduler_state[row + 4];
    for (ulong index = 0; index < count; ++index) {
        ulong ingress = base + index * PFC_INGRESS_WORDS;
        if (scheduler_state[ingress + PI_LINK] == link) {
            return scheduler_state[ingress + PI_XOFF + priority] == 0 ? NONE : ingress;
        }
    }
    return NONE;
}

// `emit_pfc_frame`: a 64-byte control payload whose identity is the emitting LP's next origin
// sequence, delivered on the ingress monitor's reverse control lane after its exact delay.
__device__ __forceinline__ bool emit_pfc_frame(
    ulong node,
    const ulong *parent,
    ulong ingress,
    ulong flow,
    ulong priority,
    ulong pause,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    const ulong *scheduler_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong sequence = node_state[node * NODE_WORDS + N_NEXT_ORIGIN];
    ulong time;
    if (sequence == NONE || sequence > (NONE - node) / params[P_NODE_COUNT] ||
        !checked_add(parent[E_TIME], scheduler_state[ingress + PI_DELAY], time)) {
        set_semantic_error(error, 76, node);
        return false;
    }
    ulong frame[EVENT_WORDS];
    packet_clear(frame);
    frame[PK_ID] = sequence * params[P_NODE_COUNT] + node;
    frame[PK_FLOW] = flow;
    frame[PK_SIZE] = PFC_FRAME_BYTES;
    frame[PK_KIND] = PFC_PACKET;
    frame[PK_META_0] = scheduler_state[ingress + PI_LINK];
    frame[PK_META_1] = priority;
    frame[PK_META_2] = pause;
    return emit_child(
        node, parent, scheduler_state[ingress + PI_TARGET], REMOTE_ARRIVAL, time, frame, error,
        params, node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state,
        stream_records, tcp_state);
}

// ---------------------------------------------------------------------------------------------
// RoCE queue pairs (P15 lane R4; P16: the Mellanox-form controller and the ECN echo). Transliterated
// from the scalar drivers `host_roce_pacing_timer`, `host_roce_feedback_arrival`,
// `host_roce_timeout`, `host_roce_data_arrival` and the RESUME restart, and the pure rules of
// `executor/src/roce.rs` (`settled_status`, `restart_time_ns`, `receive`). Every queue-pair word is
// owned by one LP: the generator row by its source, the receiver record by its target.
//
// Register plan (`evidence/P15/device-design.md` §2.6, after P14 Lane B T2): the drivers, which
// take the plane argument list to emit children, are inlined; the arithmetic with a small ABI (the
// status prediction with its 128-bit credit test, and the receiver's Go-back-N rule) stays out of
// line, as do the shared DCQCN controller helpers.
// ---------------------------------------------------------------------------------------------

// The zero-byte pacing token, the payload of every pacing tick and timeout of the queue pair.
__device__ __forceinline__ void roce_token_packet(const ulong *row, ulong flow, ulong *packet) {
    packet_clear(packet);
    packet[PK_ID] = row[G_PAYLOAD];
    packet[PK_FLOW] = flow;
    packet[PK_KIND] = ROCE_PACING_TIMER_PACKET;
}

// `roce::packet_size`: `min(mtu, total - psn)`.
__device__ __forceinline__ ulong roce_packet_size(const ulong *row, ulong psn) {
    ulong remaining = row[G_RATE_TOTAL] - psn;
    return row[G_RATE_PACKET_SIZE] < remaining ? row[G_RATE_PACKET_SIZE] : remaining;
}

// `roce::window_bound` (P16 ruling D7): `next_psn - snd_una >= w`, with `w` the window or, when it
// varies, `max(1, floor(window * R_C / R_max))` exactly. Callers test `window != 0` first, so a
// queue pair without a window pays one zero test.
__device__ __noinline__ bool roce_window_bound(const ulong *row) {
    ulong window = row[G_ROCE_WINDOW];
    if (row[G_ROCE_VARIABLE_WINDOW] != 0) {
        window = mul_div_u64(window, row[G_DCQCN_CURRENT_RATE], max(row[G_DCQCN_MAX_RATE], 1ul));
        window = max(window, 1ul);
    }
    return row[G_ROCE_NEXT_PSN] - row[G_ROCE_SND_UNA] >= window;
}

// `settle_roce_sender`: the status (`roce::settled_status`) and the outstanding-byte mirrors.
__device__ __noinline__ void roce_settle(ulong *row, ulong parked_status) {
    ulong total = row[G_RATE_TOTAL];
    ulong status = parked_status;
    if (row[G_ROCE_SND_UNA] >= total) {
        status = 2;
    } else if (row[G_ROCE_PACER_ARMED] != 0) {
        // `roce::armed_status`: Scheduled when one more tick of credit covers the next packet and
        // the window, if any, is open.
        status = 1;
        if (row[G_ROCE_NEXT_PSN] < total &&
            (row[G_ROCE_WINDOW] == 0 || !roce_window_bound(row))) {
            ulong tick_low;
            ulong tick_high;
            u128_from_mul_u64(
                row[G_DCQCN_CURRENT_RATE], row[G_RATE_INTERVAL], tick_low, tick_high);
            ulong credit_low;
            ulong credit_high;
            ulong size = roce_packet_size(row, row[G_ROCE_NEXT_PSN]);
            ulong cost_low;
            ulong cost_high;
            u128_mul(size << 3, size >> 61, DCQCN_SCALE, 0, cost_low, cost_high);
            if (u128_add(row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
                    credit_low, credit_high) &&
                u128_at_least(credit_low, credit_high, cost_low, cost_high)) {
                status = 0;
            }
        }
    }
    row[G_STATUS] = status;
    ulong outstanding = row[G_BYTES] - row[G_ROCE_SND_UNA];
    row[G_OUTSTANDING] = outstanding;
    row[G_UNACKNOWLEDGED] = outstanding;
}

// `restart_roce_pacer` for non-feedback callers (timeout and PFC RESUME): a parked pacer with
// packets to send restarts on the first point of its pacing grid strictly after `now` (ruling D3).
// `tick` is the restarted tick's time, or NONE when the pacer stays as it is; a restart beyond the
// stop time leaves it Stopped. False on overflow.
__device__ __forceinline__ bool roce_restart(
    ulong *row,
    ulong now,
    ulong stop,
    ulong &tick
) {
    tick = NONE;
    // Every non-feedback restart attempt ends a window park (ruling D7).
    row[G_ROCE_WINDOW_PARKED] = 0;
    ulong total = row[G_RATE_TOTAL];
    if (row[G_ROCE_PACER_ARMED] != 0 || row[G_ROCE_NEXT_PSN] >= total ||
        row[G_ROCE_SND_UNA] >= total) {
        return true;
    }
    ulong first = row[G_RATE_FIRST];
    ulong interval = row[G_RATE_INTERVAL];
    ulong time = first;
    if (now >= first) {
        // The 128-bit product, not a `> NONE / interval` test: LLVM folds that test into a 64-bit
        // multiply-with-overflow, which Apple's GPU backend cannot legalize.
        ulong ticks = (now - first) / interval;
        ulong product_low;
        ulong product_high;
        u128_from_mul_u64(ticks + 1, interval, product_low, product_high);
        if (ticks == NONE || product_high != 0 || !checked_add(product_low, first, time)) {
            return false;
        }
    }
    row[G_DEPARTURE] = time;
    if (time <= stop) {
        row[G_ROCE_PACER_ARMED] = 1;
        tick = time;
    } else {
        row[G_STATUS] = 3;
    }
    return true;
}

// `restart_roce_pacer` for feedback (`feedback = true`): applies the P18 f2park floor rule
// (design §2.4) when `window_parked` holds (at or before floor: stay parked while bound unless
// variable-window due <= floor, else re-arm at floor without re-anchoring; strictly past floor:
// F2 re-anchor at `now`), and D3 otherwise. Out of line for G12 register budget (design §4);
// returns `{ok, tick}` by value so `tick` never spills to local memory.
__device__ __noinline__ ulong2 roce_restart_feedback(
    ulong *row,
    ulong now,
    ulong stop
) {
    bool window_parked = row[G_ROCE_WINDOW_PARKED] != 0;
    row[G_ROCE_WINDOW_PARKED] = 0;
    ulong total = row[G_RATE_TOTAL];
    if (row[G_ROCE_PACER_ARMED] != 0 || row[G_ROCE_NEXT_PSN] >= total ||
        row[G_ROCE_SND_UNA] >= total) {
        return make_ulong2(1ul, NONE);
    }
    if (window_parked) {
        ulong floor = row[G_DEPARTURE];
        if (now <= floor) {
            if (row[G_ROCE_WINDOW] != 0 && roce_window_bound(row) &&
                !(row[G_ROCE_VARIABLE_WINDOW] != 0 && dcqcn_due(row) <= floor)) {
                row[G_ROCE_WINDOW_PARKED] = 1;
                return make_ulong2(1ul, NONE);
            }
            if (floor <= stop) {
                row[G_ROCE_PACER_ARMED] = 1;
                return make_ulong2(1ul, floor);
            }
            row[G_STATUS] = 3;
            return make_ulong2(1ul, NONE);
        }
        row[G_RATE_FIRST] = now;
        row[G_DEPARTURE] = now;
        if (now <= stop) {
            row[G_ROCE_PACER_ARMED] = 1;
            return make_ulong2(1ul, now);
        }
        row[G_STATUS] = 3;
        return make_ulong2(1ul, NONE);
    }
    ulong first = row[G_RATE_FIRST];
    ulong interval = row[G_RATE_INTERVAL];
    ulong time = first;
    if (now >= first) {
        ulong ticks = (now - first) / interval;
        ulong product_low;
        ulong product_high;
        u128_from_mul_u64(ticks + 1, interval, product_low, product_high);
        if (ticks == NONE || product_high != 0 || !checked_add(product_low, first, time)) {
            return make_ulong2(0ul, NONE);
        }
    }
    row[G_DEPARTURE] = time;
    if (time <= stop) {
        row[G_ROCE_PACER_ARMED] = 1;
        return make_ulong2(1ul, time);
    }
    row[G_STATUS] = 3;
    return make_ulong2(1ul, NONE);
}

// P18 f2park (design §2.4 clauses 1, 3 and 4): whether a closing send parks with `next` as its
// floor instead of arming the next tick. Out of line for G12 register budget.
__device__ __noinline__ bool roce_closing_park(const ulong *row, ulong next) {
    return roce_window_bound(row) &&
        !(row[G_ROCE_VARIABLE_WINDOW] != 0 && dcqcn_due(row) <= next) &&
        !(row[G_ROCE_RTO] != 0 && row[G_ROCE_RTO_DEADLINE] == next);
}

// P18 f2park (§2.6 C2): post-`dcqcn_on_feedback` due-guard recheck for a variable-window pair
// still parked at or before its floor. Out of line for G12 register budget.
__device__ __noinline__ ulong roce_feedback_recheck_due(
    ulong *row,
    ulong now,
    ulong stop,
    ulong tick
) {
    ulong floor = row[G_DEPARTURE];
    if (now <= floor && dcqcn_due(row) <= floor) {
        row[G_ROCE_WINDOW_PARKED] = 0;
        if (floor <= stop) {
            row[G_ROCE_PACER_ARMED] = 1;
            return floor;
        }
        row[G_STATUS] = 3;
    }
    return tick;
}

// Emits the queue pair's restarted pacing tick, then its re-armed timeout (`emit_roce_timers`).
__device__ __forceinline__ bool roce_emit_timers(
    ulong node,
    const ulong *event,
    const ulong *row,
    ulong flow,
    ulong tick,
    ulong timeout,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong token[EVENT_WORDS];
    roce_token_packet(row, flow, token);
    if (tick != NONE && !emit_child(
            node, event, node, PACING_TIMER, tick, token, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state)) {
        return false;
    }
    return timeout == NONE || emit_child(
        node, event, node, RETRANSMISSION_TIMEOUT, timeout, token, error, params, node_state,
        fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// `host_roce_pacing_timer`: one tick of credit at the controller's current rate, the packet at the
// next PSN when the credit covers it, and the next tick on the grid. A tick that finds its data
// class paused at its host (host-link PFC, tested first) sends nothing, adds no credit and parks.
__device__ __forceinline__ bool roce_pacing_tick(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *scheduler_state,
    ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || row[G_VALID] == 0 || row[G_OWNER] != node ||
        row[G_KIND] != GENERATOR_KIND_ROCE || row[G_ROCE_PACER_ARMED] == 0 ||
        row[G_PAYLOAD] != event[E_PAYLOAD] || row[G_DEPARTURE] != event[E_TIME]) {
        set_semantic_error(error, 80, node);
        return false;
    }
    ulong now = event[E_TIME];
    ulong total = row[G_RATE_TOTAL];
    row[G_ROCE_PACER_ARMED] = 0;
    // The controller's due instants at or before the tick apply before it reads the rate or
    // settles its prediction (P16 ruling D2).
    dcqcn_materialize_if_due(row, row[G_ROCE_SND_UNA] >= total, saturating_add_u64(now, 1));
    ulong pfc_row = pfc_queue_row(node, params, scheduler_state);
    if (pfc_row != NONE &&
        pfc_priority_paused(
            pfc_row, pfc_flow_data_class(flow, params, scheduler_state), scheduler_state)) {
        // A pair with packets left joins its class's parked bitset for the RESUME (P16 H4, Scalar's
        // `pause_parked` insert); the readback derives the parked list itself (ruling D3).
        if (row[G_ROCE_NEXT_PSN] < total && row[G_ROCE_SND_UNA] < total) {
            pfc_mark_parked(pfc_row, flow, params, scheduler_state);
        }
        roce_settle(row, 1);
        return true;
    }
    // P16 ruling D7: a closed window, at the rate as of the tick, parks the pacer without credit
    // until feedback moves `snd_una`.
    if (row[G_ROCE_WINDOW] != 0 && row[G_ROCE_NEXT_PSN] < total && roce_window_bound(row)) {
        row[G_ROCE_WINDOW_PARKED] = 1;
        roce_settle(row, 1);
        return true;
    }
    bool emitted = false;
    ulong psn = row[G_ROCE_NEXT_PSN];
    ulong size = 0;
    ulong payload = 0;
    bool retransmission = false;
    ulong timeout = NONE;
    if (psn < total) {
        ulong tick_low;
        ulong tick_high;
        u128_from_mul_u64(row[G_DCQCN_CURRENT_RATE], row[G_RATE_INTERVAL], tick_low, tick_high);
        ulong credit_low;
        ulong credit_high;
        if (!u128_add(row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
                credit_low, credit_high)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        size = roce_packet_size(row, psn);
        ulong cost_low;
        ulong cost_high;
        u128_mul(size << 3, size >> 61, DCQCN_SCALE, 0, cost_low, cost_high);
        if (u128_at_least(credit_low, credit_high, cost_low, cost_high)) {
            u128_sub(credit_low, credit_high, cost_low, cost_high, credit_low, credit_high);
            retransmission = psn < row[G_BYTES];
            bool outstanding_before = row[G_ROCE_SND_UNA] < row[G_BYTES];
            if (!allocate_tcp_payload(node, node_state, params, payload) ||
                node_state[node_base + N_COUNTER_0] == NONE) {
                set_semantic_error(error, 81, node);
                return false;
            }
            node_state[node_base + N_COUNTER_0] += 1;
            row[G_ROCE_NEXT_PSN] = psn + size;
            if (!retransmission) {
                if (row[G_PACKETS] == NONE) {
                    set_semantic_error(error, 81, node);
                    return false;
                }
                row[G_BYTES] = psn + size;
                row[G_PACKETS] += 1;
            }
            if (row[G_ROCE_RTO] != 0 && !outstanding_before) {
                if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                    set_semantic_error(error, 81, node);
                    return false;
                }
                row[G_ROCE_RTO_DEADLINE] = timeout;
            }
            emitted = true;
        }
        row[G_RATE_CREDIT_LOW] = credit_low;
        row[G_RATE_CREDIT_HIGH] = credit_high;
    }
    ulong parked = 1;
    ulong tick = NONE;
    if (row[G_ROCE_NEXT_PSN] < total) {
        ulong next;
        if (!checked_add(now, row[G_RATE_INTERVAL], next)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        row[G_DEPARTURE] = next;
        if (next <= params[P_STOP_TIME]) {
            if (emitted && row[G_ROCE_WINDOW] != 0 && roce_closing_park(row, next)) {
                row[G_ROCE_WINDOW_PARKED] = 1;
            } else {
                row[G_ROCE_PACER_ARMED] = 1;
                tick = next;
            }
        } else {
            parked = 3;
        }
    }
    roce_settle(row, parked);
    if (!roce_emit_timers(
            node, event, row, flow, tick, timeout, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state)) {
        return false;
    }
    if (!emitted) {
        return true;
    }
    ulong data[EVENT_WORDS];
    packet_clear(data);
    data[E_TIME] = now;
    data[E_PHASE] = 1;
    data[PK_ID] = payload;
    data[PK_FLOW] = flow;
    data[PK_SIZE] = size;
    data[PK_KIND] = ROCE_DATA_PACKET;
    data[PK_META_0] = psn;
    data[PK_META_1] = now;
    data[PK_META_2] = retransmission ? 1 : 0;
    if (!source_queue_insert<true>(node, data, error, queue_meta, queue_records) ||
        !record_sourced(node, data, error, params, summary, observation_meta, observed)) {
        return false;
    }
    if (node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0) {
        node_state[node_base + N_READY_PENDING] = 1;
        return emit_child(
            node, event, node, TX_READY, now, data, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }
    return true;
}

// `host_roce_feedback_arrival`: a fresh ACK advances the cumulative acknowledgment; a NACK also
// rewinds the next PSN to it (Go-back-N). Every advance or rewind restarts the timeout, removing
// the superseded record in this transition (the live-state contract), and restarts a parked pacer.
// The controller's due instants before the arrival apply first; the ACK that completes the pair
// freezes the controller; otherwise an ECN echo is a feedback (P16 rulings D2, D4, D11), except for
// a pair without congestion control, whose sender ignores it (P17).
__device__ __forceinline__ bool roce_feedback_arrival(
    ulong node,
    const ulong *event,
    bool nack,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    const ulong *flows,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *arrivals,
    ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        row[G_VALID] == 0 || row[G_OWNER] != node || row[G_KIND] != GENERATOR_KIND_ROCE ||
        row[G_FEEDBACK] == NONE) {
        set_semantic_error(error, 83, node);
        return false;
    }
    if (!record_arrival(
            node, event, 3, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    row[G_FEEDBACK] += 1;
    ulong now = event[E_TIME];
    ulong total = row[G_RATE_TOTAL];
    dcqcn_materialize_if_due(row, row[G_ROCE_SND_UNA] >= total, now);
    ulong acknowledgment = event[PK_META_0];
    if (acknowledgment > row[G_BYTES]) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong snd_una = row[G_ROCE_SND_UNA];
    ulong snd_una_before = snd_una;
    bool stale = nack ? acknowledgment < snd_una : acknowledgment <= snd_una;
    ulong tick = NONE;
    ulong timeout = NONE;
    if (!stale) {
        bool outstanding_before = snd_una < row[G_BYTES];
        snd_una = max(snd_una, acknowledgment);
        row[G_ROCE_SND_UNA] = snd_una;
        row[G_ROCE_NEXT_PSN] = nack ? snd_una : max(row[G_ROCE_NEXT_PSN], snd_una);
        if (row[G_ROCE_RTO] != 0) {
            if (outstanding_before && !heap_remove_timer(
                    node, flow, row[G_PAYLOAD], row[G_ROCE_RTO_DEADLINE], error, params,
                    fel_meta, fel_records, stream_state, tcp_state)) {
                return false;
            }
            if (snd_una < row[G_BYTES]) {
                if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                    set_semantic_error(error, 84, node);
                    return false;
                }
                row[G_ROCE_RTO_DEADLINE] = timeout;
            } else {
                row[G_ROCE_RTO_DEADLINE] = 0;
            }
        }
        ulong2 restarted = roce_restart_feedback(row, now, params[P_STOP_TIME]);
        if (restarted.x == 0) {
            set_semantic_error(error, 84, node);
            return false;
        }
        tick = restarted.y;
    }
    if (snd_una_before < total && row[G_ROCE_SND_UNA] >= total) {
        dcqcn_settle(row, now);
    }
    // Word 2 of an ACK or NACK: the packet size in bits 0..32, the ECN echo in bit 32. A pair
    // without congestion control (P17) ignores the echo; its inert controller is never armed, so
    // the settle above returns at once for it. The mode is tested last: a DCQCN pair reads it only
    // on an echoing ACK or NACK.
    if ((event[PK_META_2] >> 32) != 0 && row[G_ROCE_SND_UNA] < total &&
        row[G_ROCE_CONGESTION_CONTROL] == 0) {
        dcqcn_on_feedback(row, now);
        if (row[G_ROCE_WINDOW_PARKED] != 0 && row[G_ROCE_VARIABLE_WINDOW] != 0) {
            tick = roce_feedback_recheck_due(row, now, params[P_STOP_TIME], tick);
        }
    }
    roce_settle(row, row[G_STATUS]);
    return roce_emit_timers(
        node, event, row, flow, tick, timeout, error, params, node_state, fel_meta, fel_records,
        remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// `host_roce_timeout`: Go-back-N rewinds to the cumulative acknowledgment, the fixed timeout
// re-arms, and a parked pacer restarts. The popped record's slot was cleared by the pop; a record
// owned by the flow must be the armed timeout, exactly as for TCP (the live-state contract).
__device__ __forceinline__ bool roce_timeout(
    ulong node,
    const ulong *event,
    ulong popped_timer_owner,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    ulong now = event[E_TIME];
    bool armed = row[G_OWNER] == node && row[G_ROCE_RTO] != 0 &&
        row[G_ROCE_SND_UNA] < row[G_BYTES] && row[G_ROCE_RTO_DEADLINE] == now &&
        row[G_PAYLOAD] == event[E_PAYLOAD];
    bool owned = popped_timer_owner != NONE && popped_timer_owner == flow;
    if (armed != owned) {
        set_semantic_error(error, 61, node);
        return false;
    }
    if (!armed) {
        return true;
    }
    // An armed timeout implies an incomplete pair (P16 ruling D2: due instants at or before now).
    dcqcn_materialize_if_due(row, false, saturating_add_u64(now, 1));
    row[G_ROCE_NEXT_PSN] = row[G_ROCE_SND_UNA];
    ulong timeout;
    ulong tick;
    if (!checked_add(now, row[G_ROCE_RTO], timeout) ||
        !roce_restart(row, now, params[P_STOP_TIME], tick)) {
        set_semantic_error(error, 85, node);
        return false;
    }
    row[G_ROCE_RTO_DEADLINE] = timeout;
    roce_settle(row, row[G_STATUS]);
    return roce_emit_timers(
        node, event, row, flow, tick, timeout, error, params, node_state, fel_meta, fel_records,
        remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// The receiver's whole state step for one data arrival, on its record: the Go-back-N rule
// (`roce::receive`). The queue pair has no notification point (P16: its ACKs echo ECN). Out of
// line: it is pure record arithmetic with a small ABI.
__device__ __noinline__ ulong roce_receive(
    ulong *record,
    ulong psn,
    ulong size,
    ulong now
) {
    ulong earliest;
    ulong expected = record[RR_EXPECTED];
    ulong action;
    if (psn == expected) {
        expected += size;
        record[RR_EXPECTED] = expected;
        record[RR_SINCE_ACK] += 1;
        action = record[RR_SINCE_ACK] >= record[RR_ACK_EVERY] || expected == record[RR_TOTAL]
            ? ROCE_ACTION_ACK : ROCE_ACTION_NONE;
    } else if (psn < expected) {
        action = record[RR_DUPLICATE_ACK] != 0 ? ROCE_ACTION_DUPLICATE_ACK : ROCE_ACTION_NONE;
    } else {
        bool admitted = (record[RR_FLAGS] & RR_FLAG_LAST_NACK) == 0 ||
            record[RR_NACK_PSN] != expected ||
            (checked_add(record[RR_NACK_TIME], record[RR_NACK_INTERVAL], earliest) &&
                now >= earliest);
        if (admitted) {
            record[RR_NACK_PSN] = expected;
            record[RR_NACK_TIME] = now;
            record[RR_FLAGS] |= RR_FLAG_LAST_NACK;
            action = ROCE_ACTION_NACK;
        } else {
            action = ROCE_ACTION_NACK_SUPPRESSED;
        }
    }
    if (action <= ROCE_ACTION_NACK) {
        record[RR_SINCE_ACK] = 0;
    }
    return action;
}

// The ACK or NACK a queue-pair receiver sources: the frontier, the echoed send time, and the data
// size with the ECN echo in bit 32 (P16 ruling D6).
__device__ __forceinline__ void roce_receiver_packet(
    ulong *packet,
    ulong now,
    ulong payload,
    ulong flow,
    ulong size,
    ulong kind,
    ulong meta_0,
    ulong meta_1,
    ulong meta_2
) {
    packet_clear(packet);
    packet[E_TIME] = now;
    packet[E_PHASE] = 1;
    packet[PK_ID] = payload;
    packet[PK_FLOW] = flow;
    packet[PK_SIZE] = size;
    packet[PK_KIND] = kind;
    packet[PK_META_0] = meta_0;
    packet[PK_META_1] = meta_1;
    packet[PK_META_2] = meta_2;
}

// `host_roce_data_arrival`: the Go-back-N receiver accepts the in-order packet, or drops the packet
// and answers it; an ACK or NACK echoes the packet's CE mark, and no CNP is sent (P16 rulings D4,
// D5). One TX_READY claims an idle egress for the ACK or NACK.
__device__ __forceinline__ bool roce_data_arrival(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    const ulong *flows,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *arrivals,
    ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    const ulong *receiver_row =
        tcp_state + params[P_TCP_RECEIVER_OFFSET] + TARGET_FLOW_ROW(flow, params) * TCP_RECEIVER_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS + 1] != node ||
        receiver_row[0] != ROCE_RECEIVER_MARKER ||
        node_state[node_base + N_COUNTER_2] == NONE) {
        set_semantic_error(error, 86, node);
        return false;
    }
    ulong *record = tcp_state + receiver_row[1];
    ulong now = event[E_TIME];
    ulong end;
    if (!checked_add(event[PK_META_0], event[PK_SIZE], end) || end > record[RR_TOTAL] ||
        event[PK_SIZE] > 0xfffffffful) {
        set_semantic_error(error, 86, node);
        return false;
    }
    ulong action = roce_receive(record, event[PK_META_0], event[PK_SIZE], now);
    bool feedback = action <= ROCE_ACTION_NACK;
    node_state[node_base + N_COUNTER_2] += 1;
    ulong feedback_payload = 0;
    if (feedback && (!allocate_tcp_payload(node, node_state, params, feedback_payload) ||
            node_state[node_base + N_COUNTER_0] == NONE)) {
        set_semantic_error(error, 87, node);
        return false;
    }
    if (feedback) {
        node_state[node_base + N_COUNTER_0] += 1;
    }
    bool schedule_ready = feedback &&
        node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0;
    if (schedule_ready) {
        node_state[node_base + N_READY_PENDING] = 1;
    }
    if (!record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    if (!feedback) {
        return true;
    }
    ulong echo = (event[PK_KIND] & PK_ECN_FLAG) != 0 ? 1ul << 32 : 0ul;
    ulong packet[EVENT_WORDS];
    roce_receiver_packet(
        packet, now, feedback_payload, flow, record[RR_ACK_SIZE],
        action == ROCE_ACTION_NACK ? ROCE_NACK_PACKET : ROCE_ACK_PACKET,
        record[RR_EXPECTED], event[PK_META_1], event[PK_SIZE] | echo);
    if (!source_queue_insert<true>(node, packet, error, queue_meta, queue_records) ||
        !record_sourced(node, packet, error, params, summary, observation_meta, observed)) {
        return false;
    }
    if (!schedule_ready) {
        return true;
    }
    return emit_child(
        node, event, node, TX_READY, now, packet, error, params, node_state, fel_meta,
        fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// P16 G1: whether a stage's prerequisites are complete (`StageDependencies::prerequisites_complete`).
// At every event boundary this equals the stage's `activated` (the validator pins it), so the
// device stores no release flag.
__device__ __forceinline__ bool stage_prerequisites(ulong flags) {
    return ((flags & SR_HAS_LOCAL) == 0 || (flags & SR_LOCAL_COMPLETE) != 0) &&
        ((flags & SR_HAS_INBOUND) == 0 || (flags & SR_INBOUND_COMPLETE) != 0);
}

// P16 G1: `flow` is a collective stage its prerequisites have not released. False without a stage
// region.
__device__ __forceinline__ bool stage_unreleased(
    ulong flow,
    const ulong *params,
    const ulong *tcp_state
) {
    ulong region = params[P_STAGE_OFFSET];
    if (region == NONE) {
        return false;
    }
    ulong flags = tcp_state[region + flow * STAGE_ROW_WORDS + SR_FLAGS];
    return (flags & SR_IS_STAGE) != 0 && !stage_prerequisites(flags);
}

// Host-link PFC (P15): the queue pairs a RESUME of class `priority` restarts at a host, each on its
// next grid point strictly after the RESUME, in generator-position (`FlowId`) order.
//
// Specification: `validate::expected_pause_parked`, the validator's characterization of Scalar's
// `HostPfcState::pause_parked`, which holds while the class is paused. P16 H4 (ruling G9): the scan
// walks the set bits of the class's parked bitset, a superset of that set (a bit is set when a
// paused tick parks a pair of the class with packets left, and an ACK, NACK, timeout or completion
// leaves it set), in ascending slot order, which is ascending generator position. To each set bit
// it applies that function's conjuncts, with the data class implied by the bitset and in place of
// `is_paused(class)`, because Scalar takes the set after the last controller's resume has unpaused
// the class: it skips a pair whose pacer is armed, window-parked (P16 ruling D7), stopped, has sent
// or had acknowledged everything, or is a collective stage its prerequisites have not released
// (P16 G1). So it restarts exactly Scalar's set in Scalar's order; a skip has no effect. The walk
// clears each word before restarting its pairs; no restart writes the bitsets.
__device__ __forceinline__ bool roce_resume_parked(
    ulong node,
    const ulong *event,
    ulong row,
    ulong priority,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *scheduler_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong list = scheduler_state[row + 4];
    ulong pairs = scheduler_state[list];
    ulong bitset = pfc_parked_bitset(list, pairs, priority);
    ulong words = (pairs + 63) / 64;
    RECORD_RESUME_SCAN(params, scheduler_state, node, 0, 1);
    RECORD_RESUME_SCAN(params, scheduler_state, node, 2, words);
    for (ulong word = 0; word < words; ++word) {
        ulong bits = scheduler_state[bitset + word];
        if (bits == 0) {
            continue;
        }
        scheduler_state[bitset + word] = 0;
        while (bits != 0) {
            ulong slot = word * 64 + (ulong)(__ffsll((long long)bits) - 1);
            bits &= bits - 1;
            RECORD_RESUME_SCAN(params, scheduler_state, node, 1, 1);
            ulong flow = scheduler_state[list + 1 + slot];
            ulong *generator = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
            ulong total = generator[G_RATE_TOTAL];
            if (generator[G_ROCE_PACER_ARMED] != 0 || generator[G_ROCE_WINDOW_PARKED] != 0 ||
                generator[G_STATUS] == 3 || generator[G_ROCE_NEXT_PSN] >= total ||
                generator[G_ROCE_SND_UNA] >= total || stage_unreleased(flow, params, tcp_state)) {
                continue;
            }
            // A phase-0 transition: the controller's due instants before the RESUME apply first.
            dcqcn_materialize_if_due(generator, false, event[E_TIME]);
            ulong tick;
            if (!roce_restart(generator, event[E_TIME], params[P_STOP_TIME], tick)) {
                set_semantic_error(error, 88, node);
                return false;
            }
            roce_settle(generator, generator[G_STATUS]);
            if (!roce_emit_timers(
                    node, event, generator, flow, tick, NONE, error, params, node_state, fel_meta,
                    fel_records, remote_meta, remote_staging, stream_state, stream_records,
                    tcp_state)) {
                return false;
            }
        }
    }
    return true;
}

// `switch_pfc_remote_arrival`: assign one controller's pause bit; on the last resume, schedule
// service for the first packet whose priority is no longer paused.
template <bool MECHANISMS>
__device__ __forceinline__ bool pfc_frame_arrival(
    ulong node,
    const ulong *event,
    ulong role,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    const ulong *queue_meta,
    const ulong *queue_records,
    ulong *scheduler_state,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong row = MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
    ulong priority = event[PK_META_1];
    if (row == NONE || node_state[node_base + N_EGRESS] != event[PK_META_0] || priority >= 8) {
        set_semantic_error(error, 77, node);
        return false;
    }
    ulong controllers = scheduler_state[row];
    ulong bit = NONE;
    for (ulong index = 0; index < controllers; ++index) {
        if (scheduler_state[row + PFC_ROW_HEADER_WORDS + index] == event[E_ORIGIN]) {
            bit = index;
            break;
        }
    }
    if (bit == NONE) {
        set_semantic_error(error, 78, node);
        return false;
    }
    ulong word = scheduler_state[row + 3] + priority * scheduler_state[row + 2] + bit / 64;
    ulong mask_bit = 1ul << (bit % 64);
    if (event[PK_META_2] != 0) {
        scheduler_state[word] |= mask_bit;
        return true;
    }
    // A duplicate or early resume is an idempotent no-op; another holder keeps the pause.
    if ((scheduler_state[word] & mask_bit) == 0) {
        return true;
    }
    scheduler_state[word] &= ~mask_bit;
    if (pfc_priority_paused(row, priority, scheduler_state)) {
        return true;
    }
    ulong position = pfc_first_eligible(
        node, pfc_paused_mask(row, scheduler_state), queue_meta, queue_records, params,
        scheduler_state);
    if (position != NONE && node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0) {
        node_state[node_base + N_READY_PENDING] = 1;
        ulong next[EVENT_WORDS];
        pfc_copy_queue_record(node, position, queue_meta, queue_records, next);
        if (!emit_child(
                node, event, node, TX_READY, event[E_TIME], next, error, params, node_state,
                fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
                tcp_state)) {
            return false;
        }
    }
    // P15 host-link PFC (`host_pfc_remote_arrival`): after the TX_READY, the RESUME restarts the
    // host's pause-parked queue pairs of this class, each emitting its tick in `FlowId` order.
    if (MECHANISMS && role == HOST) {
        return roce_resume_parked(
            node, event, row, priority, error, params, node_state, generators, scheduler_state,
            fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
            tcp_state);
    }
    return true;
}

// Removes the WFQ packet at `logical` together with its finish tag, which moves to the in-service
// tag. Later records and their tags shift down one slot, as `queue_remove_at` shifts records, so
// every tag stays with its packet.
__device__ __forceinline__ bool wfq_remove_at(
    ulong node,
    ulong logical,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *scheduler_state,
    ulong *record
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[base];
    ulong capacity = max(queue_meta[base + 1], 1ul);
    ulong head = queue_meta[base + 2];
    ulong count = queue_meta[base + 3];
    if (logical >= count) {
        return false;
    }
    ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
    ulong tag_offset = scheduler_state[scheduler_base + S_QUEUE_TAG_OFFSET];
    ulong physical = (head + logical) % capacity;
    copy_device_to_thread(queue_records, offset + physical, record);
    rational_copy(
        scheduler_state, tag_offset + physical * RATIONAL_WORDS,
        scheduler_base + S_IN_SERVICE_TAG);
    if (logical == 0) {
        rational_zero(scheduler_state, tag_offset + physical * RATIONAL_WORDS);
        queue_meta[base + 2] = (head + 1) % capacity;
        queue_meta[base + 3] = count - 1;
        return true;
    }
    for (ulong cursor = logical; cursor + 1 < count; ++cursor) {
        ulong source = (head + cursor + 1) % capacity;
        ulong target = (head + cursor) % capacity;
        copy_device_record(queue_records, offset + source, queue_records, offset + target);
        rational_copy(
            scheduler_state, tag_offset + source * RATIONAL_WORDS,
            tag_offset + target * RATIONAL_WORDS);
    }
    rational_zero(scheduler_state, tag_offset + ((head + count - 1) % capacity) * RATIONAL_WORDS);
    queue_meta[base + 3] = count - 1;
    return true;
}

// P16 G1: `activate_wrapped_stage`, for a stage whose prerequisites this event completed. Its
// generator must be `Blocked` (an unreleased stage always is; Scalar's release test requires it).
//   TCP: `prepare_tcp_attempts` from sequence 0 with the window filled at the release time, as an
//        ordinary flow's first window (Scalar's prepare plus install).
//   RoCE (`start_roce_stage`): the grid is anchored at the release time and the pacer armed, its
//        first tick at that time; the controller stays pristine and the RTO starts with a send.
//   Compute (`start_compute_stage`): a zero-byte token names a timer at release + duration, or the
//        stage stops without one when that passes the stop time.
__device__ __forceinline__ bool stage_release(
    ulong node,
    const ulong *event,
    ulong flow,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *tcp_state
) {
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (row[G_VALID] == 0 || row[G_OWNER] != node || row[G_STATUS] != 1) {
        set_semantic_error(error, 102, node);
        return false;
    }
    ulong now = event[E_TIME];
    ulong kind = row[G_KIND];
    if (kind == 1) {
        return prepare_tcp_attempts<true>(
            node, flow, event, false, 0, true, false, error, params, node_state, generators,
            fel_meta, fel_records, queue_meta, queue_records, remote_meta, remote_staging,
            stream_state, stream_records, summary, observation_meta, observed, tcp_state);
    }
    if (kind == GENERATOR_KIND_ROCE) {
        row[G_RATE_FIRST] = now;
        row[G_ROCE_PACER_ARMED] = 1;
        row[G_DEPARTURE] = now;
        roce_settle(row, row[G_STATUS]);
        return roce_emit_timers(
            node, event, row, flow, now, NONE, error, params, node_state, fel_meta, fel_records,
            remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }
    ulong deadline;
    if (kind != GENERATOR_KIND_CONSTANT || !checked_add(now, row[G_COMPUTE_DURATION], deadline)) {
        set_semantic_error(error, 104, node);
        return false;
    }
    row[G_DEPARTURE] = deadline;
    if (deadline > params[P_STOP_TIME]) {
        row[G_STATUS] = 3;
        row[G_PAYLOAD] = 0;
        return true;
    }
    ulong token;
    if (!allocate_tcp_payload(node, node_state, params, token)) {
        set_semantic_error(error, 104, node);
        return false;
    }
    row[G_STATUS] = 0;
    row[G_PAYLOAD] = token;
    ulong packet[EVENT_WORDS];
    packet_clear(packet);
    packet[PK_ID] = token;
    packet[PK_FLOW] = flow;
    // P16 H2: a stage notify's token carries its chunk; a compute stage's is a zero-byte DATA one.
    packet[PK_SIZE] = row[G_NOTIFY_BYTES];
    packet[PK_KIND] = row[G_NOTIFY_BYTES] != 0 ? STAGE_NOTIFY_PACKET : DATA_PACKET;
    return emit_child(
        node, event, node, PACING_TIMER, deadline, packet, error, params, node_state, fel_meta,
        fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// P16 G1: `host_compute_timer`'s own transition. The local completion it causes runs in the
// event's stage pass (`stage_after_event`), after this transition, as Scalar's does.
__device__ __forceinline__ bool compute_timer(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *generators,
    const ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    if ((tcp_state[params[P_STAGE_OFFSET] + flow * STAGE_ROW_WORDS + SR_FLAGS] & SR_IS_STAGE) ==
        0) {
        return true;
    }
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    if (row[G_STATUS] != 0 || row[G_PAYLOAD] != event[E_PAYLOAD] ||
        row[G_DEPARTURE] != event[E_TIME]) {
        set_semantic_error(error, 103, node);
        return false;
    }
    row[G_STATUS] = 2;
    return true;
}

// P16 H2: `host_notify_timer`'s own transition. The sender's stage finishes with its one message
// emitted, and the notify leaves on its host pair's lane to the target, arriving after the lane
// latency. The local completion it causes runs in the event's stage pass, after this emission, as
// Scalar's does.
__device__ __forceinline__ bool notify_timer(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    const ulong *flows,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
    ulong arrival;
    if (params[P_STAGE_OFFSET] == NONE || flow >= params[P_FLOW_COUNT] || row[G_VALID] == 0 ||
        row[G_OWNER] != node || row[G_KIND] != GENERATOR_KIND_CONSTANT || row[G_STATUS] != 0 ||
        row[G_PAYLOAD] != event[E_PAYLOAD] || row[G_DEPARTURE] != event[E_TIME] ||
        !checked_add(event[E_TIME], row[G_NOTIFY_LANE], arrival)) {
        set_semantic_error(error, 105, node);
        return false;
    }
    row[G_STATUS] = 2;
    row[G_PACKETS] = 1;
    row[G_BYTES] = row[G_NOTIFY_BYTES];
    return emit_child(
        node, event, flows[flow * FLOW_WORDS + 1], REMOTE_ARRIVAL, arrival, event, error, params,
        node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state,
        stream_records, tcp_state);
}

// P16 G1: the stage pass of one host transition (`complete_local_successors` or
// `record_inbound_progress`, then `activate_ready_collectives`), run after the transition's own
// emissions, as Scalar releases after them. Each transition names one predecessor flow and so
// one successor list (design note §1.2, fact C):
//   TCP or RoCE data at its target: the receiver's in-order frontier advanced; every inbound
//     successor not yet complete takes the new frontier (its byte count equals the frontier
//     before the event, the validator's own relation), completing at the requirement;
//   TCP ACK, RoCE ACK or NACK at the source, or a compute timer: once the flow is complete
//     (cumulative ACK or `snd_una` at the total, or the timer finished), every local successor not
//     yet complete is completed.
// Successors are visited in ascending `FlowId` (generator-position order) and each is released as
// its prerequisites complete; a release writes no stage row, so this equals Scalar's update-all-
// then-release loop (facts A and B), with the same origin and payload sequence order.
__device__ __forceinline__ bool stage_after_event(
    ulong node,
    const ulong *event,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *tcp_state
) {
    ulong kind = event[E_KIND];
    ulong packet = event[PK_KIND] & PK_KIND_MASK;
    ulong flow = event[PK_FLOW];
    if (node_state[node * NODE_WORDS + N_KIND] != HOST || flow >= params[P_FLOW_COUNT]) {
        return true;
    }
    // P16 H2: a stage notify's arrival advances its inbound successors by the whole chunk, and its
    // sender's timer completes its local successors.
    bool inbound = kind == REMOTE_ARRIVAL &&
        (packet == TCP_DATA_PACKET || packet == ROCE_DATA_PACKET ||
            packet == STAGE_NOTIFY_PACKET);
    bool local = (kind == REMOTE_ARRIVAL &&
            (packet == TCP_ACK_PACKET || packet == ROCE_ACK_PACKET ||
                packet == ROCE_NACK_PACKET)) ||
        (kind == PACING_TIMER && (packet == DATA_PACKET || packet == STAGE_NOTIFY_PACKET));
    if (!inbound && !local) {
        return true;
    }
    ulong region = params[P_STAGE_OFFSET];
    ulong list = tcp_state[region + flow * STAGE_ROW_WORDS +
        (inbound ? SR_INBOUND_SUCCESSORS : SR_LOCAL_SUCCESSORS)];
    ulong count = list & 0xfffffffful;
    if (count == 0) {
        return true;
    }
    ulong frontier = 0;
    if (inbound && packet == STAGE_NOTIFY_PACKET) {
        frontier = event[PK_SIZE];
    } else if (inbound) {
        const ulong *receiver =
            tcp_state + params[P_TCP_RECEIVER_OFFSET] + TARGET_FLOW_ROW(flow, params) * TCP_RECEIVER_WORDS;
        frontier = packet == TCP_DATA_PACKET ? receiver[3] : tcp_state[receiver[1] + RR_EXPECTED];
    } else {
        const ulong *row = generators + SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
        bool complete = row[G_KIND] == 1 ? row[G_TCP_HIGHEST_ACK] >= row[G_TCP_TOTAL]
            : row[G_KIND] == GENERATOR_KIND_ROCE ? row[G_ROCE_SND_UNA] >= row[G_RATE_TOTAL]
            : row[G_KIND] == GENERATOR_KIND_CONSTANT && row[G_STATUS] == 2;
        if (!complete) {
            return true;
        }
        // A completion is credited once: later ACKs of a finished flow count nothing.
        ulong *own = tcp_state + region + flow * STAGE_ROW_WORDS + SR_FLAGS;
        if ((*own & SR_LOCAL_CREDITED) != 0) {
            return true;
        }
        *own |= SR_LOCAL_CREDITED;
    }
    ulong successors = region + (list >> 32);
    // The advance of this flow's frontier since it was last credited, for its inbound joins.
    ulong advance = 0;
    if (inbound && (tcp_state[region + flow * STAGE_ROW_WORDS + SR_FLAGS] & SR_INBOUND_CREDIT) != 0) {
        ulong *credit = tcp_state + successors - 1;
        if (frontier < *credit) {
            set_semantic_error(error, 101, node);
            return false;
        }
        advance = frontier - *credit;
        *credit = frontier;
    }
    for (ulong index = 0; index < count; ++index) {
        ulong successor = tcp_state[successors + index];
        if (successor >= params[P_FLOW_COUNT]) {
            set_semantic_error(error, 100, node);
            return false;
        }
        ulong *stage = tcp_state + region + successor * STAGE_ROW_WORDS;
        ulong flags = stage[SR_FLAGS];
        if (inbound) {
            if ((flags & SR_HAS_INBOUND) == 0 || (flags & SR_INBOUND_COMPLETE) != 0) {
                continue;
            }
            // A single predecessor's count is its frontier; a join adds each one's advance.
            ulong received = (flags & SR_INBOUND_JOIN) != 0
                ? stage[SR_INBOUND_RECEIVED] + advance : frontier;
            if (received == stage[SR_INBOUND_RECEIVED]) {
                continue;
            }
            if (received < stage[SR_INBOUND_RECEIVED] || received > stage[SR_INBOUND_REQUIRED]) {
                set_semantic_error(error, 101, node);
                return false;
            }
            stage[SR_INBOUND_RECEIVED] = received;
            if (received != stage[SR_INBOUND_REQUIRED]) {
                continue;
            }
            flags |= SR_INBOUND_COMPLETE;
        } else {
            if ((flags & SR_HAS_LOCAL) == 0 || (flags & SR_LOCAL_COMPLETE) != 0) {
                continue;
            }
            if ((flags & SR_LOCAL_JOIN) != 0) {
                flags += SR_JOIN_ONE;
                ulong completed = (flags >> 32) & 0xfffful;
                if (completed > (flags >> 48)) {
                    set_semantic_error(error, 100, node);
                    return false;
                }
                if (completed != (flags >> 48)) {
                    stage[SR_FLAGS] = flags;
                    continue;
                }
            }
            flags |= SR_LOCAL_COMPLETE;
        }
        stage[SR_FLAGS] = flags;
        if (stage_prerequisites(flags) && !stage_release(
                node, event, successor, error, params, node_state, generators, fel_meta,
                fel_records, queue_meta, queue_records, remote_meta, remote_staging,
                stream_state, stream_records, summary, observation_meta, observed, tcp_state)) {
            return false;
        }
    }
    return true;
}

template <bool MECHANISMS>
__device__ __forceinline__ bool dispatch_event(
    ulong node,
    ulong *event,
    ulong popped_timer_owner,
    ulong *error,
    const ulong *params,
    ulong *node_state,
    ulong *generators,
    const ulong *flows,
    const ulong *routes,
    const ulong *links,
    ulong *fel_meta,
    ulong *fel_records,
    ulong *queue_meta,
    ulong *queue_records,
    ulong *in_service,
    ulong *scheduler_state,
    ulong *remote_meta,
    ulong *remote_staging,
    ulong *stream_state,
    ulong *stream_records,
    ulong *summary,
    ulong *observation_meta,
    ulong *observed,
    ulong *departures,
    ulong *arrivals,
    ulong *tcp_state,
    bool retain_continuation,
    bool &has_continuation,
    bool &counted_continuation
) {
    ulong node_base = node * NODE_WORDS;
    ulong role = node_state[node_base + N_KIND];
    ulong kind = event[E_KIND];

    if (kind == PACING_TIMER && role == HOST) {
        ulong flow = event[PK_FLOW];
        ulong generator = SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
        // P15: a queue pair's pacing token is tested first (one tag compare ahead of today's paths,
        // as Scalar's `host_pacing_timer` does).
        if (MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == ROCE_PACING_TIMER_PACKET) {
            return roce_pacing_tick(
                node, event, error, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, scheduler_state, tcp_state);
        }
        // P16 H2: a stage notify's token names its sender's timer (Scalar's `host_notify_timer`).
        if (MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == STAGE_NOTIFY_PACKET) {
            return notify_timer(
                node, event, error, params, node_state, generators, flows, fel_meta, fel_records,
                remote_meta, remote_staging, stream_state, stream_records, tcp_state);
        }
        if (MECHANISMS && flow < params[P_FLOW_COUNT] &&
            generators[generator + G_VALID] != 0 && generators[generator + G_OWNER] == node &&
            generators[generator + G_KIND] == GENERATOR_KIND_DCQCN) {
            return dcqcn_pacing_timer(
                node, event, error, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, tcp_state);
        }
        // P16 G1: a compute stage's timer (Scalar's `host_compute_timer`).
        if (MECHANISMS && params[P_STAGE_OFFSET] != NONE && flow < params[P_FLOW_COUNT] &&
            generators[generator + G_VALID] != 0 && generators[generator + G_OWNER] == node &&
            generators[generator + G_KIND] == GENERATOR_KIND_CONSTANT &&
            generators[generator + G_NOTIFY_BYTES] == 0) {
            return compute_timer(node, event, error, params, generators, tcp_state);
        }
        if (flow >= params[P_FLOW_COUNT] || generators[generator + G_VALID] == 0 ||
            generators[generator + G_OWNER] != node || generators[generator + G_KIND] != 2) {
            return true;
        }
        ulong status = generators[generator + G_STATUS];
        if ((status != 0 && status != 1) ||
            generators[generator + G_PAYLOAD] != event[E_PAYLOAD] ||
            generators[generator + G_DEPARTURE] != event[E_TIME]) {
            return true;
        }

        ulong scale_low;
        ulong scale_high;
        ulong tick_low;
        ulong tick_high;
        ulong bits_low = event[PK_SIZE] << 3;
        ulong bits_high = event[PK_SIZE] >> 61;
        ulong cost_low;
        ulong cost_high;
        if (!u128_from_mul_u64(
                generators[generator + G_RATE_DENOMINATOR], 1000000000ul,
                scale_low, scale_high) ||
            !u128_from_mul_u64(
                generators[generator + G_RATE_NUMERATOR],
                generators[generator + G_RATE_INTERVAL], tick_low, tick_high) ||
            !u128_mul(bits_low, bits_high, scale_low, scale_high, cost_low, cost_high)) {
            set_semantic_error(error, 59, node);
            return false;
        }
        ulong credit_low;
        ulong credit_high;
        if (!u128_add(
                generators[generator + G_RATE_CREDIT_LOW],
                generators[generator + G_RATE_CREDIT_HIGH], tick_low, tick_high,
                credit_low, credit_high)) {
            set_semantic_error(error, 59, node);
            return false;
        }
        bool emitted = u128_at_least(credit_low, credit_high, cost_low, cost_high);
        if (emitted) {
            u128_sub(credit_low, credit_high, cost_low, cost_high, credit_low, credit_high);
            if (generators[generator + G_PACKETS] == NONE ||
                generators[generator + G_BYTES] > NONE - event[PK_SIZE] ||
                node_state[node_base + N_COUNTER_0] == NONE) {
                set_semantic_error(error, 59, node);
                return false;
            }
            generators[generator + G_PACKETS] += 1;
            generators[generator + G_BYTES] += event[PK_SIZE];
            node_state[node_base + N_COUNTER_0] += 1;
        }
        generators[generator + G_RATE_CREDIT_LOW] = credit_low;
        generators[generator + G_RATE_CREDIT_HIGH] = credit_high;

        bool finished = generators[generator + G_BYTES] >= generators[generator + G_RATE_TOTAL];
        ulong candidate = 0;
        if (!finished && !checked_add(
                event[E_TIME], generators[generator + G_RATE_INTERVAL], candidate)) {
            set_semantic_error(error, 59, node);
            return false;
        }
        if (!finished && candidate <= params[P_STOP_TIME]) {
            ulong payload = event[PK_ID];
            ulong size = event[PK_SIZE];
            if (emitted) {
                ulong sequence = node_state[node_base + N_NEXT_PAYLOAD];
                if (sequence == NONE || sequence > (NONE - node) / params[P_NODE_COUNT]) {
                    set_semantic_error(error, 59, node);
                    return false;
                }
                payload = sequence * params[P_NODE_COUNT] + node;
                node_state[node_base + N_NEXT_PAYLOAD] = sequence + 1;
                ulong remaining = generators[generator + G_RATE_TOTAL] -
                    generators[generator + G_BYTES];
                size = min(generators[generator + G_RATE_PACKET_SIZE], remaining);
            }
            ulong next_bits_low = size << 3;
            ulong next_bits_high = size >> 61;
            ulong next_cost_low;
            ulong next_cost_high;
            if (!u128_mul(
                    next_bits_low, next_bits_high, scale_low, scale_high,
                    next_cost_low, next_cost_high)) {
                set_semantic_error(error, 59, node);
                return false;
            }
            ulong next_credit_low;
            ulong next_credit_high;
            bool next_scheduled = u128_add(
                    credit_low, credit_high, tick_low, tick_high,
                    next_credit_low, next_credit_high) &&
                u128_at_least(next_credit_low, next_credit_high, next_cost_low, next_cost_high);
            generators[generator + G_STATUS] = next_scheduled ? 0 : 1;
            generators[generator + G_DEPARTURE] = candidate;
            generators[generator + G_PAYLOAD] = payload;
            ulong next_packet[EVENT_WORDS];
            packet_clear(next_packet);
            next_packet[PK_ID] = payload;
            next_packet[PK_FLOW] = flow;
            next_packet[PK_SIZE] = size;
            next_packet[PK_KIND] = DATA_PACKET;
            if (!emit_child(
                    node, event, node, PACING_TIMER, candidate, next_packet, error, params,
                    node_state, fel_meta, fel_records, remote_meta, remote_staging,
                    stream_state, stream_records,
                    tcp_state)) {
                return false;
            }
        } else {
            generators[generator + G_STATUS] = finished ? 2 : 3;
            if (!finished) {
                generators[generator + G_DEPARTURE] = candidate;
            }
        }

        if (!emitted) {
            return true;
        }
        ulong sourced_packet[EVENT_WORDS];
        for (uint word = 0; word < EVENT_WORDS; ++word) {
            sourced_packet[word] = event[word];
        }
        sourced_packet[E_PHASE] = 1;
        if (!source_queue_insert<MECHANISMS>(
                node, sourced_packet, error, queue_meta, queue_records) ||
            !record_sourced(
                node, event, error, params, summary, observation_meta, observed)) {
            return false;
        }
        if (node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0) {
            node_state[node_base + N_READY_PENDING] = 1;
            return emit_child(
                node, event, node, TX_READY, event[E_TIME], event, error, params,
                node_state, fel_meta, fel_records, remote_meta, remote_staging,
                stream_state, stream_records,
                tcp_state);
        }
        return true;
    }

    if (kind == PACKET_ARRIVAL) {
        if (role != HOST) {
            set_semantic_error(error, 3, node);
            return false;
        }
        ulong generator_base = SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS;
        bool owns_generator =
            event[PK_FLOW] < params[P_FLOW_COUNT] &&
            generators[generator_base] != 0 &&
            generators[generator_base + 1] == node;
        if (owns_generator && generators[generator_base + G_KIND] == 1) {
            if (generators[generator_base + G_STATUS] != 0 ||
                generators[generator_base + G_DEPARTURE] != event[E_TIME] ||
                generators[generator_base + G_PAYLOAD] != event[PK_ID] ||
                (event[PK_KIND] & PK_KIND_MASK) != TCP_DATA_PACKET ||
                event[PK_META_0] != generators[generator_base + G_TCP_NEXT] ||
                event[PK_META_1] != event[E_TIME] || event[PK_META_2] != 0) {
                set_semantic_error(error, 52, node);
                return false;
            }
            if (generators[generator_base + G_PACKETS] == NONE ||
                generators[generator_base + G_BYTES] > NONE - event[PK_SIZE] ||
                generators[generator_base + G_TCP_NEXT] > NONE - event[PK_SIZE] ||
                generators[generator_base + G_TCP_FLIGHT] > NONE - event[PK_SIZE] ||
                node_state[node_base + N_COUNTER_0] == NONE) {
                set_semantic_error(error, 53, node);
                return false;
            }
            generators[generator_base + G_PACKETS] += 1;
            generators[generator_base + G_BYTES] += event[PK_SIZE];
            generators[generator_base + G_TCP_NEXT] += event[PK_SIZE];
            generators[generator_base + G_TCP_FLIGHT] += event[PK_SIZE];
            generators[generator_base + G_TCP_LAST_ATTEMPT] = event[PK_ID];
            generators[generator_base + G_OUTSTANDING] =
                generators[generator_base + G_TCP_FLIGHT];
            generators[generator_base + G_UNACKNOWLEDGED] =
                generators[generator_base + G_TCP_FLIGHT];
            generators[generator_base + G_STATUS] = 1;
            node_state[node_base + N_COUNTER_0] += 1;
            ulong sourced_packet[EVENT_WORDS];
            for (uint word = 0; word < EVENT_WORDS; ++word) {
                sourced_packet[word] = event[word];
            }
            sourced_packet[E_PHASE] = 1;
            if (!tcp_ledger_insert(event[PK_FLOW], event, error, params, tcp_state) ||
                !source_queue_insert<MECHANISMS>(
                    node, sourced_packet, error, queue_meta, queue_records) ||
                !record_sourced(node, event, error, params, summary, observation_meta, observed)) {
                return false;
            }
            return prepare_tcp_attempts<MECHANISMS>(
                node, event[PK_FLOW], event, false, 0, true, false, error, params, node_state,
                generators, fel_meta, fel_records, queue_meta, queue_records, remote_meta,
                remote_staging, stream_state, stream_records, summary, observation_meta,
                observed, tcp_state
            );
        }
        if (owns_generator) {
            if (
                generators[generator_base + 4] != 0 ||
                generators[generator_base + 5] != event[E_TIME] ||
                generators[generator_base + 6] != event[PK_ID]
            ) {
                set_semantic_error(error, 4, node);
                return false;
            }
            if (
                generators[generator_base + 2] == NONE ||
                generators[generator_base + 3] > NONE - event[PK_SIZE]
            ) {
                set_semantic_error(error, 5, node);
                return false;
            }
            generators[generator_base + 2] += 1;
            generators[generator_base + 3] += event[PK_SIZE];

            ulong candidate = 0;
            bool semantic_next;
            if (generators[generator_base + 15] == 0) {
                semantic_next =
                    generators[generator_base + 3] < generators[generator_base + 16];
                if (
                    semantic_next &&
                    !checked_add(
                        event[E_TIME],
                        generators[generator_base + 13],
                        candidate
                    )
                ) {
                    set_semantic_error(error, 6, node);
                    return false;
                }
            } else {
                ulong end;
                if (!checked_add(
                    generators[generator_base + 12],
                    generators[generator_base + 16],
                    end
                )) {
                    set_semantic_error(error, 6, node);
                    return false;
                }
                if (!checked_add(
                    event[E_TIME],
                    generators[generator_base + 13],
                    candidate
                )) {
                    set_semantic_error(error, 6, node);
                    return false;
                }
                semantic_next = candidate < end;
            }
            if (semantic_next && candidate <= params[P_STOP_TIME]) {
                ulong sequence = node_state[node_base + N_NEXT_PAYLOAD];
                if (sequence == NONE || sequence > (NONE - node) / params[P_NODE_COUNT]) {
                    set_semantic_error(error, 7, node);
                    return false;
                }
                ulong payload = sequence * params[P_NODE_COUNT] + node;
                node_state[node_base + N_NEXT_PAYLOAD] = sequence + 1;
                generators[generator_base + 4] = 0;
                generators[generator_base + 5] = candidate;
                generators[generator_base + 6] = payload;
                ulong next_packet[EVENT_WORDS];
                for (uint word = 0; word < EVENT_WORDS; ++word) {
                    next_packet[word] = 0;
                }
                next_packet[PK_ID] = payload;
                next_packet[PK_FLOW] = event[PK_FLOW];
                next_packet[PK_SIZE] = generators[generator_base + 14];
                next_packet[PK_KIND] = DATA_PACKET;
                if (!emit_child(
                    node,
                    event,
                    node,
                    PACKET_ARRIVAL,
                    candidate,
                    next_packet,
                    error,
                    params,
                    node_state,
                    fel_meta,
                    fel_records,
                    remote_meta,
                    remote_staging,
                    stream_state,
                    stream_records,
                    tcp_state)) {
                    return false;
                }
            } else {
                generators[generator_base + 4] = semantic_next ? 3 : 2;
                if (semantic_next) {
                    generators[generator_base + 5] = candidate;
                }
            }
        }
        if (node_state[node_base + N_COUNTER_0] == NONE) {
            set_semantic_error(error, 8, node);
            return false;
        }
        node_state[node_base + N_COUNTER_0] += 1;
        ulong sourced_packet[EVENT_WORDS];
        for (uint word = 0; word < EVENT_WORDS; ++word) {
            sourced_packet[word] = event[word];
        }
        sourced_packet[E_PHASE] = 1;
        if (!source_queue_insert<MECHANISMS>(
            node,
            sourced_packet,
            error,
            queue_meta,
            queue_records
        )) {
            return false;
        }
        if (!record_sourced(
            node,
            event,
            error,
            params,
            summary,
            observation_meta,
            observed
        )) {
            return false;
        }
        if (
            node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0
        ) {
            node_state[node_base + N_READY_PENDING] = 1;
            if (!emit_child(
                node,
                event,
                node,
                TX_READY,
                event[E_TIME],
                event,
                error,
                params,
                node_state,
                fel_meta,
                fel_records,
                remote_meta,
                remote_staging,
                stream_state,
                stream_records,
                tcp_state)) {
                return false;
            }
        }
        return true;
    }

    if (kind == TX_READY) {
        node_state[node_base + N_READY_PENDING] = 0;
        if (node_state[node_base + N_SERVICE_VALID] != 0) {
            set_semantic_error(error, 9, node);
            return false;
        }
        ulong selected[EVENT_WORDS];
        ulong selected_physical;
        ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
        ulong scheduler_kind = role == SWITCH
            ? scheduler_state[scheduler_base + S_KIND]
            : SCHED_FIFO;
        ulong selected_position = 0;
        bool selected_position_valid = true;
        // PFC: while a priority is paused, selection runs over the eligible packets only, as the
        // scalar eligible-packet plan does. With nothing eligible the decision point is a no-op.
        // P15 host-link PFC: a host with egress pause state serves the first packet whose class is
        // not paused, as a switch FIFO does (`host_pfc_start_eligible`).
        ulong pfc_row = MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
        ulong paused_mask = MECHANISMS && pfc_row != NONE
            ? pfc_paused_mask(pfc_row, scheduler_state) : 0;
        if (MECHANISMS && paused_mask != 0) {
            selected_position = pfc_first_eligible(
                node, paused_mask, queue_meta, queue_records, params, scheduler_state);
            if (selected_position == NONE) {
                return true;
            }
        }
        if (scheduler_kind == SCHED_DRR) {
            selected_position_valid = drr_select_position<MECHANISMS>(
                node,
                error,
                queue_meta,
                queue_records,
                scheduler_state,
                params,
                paused_mask,
                selected_position
            );
        } else if (scheduler_kind == SCHED_WRR) {
            selected_position_valid = wrr_select_position<MECHANISMS>(
                node,
                error,
                queue_meta,
                queue_records,
                scheduler_state,
                params,
                paused_mask,
                selected_position
            );
        }
        if (!selected_position_valid) {
            return false;
        }
        bool positional = scheduler_kind == SCHED_DRR || scheduler_kind == SCHED_WRR ||
            (MECHANISMS && paused_mask != 0);
        bool wfq_tagged_removal =
            MECHANISMS && scheduler_kind == SCHED_WFQ && paused_mask != 0;
        bool removed = MECHANISMS && wfq_tagged_removal
            ? wfq_remove_at(
                node, selected_position, queue_meta, queue_records, scheduler_state, selected)
            : positional
            ? queue_remove_at(
                node,
                selected_position,
                queue_meta,
                queue_records,
                selected,
                selected_physical
            )
            : queue_pop(node, queue_meta, queue_records, selected, selected_physical);
        if (!removed) {
            if (positional) {
                set_semantic_error(error, 35, node);
                return false;
            }
            return true;
        }
        if (role == SWITCH) {
            ulong queue_base = node * QUEUE_META_WORDS;
            ulong queued_bytes = queue_meta[queue_base + 4];
            if (queued_bytes < selected[PK_SIZE]) {
                set_semantic_error(error, 60, node);
                return false;
            }
            queue_meta[queue_base + 4] = queued_bytes - selected[PK_SIZE];
        }
        if (scheduler_kind == SCHED_DRR) {
            // Reset at the debit only if no physical waiter remains, including
            // packets hidden from the selection by a PFC pause.
            ulong classes = scheduler_state[scheduler_base + S_CLASS_COUNT];
            ulong current = scheduler_state[scheduler_base + S_LAST_UPDATED];
            ulong credit = scheduler_state[scheduler_base + S_CLASS_OFFSET] +
                current * SCHEDULER_CLASS_WORDS + SC_ACTIVE;
            ulong ignored_position, ignored_size;
            if (scheduler_state[credit] != 0 && !scheduler_first_packet_for_class<MECHANISMS>(
                node, classes, current, queue_meta, queue_records, params,
                scheduler_state, 0, ignored_position, ignored_size
            )) {
                scheduler_state[credit] = 0;
            }
        }
        if (role == SWITCH && scheduler_kind == SCHED_WFQ && !wfq_tagged_removal) {
            ulong tag_offset = scheduler_state[scheduler_base + S_QUEUE_TAG_OFFSET];
            rational_copy(
                scheduler_state,
                tag_offset + selected_physical * RATIONAL_WORDS,
                scheduler_base + S_IN_SERVICE_TAG
            );
            rational_zero(
                scheduler_state,
                tag_offset + selected_physical * RATIONAL_WORDS
            );
        }
        // PFC drain: the dequeued packet leaves its ingress monitor's occupancy, and crossing XON
        // releases the pause with a resume frame, emitted before the transmission's children.
        ulong resume_ingress = NONE;
        ulong resume_priority = 0;
        if (MECHANISMS && role == SWITCH && pfc_row != NONE) {
            resume_priority = pfc_packet_priority(selected, params, scheduler_state);
            ulong incoming = packet_incoming_link(node, selected, flows, routes, links);
            ulong ingress = incoming == NONE
                ? NONE : pfc_enabled_ingress(pfc_row, incoming, resume_priority, scheduler_state);
            if (ingress != NONE) {
                ulong occupancy = scheduler_state[ingress + PI_OCCUPANCY + resume_priority];
                if (occupancy < selected[PK_SIZE]) {
                    set_semantic_error(error, 79, node);
                    return false;
                }
                occupancy -= selected[PK_SIZE];
                scheduler_state[ingress + PI_OCCUPANCY + resume_priority] = occupancy;
                if (scheduler_state[ingress + PI_ASSERTED + resume_priority] != 0 &&
                    occupancy <= scheduler_state[ingress + PI_XON + resume_priority]) {
                    scheduler_state[ingress + PI_ASSERTED + resume_priority] = 0;
                    resume_ingress = ingress;
                }
            }
        }
        node_state[node_base + N_SERVICE_VALID] = 1;
        copy_thread_to_device(selected, in_service, node);
        ulong egress = node_state[node_base + N_EGRESS];
        if (egress == NONE || egress >= params[P_LINK_COUNT]) {
            set_semantic_error(error, 10, node);
            return false;
        }
        ulong link_base = egress * LINK_WORDS;
        if (links[link_base] != node) {
            set_semantic_error(error, 11, node);
            return false;
        }
        ulong serialization;
        if (!serialization_ns(selected[PK_SIZE], links[link_base + 2], serialization)) {
            set_semantic_error(error, 12, node);
            return false;
        }
        ulong departure_time;
        ulong arrival_time;
        if (
            !checked_add(event[E_TIME], serialization, departure_time) ||
            !checked_add(departure_time, links[link_base + 3], arrival_time)
        ) {
            set_semantic_error(error, 13, node);
            return false;
        }
        ulong target;
        if (!(MECHANISMS
                ? packet_remote_target_mechanisms(selected, egress, flows, routes, links, target)
                : packet_remote_target(selected, egress, flows, routes, links, target))) {
            set_semantic_error(error, 14, node);
            return false;
        }
        if (MECHANISMS && resume_ingress != NONE && !emit_pfc_frame(
                node, event, resume_ingress, selected[PK_FLOW], resume_priority, 0, error,
                params, node_state, scheduler_state, fel_meta, fel_records, remote_meta,
                remote_staging, stream_state, stream_records, tcp_state)) {
            return false;
        }
        if (!emit_child(
            node,
            event,
            node,
            TX_COMPLETE,
            departure_time,
            selected,
            error,
            params,
            node_state,
            fel_meta,
            fel_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            tcp_state)) {
            return false;
        }
        return emit_child(
            node,
            event,
            target,
            REMOTE_ARRIVAL,
            arrival_time,
            selected,
            error,
            params,
            node_state,
            fel_meta,
            fel_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            tcp_state);
    }

    if (kind == TX_COMPLETE) {
        if (
            node_state[node_base + N_SERVICE_VALID] == 0 ||
            in_service[node * EVENT_WORDS + PK_ID] != event[PK_ID]
        ) {
            set_semantic_error(error, 15, node);
            return false;
        }
        ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
        if (role == SWITCH && scheduler_state[scheduler_base + S_KIND] == SCHED_WFQ) {
            ulong egress = node_state[node_base + N_EGRESS];
            if (
                egress == NONE ||
                egress >= params[P_LINK_COUNT] ||
                !wfq_complete(
                    node,
                    event,
                    links[egress * LINK_WORDS + 2],
                    error,
                    scheduler_state
                )
            ) {
                return false;
            }
        }
        node_state[node_base + N_SERVICE_VALID] = 0;
        uint departure_counter = role == HOST ? N_COUNTER_1 : N_COUNTER_2;
        if (node_state[node_base + departure_counter] == NONE) {
            set_semantic_error(error, 16, node);
            return false;
        }
        node_state[node_base + departure_counter] += 1;
        if (!record_departure(
            node,
            event,
            error,
            params,
            summary,
            observation_meta,
            observed,
            departures
        )) {
            return false;
        }
        if (
            queue_meta[node * QUEUE_META_WORDS + 3] != 0 &&
            node_state[node_base + N_READY_PENDING] == 0
        ) {
            ulong next[EVENT_WORDS];
            ulong pfc_row = MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
            if (MECHANISMS && pfc_row != NONE) {
                // PFC: the next decision point serves the first packet whose priority is unpaused;
                // with none eligible, service waits for a resume.
                ulong position = pfc_first_eligible(
                    node, pfc_paused_mask(pfc_row, scheduler_state), queue_meta, queue_records,
                    params, scheduler_state);
                if (position == NONE) {
                    return true;
                }
                pfc_copy_queue_record(node, position, queue_meta, queue_records, next);
            } else if (!queue_front(node, queue_meta, queue_records, next)) {
                set_semantic_error(error, 17, node);
                return false;
            }
            node_state[node_base + N_READY_PENDING] = 1;
            ulong child[EVENT_WORDS];
            if (!build_child(
                node,
                event,
                node,
                TX_READY,
                event[E_TIME],
                next,
                error,
                node_state,
                child
            )) {
                return false;
            }
            counted_continuation = is_same_time_tx_ready_continuation(
                node,
                event,
                child,
                params,
                fel_meta,
                fel_records,
                stream_state
            );
            if (counted_continuation && retain_continuation) {
                for (uint word = 0; word < EVENT_WORDS; ++word) {
                    event[word] = child[word];
                }
                has_continuation = true;
                return true;
            }
            return classified_push(
                node,
                child,
                params,
                error,
                fel_meta,
                fel_records,
                stream_state,
                stream_records,
                tcp_state
            );
        }
        return true;
    }

    if (kind == REMOTE_ARRIVAL && role == SWITCH) {
        if (MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == PFC_PACKET) {
            return pfc_frame_arrival<MECHANISMS>(
                node, event, role, error, params, node_state, generators, queue_meta,
                queue_records, scheduler_state, fel_meta, fel_records, remote_meta,
                remote_staging, stream_state, stream_records, tcp_state);
        }
        if (node_state[node_base + N_COUNTER_0] == NONE) {
            set_semantic_error(error, 18, node);
            return false;
        }
        node_state[node_base + N_COUNTER_0] += 1;
        ulong egress;
        if (!(MECHANISMS
                ? packet_egress_mechanisms(node, event, flows, routes, links, egress)
                : packet_egress(node, event, flows, routes, links, egress))) {
            set_semantic_error(error, 19, node);
            return false;
        }
        if (egress != node_state[node_base + N_EGRESS]) {
            set_semantic_error(error, 20, node);
            return false;
        }
        ulong semantic_capacity = node_state[node_base + N_SEMANTIC_QUEUE_CAPACITY];
        ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
        // PFC: the monitor of the packet's incoming link, when it controls the packet's priority.
        // Admission past its buffer capacity drops before any AQM decision.
        ulong pfc_row =
            MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
        ulong pfc_priority = 0;
        ulong pfc_ingress = NONE;
        if (MECHANISMS && pfc_row != NONE) {
            pfc_priority = pfc_packet_priority(event, params, scheduler_state);
            ulong incoming = packet_incoming_link(node, event, flows, routes, links);
            pfc_ingress = incoming == NONE
                ? NONE : pfc_enabled_ingress(pfc_row, incoming, pfc_priority, scheduler_state);
        }
        ulong admission;
        if (MECHANISMS && pfc_ingress != NONE &&
            (scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] >
                NONE - event[PK_SIZE] ||
             scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] + event[PK_SIZE] >
                scheduler_state[pfc_ingress + PI_CAPACITY + pfc_priority])) {
            admission = 2;
        } else if (!switch_admission_action<MECHANISMS>(
            node,
            event,
            semantic_capacity,
            error,
            queue_meta,
            scheduler_state,
            admission
        )) {
            return false;
        }
        if (admission == 2) {
            if (node_state[node_base + N_COUNTER_1] == NONE) {
                set_semantic_error(error, 21, node);
                return false;
            }
            node_state[node_base + N_COUNTER_1] += 1;
            return record_arrival(
                node,
                event,
                1,
                error,
                params,
                summary,
                observation_meta,
                observed,
                arrivals
            );
        }
        // Admission marks only ECN-capable data, and only in the mechanisms build.
        if (MECHANISMS && admission == 1) {
            event[PK_KIND] |= PK_ECN_FLAG;
        }
        ulong scheduler_kind = scheduler_state[scheduler_base + S_KIND];
        bool inserted;
        if (scheduler_kind == SCHED_FIFO) {
            inserted = queue_push(node, event, error, queue_meta, queue_records);
        } else if (scheduler_kind == SCHED_SP) {
            inserted = sp_queue_insert(
                node,
                event,
                error,
                queue_meta,
                queue_records,
                scheduler_state
            );
        } else if (scheduler_kind == SCHED_WFQ) {
            inserted = wfq_enqueue(
                node,
                event,
                links[egress * LINK_WORDS + 2],
                error,
                queue_meta,
                queue_records,
                scheduler_state
            );
        } else if (scheduler_kind == SCHED_DRR || scheduler_kind == SCHED_WRR) {
            inserted = queue_push(node, event, error, queue_meta, queue_records);
        } else {
            set_semantic_error(error, 32, node);
            return false;
        }
        if (!inserted) {
            return false;
        }
        ulong queue_base = node * QUEUE_META_WORDS;
        ulong queued_bytes = queue_meta[queue_base + 4];
        if (queued_bytes > NONE - event[PK_SIZE]) {
            set_semantic_error(error, 60, node);
            return false;
        }
        queue_meta[queue_base + 4] = queued_bytes + event[PK_SIZE];
        if (!record_arrival(
            node,
            event,
            0,
            error,
            params,
            summary,
            observation_meta,
            observed,
            arrivals
        )) {
            return false;
        }
        if (MECHANISMS && pfc_ingress != NONE) {
            // XOFF: the admitted bytes count against the monitor; reaching XOFF while unasserted
            // pauses the upstream queue's priority, before this arrival's ready event.
            ulong depth =
                scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] + event[PK_SIZE];
            scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] = depth;
            if (depth >= scheduler_state[pfc_ingress + PI_XOFF + pfc_priority] &&
                scheduler_state[pfc_ingress + PI_ASSERTED + pfc_priority] == 0) {
                scheduler_state[pfc_ingress + PI_ASSERTED + pfc_priority] = 1;
                if (!emit_pfc_frame(
                        node, event, pfc_ingress, event[PK_FLOW], pfc_priority, 1, error,
                        params, node_state, scheduler_state, fel_meta, fel_records,
                        remote_meta, remote_staging, stream_state, stream_records,
                        tcp_state)) {
                    return false;
                }
            }
        }
        if (
            egress != NONE &&
            node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0 &&
            !(MECHANISMS && pfc_row != NONE &&
                pfc_priority_paused(pfc_row, pfc_priority, scheduler_state))
        ) {
            node_state[node_base + N_READY_PENDING] = 1;
            return emit_child(
                node,
                event,
                node,
                TX_READY,
                event[E_TIME],
                event,
                error,
                params,
                node_state,
                fel_meta,
                fel_records,
                remote_meta,
                remote_staging,
                stream_state,
                stream_records,
                tcp_state);
        }
        return true;
    }

    if (kind == REMOTE_ARRIVAL && role == HOST &&
        (event[PK_KIND] & PK_KIND_MASK) == TCP_DATA_PACKET) {
        ulong flow = event[PK_FLOW];
        ulong flow_base = flow * FLOW_WORDS;
        ulong receiver = params[P_TCP_RECEIVER_OFFSET] + TARGET_FLOW_ROW(flow, params) * TCP_RECEIVER_WORDS;
        if (flow >= params[P_FLOW_COUNT] || flows[flow_base + 1] != node ||
            tcp_state[receiver] == 0 || tcp_state[receiver + 1] != node ||
            event[PK_META_0] > NONE - event[PK_SIZE]) {
            set_semantic_error(error, 54, node);
            return false;
        }
        if (!tcp_receive_range(
            flow, event[PK_META_0], event[PK_META_0] + event[PK_SIZE], error, params, tcp_state
        )) {
            return false;
        }
        ulong ack_payload;
        if (!allocate_tcp_payload(node, node_state, params, ack_payload) ||
            node_state[node_base + N_COUNTER_2] == NONE ||
            node_state[node_base + N_COUNTER_0] == NONE) {
            set_semantic_error(error, 55, node);
            return false;
        }
        node_state[node_base + N_COUNTER_2] += 1;
        node_state[node_base + N_COUNTER_0] += 1;
        if (!record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals
        )) {
            return false;
        }
        ulong ack[EVENT_WORDS];
        packet_clear(ack);
        ack[E_TIME] = event[E_TIME];
        ack[E_PHASE] = 1;
        ack[PK_ID] = ack_payload;
        ack[PK_FLOW] = flow;
        ack[PK_SIZE] = tcp_state[receiver + 2];
        ack[PK_KIND] = TCP_ACK_PACKET;
        ack[PK_META_0] = tcp_state[receiver + 3];
        ack[PK_META_1] = event[PK_SIZE];
        ack[PK_META_2] = event[PK_META_1];
        if (!source_queue_insert<MECHANISMS>(node, ack, error, queue_meta, queue_records) ||
            !record_sourced(node, ack, error, params, summary, observation_meta, observed)) {
            return false;
        }
        if (node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0) {
            node_state[node_base + N_READY_PENDING] = 1;
            return emit_child(
                node, event, node, TX_READY, event[E_TIME], ack, error, params, node_state,
                fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
                tcp_state);
        }
        return true;
    }

    if (kind == REMOTE_ARRIVAL && role == HOST &&
        (event[PK_KIND] & PK_KIND_MASK) == TCP_ACK_PACKET) {
        ulong flow = event[PK_FLOW];
        ulong flow_base = flow * FLOW_WORDS;
        ulong generator = SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
        if (flow >= params[P_FLOW_COUNT] || flows[flow_base] != node ||
            generators[generator + G_VALID] == 0 ||
            generators[generator + G_OWNER] != node || generators[generator + G_KIND] != 1) {
            set_semantic_error(error, 56, node);
            return false;
        }
        if (!record_arrival(
            node, event, 3, error, params, summary, observation_meta, observed, arrivals
        ) || generators[generator + G_FEEDBACK] == NONE) {
            set_semantic_error(error, 57, node);
            return false;
        }
        generators[generator + G_FEEDBACK] += 1;
        ulong acknowledgment = min(event[PK_META_0], generators[generator + G_TCP_NEXT]);
        bool handled_ack = false;
        bool retransmit = false;
        ulong retransmit_sequence = 0;
        bool fill = false;
        bool acknowledged_new = false;
        ulong flight_before = generators[generator + G_TCP_FLIGHT];

        if (acknowledgment > generators[generator + G_TCP_HIGHEST_ACK]) {
            ulong acknowledged_bytes =
                acknowledgment - generators[generator + G_TCP_HIGHEST_ACK];
            ulong rtt_sample = event[E_TIME] >= event[PK_META_2]
                ? max(event[E_TIME] - event[PK_META_2], 1ul) : 1;
            generators[generator + G_TCP_RTO] = update_rto(
                generators[generator + G_TCP_SRTT],
                generators[generator + G_TCP_RTTVAR], rtt_sample
            );
            controller_new_ack(
                generators + generator + G_CONTROL, acknowledged_bytes, event[E_TIME],
                rtt_sample, acknowledgment
            );
            generators[generator + G_TCP_FLIGHT] =
                flight_before > acknowledged_bytes ? flight_before - acknowledged_bytes : 0;
            generators[generator + G_TCP_HIGHEST_ACK] = acknowledgment;
            generators[generator + G_TCP_DUP_ACKS] = 0;
            if (generators[generator + G_TCP_TIMER_ACTIVE] != 0) {
                if (!heap_remove_timer(
                    node,
                    flow,
                    generators[generator + G_TCP_TIMER_ATTEMPT],
                    generators[generator + G_TCP_TIMER_DEADLINE],
                    error,
                    params,
                    fel_meta,
                    fel_records,
                    stream_state,
                    tcp_state
                )) {
                    return false;
                }
                generators[generator + G_TCP_TIMER_ACTIVE] = 0;
            }
            if (generators[generator + G_CONTROL + CTL_PHASE] == TCP_FAST_RECOVERY &&
                acknowledgment < generators[generator + G_TCP_RECOVERY_HIGH]) {
                retransmit = true;
                retransmit_sequence = acknowledgment;
            }
            fill = acknowledgment < generators[generator + G_TCP_TOTAL];
            acknowledged_new = true;
            handled_ack = true;
        } else if (acknowledgment == generators[generator + G_TCP_HIGHEST_ACK] &&
            acknowledgment < generators[generator + G_TCP_TOTAL] && flight_before != 0) {
            ulong recovery_high = generators[generator + G_TCP_NEXT];
            bool fast = controller_duplicate_ack(
                generators + generator + G_CONTROL, flight_before, event[E_TIME]
            );
            generators[generator + G_TCP_DUP_ACKS] =
                generators[generator + G_CONTROL + CTL_DUP_ACKS];
            if (fast) {
                generators[generator + G_TCP_RECOVERY_HIGH] = recovery_high;
                generators[generator + G_CONTROL + CTL_RECOVERY_HIGH] = recovery_high;
                if (generators[generator + G_TCP_TIMER_ACTIVE] != 0) {
                    if (!heap_remove_timer(
                        node,
                        flow,
                        generators[generator + G_TCP_TIMER_ATTEMPT],
                        generators[generator + G_TCP_TIMER_DEADLINE],
                        error,
                        params,
                        fel_meta,
                        fel_records,
                        stream_state,
                        tcp_state
                    )) {
                        return false;
                    }
                    generators[generator + G_TCP_TIMER_ACTIVE] = 0;
                }
                retransmit = true;
                retransmit_sequence = acknowledgment;
            } else if (generators[generator + G_TCP_DUP_ACKS] > 3) {
                fill = true;
            }
            handled_ack = true;
        }

        generators[generator + G_OUTSTANDING] = generators[generator + G_TCP_FLIGHT];
        generators[generator + G_UNACKNOWLEDGED] = generators[generator + G_TCP_FLIGHT];
        if (acknowledged_new && !tcp_ledger_acknowledge(
            flow, acknowledgment, error, params, tcp_state
        )) {
            return false;
        }
        if (!handled_ack) {
            return true;
        }
        bool scheduled = generators[generator + G_STATUS] == 0;
        if (scheduled && !retransmit) {
            return true;
        }
        return prepare_tcp_attempts<MECHANISMS>(
            node, flow, event, retransmit, retransmit_sequence, fill && !scheduled, scheduled,
            error, params, node_state, generators, fel_meta, fel_records, queue_meta,
            queue_records, remote_meta, remote_staging, stream_state, stream_records, summary,
            observation_meta, observed, tcp_state
        );
    }

    // P15: a queue pair's timeout precedes the TCP handler, whose armed/owned check would fault on
    // a timeout record a queue pair owns.
    if (MECHANISMS && kind == RETRANSMISSION_TIMEOUT && role == HOST &&
        event[PK_FLOW] < params[P_FLOW_COUNT] &&
        generators[SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS + G_VALID] != 0 &&
        generators[SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS + G_KIND] == GENERATOR_KIND_ROCE) {
        return roce_timeout(
            node, event, popped_timer_owner, error, params, node_state, generators, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }

    if (kind == RETRANSMISSION_TIMEOUT && role == HOST) {
        ulong flow = event[PK_FLOW];
        ulong generator = SOURCE_FLOW_ROW(flow, params) * GENERATOR_WORDS;
        bool armed = flow < params[P_FLOW_COUNT] && generators[generator + G_VALID] != 0 &&
            generators[generator + G_OWNER] == node && generators[generator + G_KIND] == 1 &&
            generators[generator + G_TCP_TIMER_ACTIVE] != 0 &&
            generators[generator + G_TCP_TIMER_ATTEMPT] == event[E_PAYLOAD] &&
            generators[generator + G_TCP_TIMER_DEADLINE] == event[E_TIME];
        // Live-state contract (T20g item 2): the flow's owned heap record is live exactly when it
        // matches the armed timer. Eager removal makes the two conditions equivalent, so any
        // disagreement is a corrupted slot index rather than a modelling condition. A record owned
        // by no flow is legacy import residue, which stays lazily recognized.
        bool owned = popped_timer_owner != NONE && popped_timer_owner == flow;
        if (armed != owned) {
            set_semantic_error(error, 61, node);
            return false;
        }
        if (!armed) {
            return true;
        }
        generators[generator + G_TCP_TIMER_ACTIVE] = 0;
        ulong flight = generators[generator + G_TCP_FLIGHT];
        controller_timeout(generators + generator + G_CONTROL, flight);
        generators[generator + G_TCP_RTO] = min(
            saturating_mul_u64(generators[generator + G_TCP_TIMER_RTO], 2), TCP_MAX_RTO
        );
        return prepare_tcp_attempts<MECHANISMS>(
            node, flow, event, true, generators[generator + G_TCP_HIGHEST_ACK], false, false,
            error, params, node_state, generators, fel_meta, fel_records, queue_meta,
            queue_records, remote_meta, remote_staging, stream_state, stream_records, summary,
            observation_meta, observed, tcp_state
        );
    }

    if (kind == REMOTE_ARRIVAL && role == HOST) {
        ulong flow_base = event[PK_FLOW] * FLOW_WORDS;
        ulong packet_kind = event[PK_KIND] & PK_KIND_MASK;
        // P15: queue-pair data at its receiver, ACK and NACK at its sender, and host-link PFC
        // frames (switches pausing this host's egress).
        if (MECHANISMS && packet_kind == ROCE_DATA_PACKET) {
            return roce_data_arrival(
                node, event, error, params, node_state, flows, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, arrivals, tcp_state);
        }
        if (MECHANISMS && (packet_kind == ROCE_ACK_PACKET || packet_kind == ROCE_NACK_PACKET)) {
            return roce_feedback_arrival(
                node, event, packet_kind == ROCE_NACK_PACKET, error, params, node_state,
                generators, flows, fel_meta, fel_records, remote_meta, remote_staging,
                stream_state, stream_records, summary, observation_meta, observed, arrivals,
                tcp_state);
        }
        // P16 H2: a stage notify's arrival (Scalar's `host_notify_arrival`): the stage pass after
        // this event advances its successors by the chunk; nothing else is counted or observed.
        if (MECHANISMS && packet_kind == STAGE_NOTIFY_PACKET) {
            if (event[PK_FLOW] >= params[P_FLOW_COUNT] || flows[flow_base + 1] != node) {
                set_semantic_error(error, 106, node);
                return false;
            }
            return true;
        }
        if (MECHANISMS && packet_kind == PFC_PACKET) {
            return pfc_frame_arrival<MECHANISMS>(
                node, event, role, error, params, node_state, generators, queue_meta,
                queue_records, scheduler_state, fel_meta, fel_records, remote_meta,
                remote_staging, stream_state, stream_records, tcp_state);
        }
        if (MECHANISMS && packet_kind == DCQCN_CNP_PACKET) {
            return dcqcn_cnp_arrival(
                node, event, error, params, generators, flows, summary, observation_meta,
                observed, arrivals);
        }
        if (MECHANISMS && packet_kind == DATA_PACKET &&
            event[PK_FLOW] < params[P_FLOW_COUNT] &&
            flows[flow_base + 1] == node) {
            ulong receiver = tcp_state[params[P_TCP_RECEIVER_OFFSET] +
                                       TARGET_FLOW_ROW(event[PK_FLOW], params) * TCP_RECEIVER_WORDS];
            if (receiver == DCQCN_RECEIVER_NO_CNP || receiver == DCQCN_RECEIVER_LAST_CNP) {
                return dcqcn_data_arrival(
                    node, event, error, params, node_state, fel_meta, fel_records, queue_meta,
                    queue_records, remote_meta, remote_staging, stream_state, stream_records,
                    summary, observation_meta, observed, arrivals, tcp_state);
            }
        }
        ulong disposition = 2;
        if (
            (event[PK_KIND] & PK_KIND_MASK) == FEEDBACK_PACKET &&
            event[PK_FLOW] < params[P_FLOW_COUNT] &&
            generators[SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS] != 0 &&
            generators[SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS + 1] == node
        ) {
            ulong generator_base = SOURCE_FLOW_ROW(event[PK_FLOW], params) * GENERATOR_WORDS;
            if (generators[generator_base + 8] == NONE) {
                set_semantic_error(error, 22, node);
                return false;
            }
            generators[generator_base + 8] += 1;
            disposition = 3;
        } else {
            ulong expected =
                ((event[PK_KIND] & PK_KIND_MASK) == DATA_PACKET ||
                 (event[PK_KIND] & PK_KIND_MASK) == TCP_DATA_PACKET)
                    ? flows[flow_base + 1] : flows[flow_base];
            if (expected != node) {
                set_semantic_error(error, 23, node);
                return false;
            }
            if (node_state[node_base + N_COUNTER_2] == NONE) {
                set_semantic_error(error, 24, node);
                return false;
            }
            node_state[node_base + N_COUNTER_2] += 1;
        }
        return record_arrival(
            node,
            event,
            disposition,
            error,
            params,
            summary,
            observation_meta,
            observed,
            arrivals
        );
    }

    set_semantic_error(error, 25, node);
    return false;
}

__device__ __forceinline__ bool hydrate_tx_complete_event(
    ulong node,
    ulong *event,
    ulong *error,
    const ulong *in_service
) {
    if (event[E_KIND] != TX_COMPLETE) {
        return true;
    }
    ulong service = node * EVENT_WORDS;
    if (in_service[service + PK_ID] != event[E_PAYLOAD]) {
        set_semantic_error(error, 15, node);
        return false;
    }
    for (uint word = PK_ID; word <= PK_META_2; ++word) {
        event[word] = in_service[service + word];
    }
    return true;
}

// T21 fix 2 — per-round FEL root cache accessors. Transliterated word for word in
// `metal_kernels.metal`; the two must stay in lockstep or the backends diverge.
//
// CORRECTNESS. `fel_peek`'s read set is the LP stream metadata, that LP's active-stream entries,
// the selected stream's header, `fel_meta`, `fel_records` and `stream_records`. Between
// `days_horizon_sweep`'s evaluation and the reset/count + prepare/write reads, the only device
// writes are horizon control/cache output, reset's `lp_state` error words,
// `remote_meta[node * META_WORDS + 3]` (legacy path), and the channel BATCH quadruple at
// `P_CHANNEL_BATCH_OFFSET + channel * CHANNEL_BATCH_WORDS` (the P18 round-start snapshot, which
// reads the channel stream headers but does not write them). None of those is in the read set —
// the batch quadruple is a different region of `stream_state` from the per-channel stream headers
// `fel_peek` reads — so the cached answer is the answer a recomputed query would return.
static __device__ inline ulong round_scratch_cache(const ulong *params) {
    return params[P_ROUND_SCRATCH_OFFSET];
}

static __device__ inline void store_fel_root(
    ulong *stream_state,
    const ulong *params,
    ulong node,
    bool present,
    ulong time
) {
    ulong slot = round_scratch_cache(params) + node * ROUND_SCRATCH_CACHE_WORDS;
    stream_state[slot] = present ? time : 0;
    stream_state[slot + 1] = present ? 1 : 0;
}

static __device__ inline bool load_fel_root(
    const ulong *stream_state,
    const ulong *params,
    ulong node,
    ulong &time
) {
    ulong slot = round_scratch_cache(params) + node * ROUND_SCRATCH_CACHE_WORDS;
    time = stream_state[slot];
    return stream_state[slot + 1] != 0;
}

// T21 fix 1 — the per-block reduction partials, `CONTROL_SWEEP_BLOCKS * ROUND_SCRATCH_PARTIAL_WORDS`
// words appended after the FEL-root cache in the same scratch region.
//
// Lane 0 writes only its block's row. It publishes the identity directly for an empty block
// or the result after the block reduction. The combine reads every row in a later dispatch.
static __device__ inline ulong round_scratch_partials(const ulong *params) {
    return params[P_ROUND_SCRATCH_OFFSET] +
        params[P_NODE_COUNT] * ROUND_SCRATCH_CACHE_WORDS;
}

static __device__ inline void store_round_partial(
    ulong *stream_state,
    const ulong *params,
    ulong block,
    ulong slot,
    ulong value
) {
    stream_state[
        round_scratch_partials(params) +
        block * ROUND_SCRATCH_PARTIAL_WORDS +
        slot
    ] = value;
}

static __device__ inline ulong load_round_partial(
    const ulong *stream_state,
    const ulong *params,
    ulong block,
    ulong slot
) {
    return stream_state[
        round_scratch_partials(params) +
        block * ROUND_SCRATCH_PARTIAL_WORDS +
        slot
    ];
}

// O1.4 — one count per block in the widest configurable per-LP grid. The host sizes this tail to
// max(P_NODE_COUNT, 1), because one thread per block is the widest supported geometry. Dispatch A
// writes every launched slot; Dispatch B reads only those previous-dispatch values.
static __device__ inline ulong round_scratch_compaction_counts(const ulong *params) {
    return round_scratch_partials(params) +
        CONTROL_SWEEP_BLOCKS * ROUND_SCRATCH_PARTIAL_WORDS;
}

static __device__ inline void store_compaction_count(
    ulong *stream_state,
    const ulong *params,
    ulong block,
    ulong value
) {
    stream_state[round_scratch_compaction_counts(params) + block] = value;
}

static __device__ inline ulong load_compaction_count(
    const ulong *stream_state,
    const ulong *params,
    ulong block
) {
    return stream_state[round_scratch_compaction_counts(params) + block];
}

// The horizon kernels launch 32 full warps per block. Reduce unsigned times
// lexicographically: only lanes with the least high word can supply the low word.
// Vote on validity separately because a real head can have all 64 bits set.
__device__ __forceinline__ void reduce_horizon_warp(ulong &minimum, bool &valid) {
    constexpr uint mask = 0xffffffffu;
    uint high = valid ? uint(minimum >> 32) : ~0u;
    uint best_high = __reduce_min_sync(mask, high);
    uint low = valid && high == best_high ? uint(minimum) : ~0u;
    uint best_low = __reduce_min_sync(mask, low);
    valid = __any_sync(mask, valid);
    minimum = valid ? (ulong(best_high) << 32) | best_low : 0;
}

// T21 fix 1 — the horizon's Θ(N) FEL-root sweep, on the whole grid.
//
// This is the most expensive of the five re-gridded phases: it is the one that pays `fel_peek` per
// LP, which `evidence/P12/perround-upperbound.md` §1.5.2 priced at ≈208 useful bytes per LP.
//
// The reduction is `min` under a validity flag. `min` is commutative, associative and idempotent,
// with identity "invalid", so the reduced value is the same for EVERY partition of the LPs — which
// is why moving from one block's 1,024-lane stride to a 128-block grid-stride cannot move a
// complete-state byte. Each block publishes `{minimum, validity}`; `days_horizon` combines them in
// the next dispatch.
extern "C" __global__ void days_horizon_sweep(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong minima[32];
    __shared__ uint validity[32];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    ) {
        return;
    }
    ulong block_first = ulong(blockIdx.x) * ulong(blockDim.x);
    if (block_first >= OWNED_LP_COUNT) {
        if (lane == 0) {
            store_round_partial(stream_state, params, blockIdx.x, 0, 0);
            store_round_partial(stream_state, params, blockIdx.x, 1, 0);
        }
        return;
    }
    ulong first = block_first + ulong(threadIdx.x);
    ulong stride = ulong(gridDim.x) * ulong(blockDim.x);
    ulong minimum = 0;
    bool valid = false;
    for (ulong index = first; index < OWNED_LP_COUNT; index += stride) {
        ulong node = OWNED_LP(index);
        ulong candidate;
        bool present = fel_root_time(
            node,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records,
            candidate
        );
        // T21 fix 2: the round's single evaluation of this node's FEL root.
        store_fel_root(stream_state, params, node, present, candidate);
        if (present && (!valid || candidate < minimum)) {
            minimum = candidate;
            valid = true;
        }
    }
    reduce_horizon_warp(minimum, valid);
    if (lane % 32 == 0) {
        minima[lane / 32] = minimum;
        validity[lane / 32] = valid;
    }
    __syncthreads();
    if (lane >= 32) {
        return;
    }
    minimum = minima[lane];
    valid = validity[lane] != 0;
    reduce_horizon_warp(minimum, valid);
    if (lane == 0) {
        store_round_partial(stream_state, params, blockIdx.x, 0, minimum);
        store_round_partial(stream_state, params, blockIdx.x, 1, ulong(valid));
    }
}

// T21 fix 1 — the horizon combine. Reduces `days_horizon_sweep`'s per-block partials and keeps
// every control write, so the frontier and the exclusive horizon are still decided in one place.
//
// The guard below is `days_horizon_sweep`'s, word for word. Nothing between the two dispatches
// writes a word the guard reads — the sweep writes only the FEL cache and its own partial row —
// so both dispatches take the same branch, and the combine never reads partials the sweep skipped.
extern "C" __global__ void days_horizon(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong minima[32];
    __shared__ uint validity[32];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    ) {
        return;
    }
    ulong minimum = 0;
    bool valid = false;
    for (
        ulong block = lane;
        block < CONTROL_SWEEP_BLOCKS;
        block += 1024
    ) {
        if (load_round_partial(stream_state, params, block, 1) == 0) {
            continue;
        }
        ulong candidate = load_round_partial(stream_state, params, block, 0);
        if (!valid || candidate < minimum) {
            minimum = candidate;
            valid = true;
        }
    }
    reduce_horizon_warp(minimum, valid);
    if (lane % 32 == 0) {
        minima[lane / 32] = minimum;
        validity[lane / 32] = valid;
    }
    __syncthreads();
    if (lane >= 32) {
        return;
    }
    minimum = minima[lane];
    valid = validity[lane] != 0;
    reduce_horizon_warp(minimum, valid);
    if (lane != 0) {
        return;
    }
    if (
        !valid ||
        (control[C_RUN_END_HI] == 0 && minimum >= control[C_RUN_END_LO])
    ) {
        control[C_DONE] = 1;
        return;
    }
    control[C_FRONTIER] = minimum;
    ulong horizon_lo = control[C_RUN_END_LO];
    ulong horizon_hi = control[C_RUN_END_HI];
    if (params[P_HAS_LOOKAHEAD] != 0) {
        ulong candidate_lo = minimum + params[P_LOOKAHEAD];
        ulong candidate_hi = candidate_lo < minimum ? 1 : 0;
        if (
            candidate_hi < horizon_hi ||
            (candidate_hi == horizon_hi && candidate_lo < horizon_lo)
        ) {
            horizon_lo = candidate_lo;
            horizon_hi = candidate_hi;
        }
    }
    control[C_HORIZON_LO] = horizon_lo;
    control[C_HORIZON_HI] = horizon_hi;
}

// O1.4 dispatch A — `days_round_prepare`'s Θ(N) + Θ(C) resets plus one eligible count per
// configurable per-LP block.
//
// `evidence/P12/aterm-fixes.md` §3.4 item 2. The reset writes need NO cross-block communication:
// each thread owns whole LPs and whole channels, every word is written by exactly one thread, and
// nothing here reads a word any other thread writes. They are per-word-disjoint from compaction —
// `L_FINISHED` is `lp_state` word 0, while reset owns the error words other than the tagged
// `L_ERROR_ARENA`. That word remains the cumulative successful-attempt continuation count; an
// actual capacity error overwrites it and terminates the attempt. The eligible sum uses only a
// deterministic in-block scan and publishes one word owned by that block.
//
// It runs immediately before `days_round_prepare`. A disabled block writes NONE rather than
// returning without publishing, so the next dispatch consumes an explicit previous-dispatch guard
// snapshot instead of reading any control word that it also writes. It writes no control word.
extern "C" __global__ void days_round_reset(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong counts[1024];
    bool enabled = !(
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    );
    if (!enabled) {
        if (lane == 0) {
            store_compaction_count(stream_state, params, blockIdx.x, NONE);
        }
        return;
    }

    ulong first = ulong(blockIdx.x) * ulong(blockDim.x) + ulong(lane);
    ulong stride = ulong(gridDim.x) * ulong(blockDim.x);
    if (params[P_STREAMS_ENABLED] != 0) {
        // P18 ring writes: each channel's round-start snapshot, read by its producer
        // (`append_remote`) and its publish (`days_exchange_merge`). See `append_remote` for the
        // quadruple's layout. With order checks, word 3 is the round's exclusive horizon minus
        // one, so `time <= word 3` is `before_horizon(time)`: the horizon is at most 2^64 (the
        // run end), and a round with horizon 0 processes nothing.
        ulong horizon_last = 0;
        if (params[P_STREAM_ORDER_CHECKS] != 0) {
            horizon_last = control[C_HORIZON_HI] != 0
                ? NONE
                : control[C_HORIZON_LO] - min(control[C_HORIZON_LO], 1ul);
        }
        for (
            ulong channel = first;
            channel < params[P_CHANNEL_COUNT];
            channel += stride
        ) {
            ulong batch =
                params[P_CHANNEL_BATCH_OFFSET] +
                channel * CHANNEL_BATCH_WORDS;
            ulong stream_base = channel * META_WORDS;
            ulong count = stream_state[stream_base + 3];
            stream_state[batch] = 0;
            stream_state[batch + 1] = (stream_state[stream_base + 2] + count) %
                max(stream_state[stream_base + 1], 1ul);
            stream_state[batch + 2] = count;
            stream_state[batch + 3] = horizon_last;
#ifdef DAYS_MERGE_AUDIT
            stream_state[VISIBILITY_ROW(params, channel)] = VISIBILITY_FNV_BASIS;
            stream_state[VISIBILITY_ROW(params, channel) + 1] = 0;
#endif
        }
    }
    ulong local_count = 0;
    if (first < OWNED_LP_COUNT) {
        ulong node = OWNED_LP(first);
        ulong state = node * LP_STATE_WORDS;
        lp_state[state + L_ERROR] = 0;
        lp_state[state + L_ERROR_NODE] = NONE;
        lp_state[state + L_ERROR_CAPACITY] = 0;
        lp_state[state + L_ERROR_DEMAND] = 0;
        if (params[P_STREAMS_ENABLED] == 0) {
            remote_meta[node * META_WORDS + 3] = 0;
        }
        ulong time;
        local_count = ulong(
            load_fel_root(stream_state, params, node, time) &&
            before_horizon(time, control)
        );
    }

    counts[lane] = local_count;
    __syncthreads();
    for (uint offset = 1; offset < blockDim.x; offset <<= 1) {
        ulong addend = lane >= offset ? counts[lane - offset] : 0;
        __syncthreads();
        counts[lane] += addend;
        __syncthreads();
    }
    if (lane + 1 == blockDim.x) {
        store_compaction_count(stream_state, params, blockIdx.x, counts[lane]);
    }
}

// O1.4 dispatch B — stable write from per-block counts published by the previous dispatch.
// No control word this kernel writes is part of its guard: NONE in this block's count slot is the
// disabled-attempt snapshot. Each block derives its exclusive base by summing the same immutable
// count plane, then an in-block scan assigns ascending ranks to ascending node ids.
extern "C" __global__ void days_round_prepare(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong counts[1024];
    __shared__ ulong block_base;
    __shared__ ulong active_total;
    ulong block_count = load_compaction_count(stream_state, params, blockIdx.x);
    if (block_count == NONE) {
        return;
    }

    ulong node = ulong(blockIdx.x) * ulong(blockDim.x) + ulong(lane);
    ulong local_count = 0;
    if (node < OWNED_LP_COUNT) {
#if DAYS_ROUND_MODULE == 2
        node = OWNED_LP(node);
#endif
        ulong time;
        if (
            load_fel_root(stream_state, params, node, time) &&
            before_horizon(time, control)
        ) {
            local_count += 1;
        }
    }

    counts[lane] = local_count;
    __syncthreads();
    for (uint offset = 1; offset < blockDim.x; offset <<= 1) {
        ulong addend = lane >= offset ? counts[lane - offset] : 0;
        __syncthreads();
        counts[lane] += addend;
        __syncthreads();
    }

    if (lane == 0) {
        ulong base = 0;
        ulong total = 0;
        for (ulong block = 0; block < gridDim.x; ++block) {
            ulong count = load_compaction_count(stream_state, params, block);
            if (block < blockIdx.x) {
                base += count;
            }
            total += count;
        }
        block_base = base;
        active_total = total;
    }
    __syncthreads();

    if (active_total > params[P_WORKLIST_CAPACITY]) {
        if (blockIdx.x == 0 && lane == 0) {
            control[C_ERROR] = ERROR_CAPACITY;
            control[C_ERROR_ARENA] = ARENA_WORKLIST;
            control[C_ERROR_NODE] = NONE;
            control[C_ERROR_CAPACITY] = params[P_WORKLIST_CAPACITY];
            control[C_ERROR_DEMAND] = active_total;
        }
        return;
    }

    if (local_count != 0) {
        ulong write = block_base + counts[lane] - local_count;
        worklist[write] = node;
        lp_state[node * LP_STATE_WORDS + L_FINISHED] = 0;
    }
    __syncthreads();
    if (lane == 0 && blockIdx.x + 1 == gridDim.x) {
        control[C_ACTIVE] = active_total;
        control[C_OUTBOX] = 0;
        control[C_CONTINUATION] = 1;
    }
}

// Also included by the Rust graph builder. Each participating lane owns one worklist entry.
constexpr uint ROUND_LPS_PER_WARP = uint(
#include "cuda_round_lps_per_warp.inc"
);
static_assert(ROUND_LPS_PER_WARP >= 1 && ROUND_LPS_PER_WARP <= 32);

// P14: the round kernel, built twice from one body (`cuda_round_body.inc`, included verbatim).
// `MECHANISMS` selects whether the DCQCN and PFC transitions are compiled in; every Lane B entry
// point is guarded by it, so in the plain build the compiler proves each mechanism branch dead. The
// host launches exactly one build per run, chosen from the image (`RoundKernel::for_image`), and
// refuses the plain build on any plan holding DCQCN or PFC state
// (`device_mechanism::plain_round_kernel_refusal`); the plain build has no device-side stop.
//
// Each build lives in its own module (`DAYS_ROUND_MODULE`), at the round slot of an otherwise
// identical module: a module carrying both round kernels moves every kernel placed after the
// first one, and that placement alone cost device time (`evidence/P14/modprobe-ab.md`).
//
// The body is included, not called: compiled through a forwarding function it loses the hoisting
// of launch-constant `params` loads, and neither build matches its reference's machine code
// (`evidence/P14/zero-cost-diagnosis.md` §1.4, §2.2). Included, the plain build is `main`'s
// `days_round` and the mechanisms build is the P14 control's, instruction for instruction on sm_89.

#if DAYS_ROUND_MODULE == 0
// The plain build: images without DCQCN or PFC state.
extern "C" __global__ __launch_bounds__(256) void days_round(DAYS_BUFFERS) {
    constexpr bool MECHANISMS = false;
#include "cuda_round_body.inc"
}
#else
// The mechanisms build: every image, including DCQCN and PFC state. It states one resident block
// per SM: with `__launch_bounds__(256)` alone, CUDA 13.0's ptxas targets 128 registers on sm_121
// for this body and spills; with the minimum stated it allocates 232 and does not (sm_86 and sm_89
// are unchanged).
extern "C" __global__ __launch_bounds__(256, 1) void days_round_mechanisms(DAYS_BUFFERS) {
    constexpr bool MECHANISMS = true;
#include "cuda_round_body.inc"
}
#endif

// Both round-control launches use 32 whole warps. NONE is the unsigned
// minimum's identity. The unfinished vote is independent of the winning LP.
__device__ __forceinline__ void reduce_round_control_warp(ulong &first_error, uint &unfinished) {
    constexpr uint mask = 0xffffffffu;
    uint high = uint(first_error >> 32);
    uint best_high = __reduce_min_sync(mask, high);
    uint low = high == best_high ? uint(first_error) : ~0u;
    first_error = (ulong(best_high) << 32) | __reduce_min_sync(mask, low);
    unfinished = __any_sync(mask, unfinished);
}

// T21 fix 1 — the round-control scans, on the whole grid.
//
// One active-worklist scan, two partition-free reductions. `days_round_reset` cleared every LP's
// error state before `days_round_prepare` built this round's canonical ascending unique worklist;
// between prepare and this sweep, only `days_round` can change error or finished state, and it runs
// only worklist LPs. Every LP outside the worklist therefore contributes the identity element.
//
// `first_error` is a `min` over errored worklist LP indices: each thread keeps the first such LP in
// its ascending active-index subsequence, and the tree takes the smallest of those, so the answer
// is the global smallest for every partition. `unfinished` is an `OR`. Neither depends on how the
// worklist was divided, and the active set needs no construction beyond the existing compaction.
extern "C" __global__ void days_round_control_sweep(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong first_errors[32];
    __shared__ uint unfinished_lanes[32];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 1
    ) {
        return;
    }

    ulong block_first = ulong(blockIdx.x) * ulong(blockDim.x);
    if (block_first >= control[C_ACTIVE]) {
        if (lane == 0) {
            store_round_partial(stream_state, params, blockIdx.x, 0, NONE);
            store_round_partial(stream_state, params, blockIdx.x, 1, 0);
        }
        return;
    }
    ulong first = block_first + ulong(threadIdx.x);
    ulong stride = ulong(gridDim.x) * ulong(blockDim.x);
    ulong first_error = NONE;
    uint unfinished = 0;
    for (ulong active = first; active < control[C_ACTIVE]; active += stride) {
        ulong node = worklist[active];
        ulong state = node * LP_STATE_WORDS;
        if (first_error == NONE && lp_state[state + L_ERROR] != 0) {
            first_error = node;
        }
        if (unfinished == 0 && lp_state[state + L_FINISHED] == 0) {
            unfinished = 1;
        }
        if (first_error != NONE && unfinished != 0) {
            break;
        }
    }
    reduce_round_control_warp(first_error, unfinished);
    if (lane % 32 == 0) {
        first_errors[lane / 32] = first_error;
        unfinished_lanes[lane / 32] = unfinished;
    }
    __syncthreads();
    if (lane >= 32) {
        return;
    }
    first_error = first_errors[lane];
    unfinished = unfinished_lanes[lane];
    reduce_round_control_warp(first_error, unfinished);
    if (lane == 0) {
        store_round_partial(stream_state, params, blockIdx.x, 0, first_error);
        store_round_partial(stream_state, params, blockIdx.x, 1, ulong(unfinished));
    }
}

// T21 fix 1 — the round-control combine. The guard is `days_round_control_sweep`'s, word for word,
// and nothing between the two dispatches writes a word it reads.
extern "C" __global__ void days_round_control(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong first_errors[32];
    __shared__ uint unfinished_lanes[32];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 1
    ) {
        return;
    }

    ulong first_error = NONE;
    uint unfinished = 0;
    for (
        ulong block = lane;
        block < CONTROL_SWEEP_BLOCKS;
        block += 1024
    ) {
        first_error = min(
            first_error,
            load_round_partial(stream_state, params, block, 0)
        );
        unfinished |= uint(load_round_partial(stream_state, params, block, 1) != 0);
    }
    reduce_round_control_warp(first_error, unfinished);
    if (lane % 32 == 0) {
        first_errors[lane / 32] = first_error;
        unfinished_lanes[lane / 32] = unfinished;
    }
    __syncthreads();
    if (lane >= 32) {
        return;
    }
    first_error = first_errors[lane];
    unfinished = unfinished_lanes[lane];
    reduce_round_control_warp(first_error, unfinished);
    if (lane != 0) {
        return;
    }
    if (first_error != NONE) {
        ulong state = first_error * LP_STATE_WORDS;
        control[C_ERROR] = lp_state[state + L_ERROR];
        control[C_ERROR_ARENA] = lp_state[state + L_ERROR_ARENA];
        control[C_ERROR_NODE] = lp_state[state + L_ERROR_NODE];
        control[C_ERROR_CAPACITY] = lp_state[state + L_ERROR_CAPACITY];
        control[C_ERROR_DEMAND] = lp_state[state + L_ERROR_DEMAND];
    } else if (unfinished != 0) {
        control[C_RELAUNCHES] += 1;
    } else {
        control[C_CONTINUATION] = 2;
    }
}

// The legacy (streams-disabled) exchange's node-ordered prefix scan: each producer's compaction
// base in the outbox, against the plane-wide outbox capacity. Its output depends on the partition,
// so it stays in one width-1 block over 1,024-lane contiguous chunks.
//
// The streams path never launches it (P18 ring writes): producers write the channel rings
// directly and `days_exchange_merge` publishes them.
extern "C" __global__ void days_exchange_prefix(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong sums[1024];
    __shared__ uint exceeded[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2
    ) {
        return;
    }

    ulong producers = params[P_NODE_COUNT];
    ulong capacity = params[P_OUTBOX_CAPACITY];
    ulong chunk = producers / 1024;
    ulong remainder = producers % 1024;
    ulong start = ulong(lane) * chunk + min(ulong(lane), remainder);
    ulong end = start + chunk + (ulong(lane) < remainder ? 1 : 0);
    ulong local_sum = 0;
    uint local_exceeded = 0;
    for (ulong producer = start; producer < end; ++producer) {
        ulong base = producer * META_WORDS;
        ulong count = remote_meta[base + 3];
        local_sum = saturating_add_ulong(local_sum, count);
        local_exceeded |= uint(local_sum > capacity);
    }

    sums[lane] = local_sum;
    exceeded[lane] = local_exceeded;
    __syncthreads();
    for (uint offset = 1; offset < 1024; offset <<= 1) {
        ulong left_sum = lane >= offset ? sums[lane - offset] : 0;
        uint left_exceeded = lane >= offset ? exceeded[lane - offset] : 0;
        ulong own_sum = sums[lane];
        uint own_exceeded = exceeded[lane];
        __syncthreads();
        if (lane >= offset) {
            uint combined_exceeded = left_exceeded | own_exceeded;
            ulong combined_sum = saturating_add_ulong(left_sum, own_sum);
            combined_exceeded |= uint(combined_sum > capacity);
            sums[lane] = combined_sum;
            exceeded[lane] = combined_exceeded;
        }
        __syncthreads();
    }

    if (lane == 0 && exceeded[1023] != 0) {
        control[C_ERROR] = ERROR_CAPACITY;
        control[C_ERROR_ARENA] = ARENA_OUTBOX;
        control[C_ERROR_NODE] = NONE;
        control[C_ERROR_CAPACITY] = capacity;
        control[C_ERROR_DEMAND] = sums[1023];
    }
    __syncthreads();
    if (exceeded[1023] != 0) {
        return;
    }

    ulong write = sums[lane] - local_sum;
    for (ulong producer = start; producer < end; ++producer) {
        ulong base = producer * META_WORDS;
        remote_meta[base + 2] = write;
        write += remote_meta[base + 3];
    }
    __syncthreads();
    if (lane == 0) {
        control[C_OUTBOX] = sums[1023];
    }
}

// The legacy (streams-disabled) exchange's copy of each producer's staged events into its
// compacted outbox range. The streams path never launches it (P18 ring writes).
extern "C" __global__ void days_exchange_scatter(DAYS_BUFFERS) {
    uint global_thread = blockIdx.x * blockDim.x + threadIdx.x;
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2
    ) {
        return;
    }
    if (global_thread >= params[P_NODE_COUNT]) {
        return;
    }
    ulong producer = global_thread;
    ulong base = ulong(producer) * META_WORDS;
    ulong staging = remote_meta[base];
    ulong compact = remote_meta[base + 2];
    ulong count = remote_meta[base + 3];
    for (ulong index = 0; index < count; ++index) {
        copy_device_record(
            remote_staging,
            staging + index,
            outbox,
            compact + index
        );
    }
}

#ifdef DAYS_MERGE_AUDIT
// P17 merge (test hooks only): audits LP `node`'s active list after the merge against the list a
// full rebuild over every stream the LP owns would produce, without enumerating those streams.
//
// Invariant E: the list holds exactly one entry per non-empty stream the LP owns, carrying that
// stream's head key, plus exactly one `NONE` entry carrying the fallback heap's root key iff the
// heap is non-empty, and nothing else; when the heap is non-empty its entry is at index 0; and the
// count is within the list's capacity, `stream_state[meta + 1] + 1`. Locally, each entry is checked
// for a duplicate, for ownership (an inbound channel in the LP's channel prefix, its own service
// stream, or a generator whose flow it sources), for a non-empty stream and for the current key;
// any failure adds to MA_MISMATCHES. That makes the entries an injection into the LP's non-empty
// streams. Globally, the merge threads also count every non-empty stream once (thread `node`
// takes streams `node`, `node + N`, ...), into MA_NONEMPTY_STREAMS, against the entries into
// MA_STREAM_ENTRIES. The host checks, after each successful attempt, that the mismatches are zero
// and the two sums are equal; since the entries never exceed the non-empty streams in any round,
// equal sums over the run mean equal counts in every round, so the list is the full rebuild's set.
__device__ void merge_audit(
    ulong node,
    const ulong *params,
    const ulong *fel_meta,
    const ulong *fel_records,
    ulong *stream_state,
    const ulong *stream_records
#if DAYS_ROUND_MODULE == 2
    ,
    const ulong *partition,
    const ulong *remote_meta,
    ulong owned_index
#endif
) {
    ulong meta = params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
    ulong declared = stream_state[meta];
    ulong declared_count = stream_state[meta + 1];
    ulong active = stream_state[meta + 2];
    ulong count = stream_state[meta + 3];
    ulong mismatches = 0;
    ulong stream_entries = 0;
    ulong none_entries = 0;
    bool heap = fel_meta[node * META_WORDS + 3] != 0;
    if (count > declared_count + 1) {
        mismatches += 1;
        count = declared_count + 1;
    }
    for (ulong index = 0; index < count; ++index) {
        ulong entry = active + index * ACTIVE_STREAM_ENTRY_WORDS;
        ulong stream = stream_state[entry];
        for (ulong earlier = 0; earlier < index; ++earlier) {
            if (stream_state[active + earlier * ACTIVE_STREAM_ENTRY_WORDS] == stream) {
                mismatches += 1;
            }
        }
        ulong record = NONE;
        const ulong *records = stream_records;
        if (stream == NONE) {
            none_entries += 1;
            if (heap) {
                record = fel_meta[node * META_WORDS] * EVENT_WORDS;
                records = fel_records;
            }
        } else {
            stream_entries += 1;
            bool owned = false;
            if (stream < params[P_SERVICE_STREAM_BASE]) {
                for (ulong slot = 0; slot < declared_count; ++slot) {
                    ulong declared_stream = stream_state[declared + slot];
                    if (declared_stream >= params[P_SERVICE_STREAM_BASE]) {
                        break;
                    }
                    owned = owned || declared_stream == stream;
                }
            } else if (stream < params[P_GENERATOR_STREAM_BASE]) {
                owned = stream == params[P_SERVICE_STREAM_BASE] + node;
            } else if (stream < LOGICAL_STREAM_COUNT(params)) {
                // The hooks region's per-flow source table follows the LP rows.
                owned = stream_state[
                    params[P_MERGE_AUDIT_OFFSET] +
                    params[P_NODE_COUNT] * MERGE_AUDIT_WORDS +
                    stream - params[P_GENERATOR_STREAM_BASE]
                ] == node;
            }
            if (owned && stream_state[STREAM_META_ROW(stream, params) * META_WORDS + 3] != 0) {
                ulong capacity = stream_state[STREAM_META_ROW(stream, params) * META_WORDS + 1];
                ulong physical = stream_state[STREAM_META_ROW(stream, params) * META_WORDS + 2] % max(capacity, 1ul);
                record = stream_record_offset(stream, physical, params, stream_state);
            }
        }
        if (record == NONE) {
            mismatches += 1;
            continue;
        }
        for (uint word = 0; word < 4; ++word) {
            if (stream_state[entry + 1 + word] != records[record + word]) {
                mismatches += 1;
                break;
            }
        }
    }
    if (heap != (none_entries != 0)) {
        mismatches += 1;
    }
    if (heap && stream_state[active] != NONE) {
        mismatches += 1;
    }
    // P18 ring writes: other merge threads publish their channels (`count += b`) while this one
    // sweeps, so a channel's live count is racy here. Its count after the round's publish is
    // `count0 - pops + b`, from words no merge thread writes (`visibility_audit` checks that the
    // count before the publish is `count0 - pops`).
    ulong nonempty = 0;
#if DAYS_ROUND_MODULE == 2
    // Stripe physical metadata rows across the owned LPs. Only the channel prefix needs an ID.
    for (
        ulong stream = owned_index;
        stream < params[P_STREAM_COUNT];
        stream += OWNED_LP_COUNT
    ) {
#else
    for (
        ulong stream = node;
        stream < params[P_STREAM_COUNT];
        stream += params[P_NODE_COUNT]
    ) {
#endif
        ulong count = stream_state[stream * META_WORDS + 3];
        if (stream < params[P_SERVICE_STREAM_BASE]) {
            ulong batch = params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS;
            count = stream_state[batch + 2] - stream_state[VISIBILITY_ROW(params, stream) + 1] +
                stream_state[batch];
#if DAYS_ROUND_MODULE == 2
            // P18 stage 2b: a shadow ring is never published in its producer's partition.
            if (remote_meta[params[P_NODE_COUNT] * META_WORDS + stream] != NONE) {
                count = 0;
            }
#endif
        }
        nonempty += ulong(count != 0);
    }
    RECORD_MERGE(params, stream_state, node, MA_MISMATCHES, mismatches);
    RECORD_MERGE(params, stream_state, node, MA_NONEMPTY_STREAMS, nonempty);
    RECORD_MERGE(params, stream_state, node, MA_STREAM_ENTRIES, stream_entries);
}

// P18 ring writes (test hooks only): the visibility rule for inbound channel `channel` of LP
// `node`, checked at the publish step, before `count += b`. Since the snapshot (`days_round_reset`)
// the count changed by exactly the consumer's pops and never grew, so nothing was published early;
// the ring's tail is still `tail0`; the round's `b` records fit beside the snapshot's `count0`;
// and the `b` slots from `tail0` hash to what the producer wrote there, in emission order, so
// nothing else wrote them. Each failed clause adds one mismatch.
__device__ void visibility_audit(
    ulong node,
    ulong channel,
    const ulong *params,
    ulong *stream_state,
    const ulong *stream_records
) {
    ulong batch = params[P_CHANNEL_BATCH_OFFSET] + channel * CHANNEL_BATCH_WORDS;
    ulong written = stream_state[batch];
    ulong tail = stream_state[batch + 1];
    ulong pending = stream_state[batch + 2];
    ulong stream_base = channel * META_WORDS;
    ulong offset = stream_state[stream_base];
    ulong capacity = stream_state[stream_base + 1];
    ulong head = stream_state[stream_base + 2];
    ulong count = stream_state[stream_base + 3];
    ulong row = VISIBILITY_ROW(params, channel);
    ulong mismatches = 0;
    if (count > pending || count + stream_state[row + 1] != pending) {
        mismatches += 1;
    }
    if ((head + count) % max(capacity, 1ul) != tail) {
        mismatches += 1;
    }
    if (pending > capacity || written > capacity - pending) {
        mismatches += 1;
    } else {
        ulong hash = VISIBILITY_FNV_BASIS;
        for (ulong index = 0; index < written; ++index) {
            ulong word = offset + ((tail + index) % max(capacity, 1ul)) * CHANNEL_EVENT_WORDS;
            for (uint part = 0; part < CHANNEL_EVENT_WORDS; ++part) {
                hash = (hash ^ stream_records[word + part]) * VISIBILITY_FNV_PRIME;
            }
        }
        if (hash != stream_state[row]) {
            mismatches += 1;
        }
    }
    RECORD_MERGE(params, stream_state, node, MA_VISIBILITY_CHECKS, 1);
    RECORD_MERGE(params, stream_state, node, MA_VISIBILITY_MISMATCHES, mismatches);
}
#endif

// The producer owns its batch; the receiver records published occupancy after its pops.
__device__ __forceinline__ void record_channel_high_water(
    ulong offset, ulong *stream_state, ulong channel, ulong occupancy
) {
    stream_state[offset + channel] = max(stream_state[offset + channel], occupancy);
}

// Both entries share one body. The untracked entry retains the original streams and heap paths.
extern "C" __global__ void days_exchange_merge(DAYS_BUFFERS) {
    constexpr bool TRACK_CHANNEL_HIGH_WATER = false;
#include "cuda_exchange_merge_body.inc"
}

extern "C" __global__ void days_exchange_merge_tracked(DAYS_BUFFERS) {
    constexpr bool TRACK_CHANNEL_HIGH_WATER = true;
#include "cuda_exchange_merge_body.inc"
}

// T21 fix 1 — the finalize scans, on the whole grid.
//
// Four partition-free reductions: a `min` over the LP indices whose `L_ERROR` is set, and one
// CLAMPED SUM plus capacity flag for each of the three observation logs.
//
// The clamped sum is associative on non-negative values — `sat(sat(a,b),c) = min(a+b+c, 2^64-1) =
// sat(a,sat(b,c))`, because if `a+b` already saturates then so does the true total — so the
// multi-way clamped sum is `min(true total, 2^64-1)` for EVERY grouping. And every tree node's
// value is the clamped sum of its own subtree, hence at most the total, so a node exceeding the
// capacity implies the total does; the root re-checks the total. The flag is therefore exactly
// `clamped total > capacity`, again for every grouping. Neither the totals nor the flags can tell
// how the LPs were divided.
//
// Seven words per block: `{first_error, total0, exceeded0, total1, exceeded1, total2, exceeded2}`.
extern "C" __global__ void days_round_finalize_sweep(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong values[1024];
    __shared__ uint exceeded[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2
    ) {
        return;
    }

    ulong capacities[3] = {
        params[P_OBSERVED_CAPACITY],
        params[P_DEPARTURE_CAPACITY],
        params[P_ARRIVAL_CAPACITY]
    };
    ulong local_totals[3] = {0, 0, 0};
    uint local_exceeded[3] = {0, 0, 0};
    ulong first_error = NONE;
    ulong first = ulong(blockIdx.x) * ulong(blockDim.x) + ulong(threadIdx.x);
    ulong stride = ulong(gridDim.x) * ulong(blockDim.x);
    for (ulong index = first; index < OWNED_LP_COUNT; index += stride) {
        ulong node = OWNED_LP(index);
        ulong state = node * LP_STATE_WORDS;
        if (first_error == NONE && lp_state[state + L_ERROR] != 0) {
            first_error = node;
        }
        if (params[P_FULL_OBSERVATIONS] != 0) {
            ulong base = node * OBSERVATION_META_WORDS;
            for (uint log = 0; log < 3; ++log) {
                ulong count = observation_meta[base + log * META_WORDS + 3];
                local_totals[log] = saturating_add_ulong(local_totals[log], count);
                local_exceeded[log] |= uint(local_totals[log] > capacities[log]);
            }
        }
    }

    values[lane] = first_error;
    __syncthreads();
    for (uint stride_lanes = 512; stride_lanes != 0; stride_lanes >>= 1) {
        if (lane < stride_lanes) {
            values[lane] = min(values[lane], values[lane + stride_lanes]);
        }
        __syncthreads();
    }
    if (lane == 0) {
        store_round_partial(stream_state, params, blockIdx.x, 0, values[0]);
    }
    __syncthreads();

    for (uint log = 0; log < 3; ++log) {
        values[lane] = local_totals[log];
        exceeded[lane] = local_exceeded[log];
        __syncthreads();
        for (uint stride_lanes = 512; stride_lanes != 0; stride_lanes >>= 1) {
            if (lane < stride_lanes) {
                ulong left = values[lane];
                ulong right = values[lane + stride_lanes];
                uint combined_exceeded = exceeded[lane] | exceeded[lane + stride_lanes];
                ulong combined_total = saturating_add_ulong(left, right);
                combined_exceeded |= uint(combined_total > capacities[log]);
                values[lane] = combined_total;
                exceeded[lane] = combined_exceeded;
            }
            __syncthreads();
        }
        if (lane == 0) {
            store_round_partial(stream_state, params, blockIdx.x, 1 + log * 2, values[0]);
            store_round_partial(
                stream_state,
                params,
                blockIdx.x,
                2 + log * 2,
                ulong(exceeded[0])
            );
        }
        __syncthreads();
    }
}

// T21 fix 1 — the finalize combine. The guard is `days_round_finalize_sweep`'s, word for word, and
// nothing between the two dispatches writes a word it reads.
extern "C" __global__ void days_round_finalize(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong values[1024];
    __shared__ uint exceeded[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2
    ) {
        return;
    }

    // T24: on the streams + Summary path, every possible post-control error is already published
    // directly to `control`, stream merge writes no LP error, and cumulative observation totals are
    // disabled. The host omits the sweep for exactly this lowered-image predicate; this ordered
    // dispatch remains as the publish boundary before the next horizon sweep.
    if (
        params[P_STREAMS_ENABLED] != 0 &&
        params[P_FULL_OBSERVATIONS] == 0
    ) {
        if (lane == 0) {
            control[C_CONTINUATION] = 0;
            control[C_ROUNDS] += 1;
        }
        return;
    }

    ulong capacities[3] = {
        params[P_OBSERVED_CAPACITY],
        params[P_DEPARTURE_CAPACITY],
        params[P_ARRIVAL_CAPACITY]
    };
    ulong first_error = NONE;
    for (
        ulong block = lane;
        block < CONTROL_SWEEP_BLOCKS;
        block += 1024
    ) {
        first_error = min(
            first_error,
            load_round_partial(stream_state, params, block, 0)
        );
    }

    values[lane] = first_error;
    __syncthreads();
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            values[lane] = min(values[lane], values[lane + stride]);
        }
        __syncthreads();
    }
    if (lane == 0 && values[0] != NONE) {
        ulong state = values[0] * LP_STATE_WORDS;
        control[C_ERROR] = lp_state[state + L_ERROR];
        control[C_ERROR_ARENA] = lp_state[state + L_ERROR_ARENA];
        control[C_ERROR_NODE] = lp_state[state + L_ERROR_NODE];
        control[C_ERROR_CAPACITY] = lp_state[state + L_ERROR_CAPACITY];
        control[C_ERROR_DEMAND] = lp_state[state + L_ERROR_DEMAND];
    }
    __syncthreads();
    if (values[0] != NONE) {
        return;
    }
    // Complete the reduction-result read before reusing the shared scratch planes.
    __syncthreads();
    if (params[P_FULL_OBSERVATIONS] == 0) {
        if (lane == 0) {
            control[C_CONTINUATION] = 0;
            control[C_ROUNDS] += 1;
        }
        return;
    }

    ulong arenas[3] = {ARENA_OBSERVED, ARENA_DEPARTURES, ARENA_ARRIVALS};
    for (uint log = 0; log < 3; ++log) {
        ulong local_total = 0;
        uint local_exceeded = 0;
        for (
            ulong block = lane;
            block < CONTROL_SWEEP_BLOCKS;
            block += 1024
        ) {
            local_total = saturating_add_ulong(
                local_total,
                load_round_partial(stream_state, params, block, 1 + log * 2)
            );
            local_exceeded |= uint(
                load_round_partial(stream_state, params, block, 2 + log * 2) != 0
            );
            local_exceeded |= uint(local_total > capacities[log]);
        }
        values[lane] = local_total;
        exceeded[lane] = local_exceeded;
        __syncthreads();
        for (uint stride = 512; stride != 0; stride >>= 1) {
            if (lane < stride) {
                ulong left = values[lane];
                ulong right = values[lane + stride];
                uint combined_exceeded = exceeded[lane] | exceeded[lane + stride];
                ulong combined_total = saturating_add_ulong(left, right);
                combined_exceeded |= uint(combined_total > capacities[log]);
                values[lane] = combined_total;
                exceeded[lane] = combined_exceeded;
            }
            __syncthreads();
        }
        if (lane == 0 && exceeded[0] != 0 && control[C_ERROR] == 0) {
            control[C_ERROR] = ERROR_CAPACITY;
            control[C_ERROR_ARENA] = arenas[log];
            control[C_ERROR_NODE] = NONE;
            control[C_ERROR_CAPACITY] = capacities[log];
            control[C_ERROR_DEMAND] = values[0];
        }
        __syncthreads();
    }
    if (lane == 0 && control[C_ERROR] == 0) {
        control[C_CONTINUATION] = 0;
        control[C_ROUNDS] += 1;
    }
}

// T20l fix 2 — device-side readback compaction. Transliteration of `days_compact_gather` in
// `metal_kernels.metal`; see that kernel's header for the audit and determinism argument.
//
// AUDIT (T20g style). Exactly ONE device write site, `destination[...]` below. `destination` is a
// buffer allocated for the readback alone: never bound to a simulation kernel, never read by one,
// never part of complete state. `source`, `plan` and `args` are `const`. This kernel is launched
// outside the captured attempt graph, only after the attempt has been screened as successful.
//
// The entry ABI deliberately does NOT follow DAYS_BUFFERS: the gather is not part of the replayed
// attempt DAG, so it takes its own four buffers instead of the uniform 29-plane signature.
constexpr uint COMPACT_PLAN_ROW_WORDS = 5;

extern "C" __global__ void days_compact_gather(
    ulong *destination, const ulong *source, const ulong *plan, const ulong *args
) {
    ulong entity_count = args[0];
    ulong record_words = args[1];
    bool ring = args[2] != 0;
    ulong entity = ulong(blockIdx.x) * ulong(blockDim.x) + ulong(threadIdx.x);
    if (entity >= entity_count) {
        return;
    }
    const ulong *row = plan + entity * COMPACT_PLAN_ROW_WORDS;
    ulong source_words = row[0];
    ulong span = max(row[1], 1ul);
    ulong head = row[2];
    ulong count = row[3];
    ulong destination_words = row[4];
    for (ulong index = 0; index < count; ++index) {
        ulong physical = ring ? (head + index) % span : index;
        ulong from = source_words + physical * record_words;
        ulong to = destination_words + index * record_words;
        for (ulong word = 0; word < record_words; ++word) {
            destination[to + word] = source[from + word];
        }
    }
}

#if DAYS_ROUND_MODULE == 2
// P18 stage 2b (`days-gpu/evidence/P17/partition/design.md` §2.3 to §2.5): the partitioned module.
//
// A partition's plan owns some LPs (ruling R1(a)); the shared attempt kernels run on it unchanged,
// and these three kernels connect its rounds to the other partitions'. One graph launch is one
// round (ruling R10(a)):
//
//   days_partition_import, days_horizon_sweep, days_partition_start, days_round_reset,
//   days_round_prepare, days_round_mechanisms, days_round_control_sweep, days_round_control,
//   days_exchange_merge, [days_round_finalize_sweep], days_round_finalize, days_horizon_sweep,
//   days_partition_end
//
// The host writes the round's frontier and exclusive horizon into the control words and arms the
// round (`C_PART_ARMED`) before the launch: the horizon is the minimum over every partition, so
// `days_horizon`, which would compute it from this partition's LPs alone, is not launched. A launch
// whose round needs a relaunch (`C_CONTINUATION == 1` after `days_round_control`) is launched again
// unarmed: the import, both sweeps' first use, the start and the round's reset and prepare are
// guarded off, so it resumes the round where the control left it.
//
// The import publishes the frames the other partitions sent after the previous round into the
// rings of their owned consumers (§2.3.3): each record at `(head + count + j) % capacity`, then
// `count += b`, with an active-list entry when the ring was empty, as `days_exchange_merge`
// publishes a local channel. The sweep that follows refreshes every LP's cached root, so an LP
// whose earliest event came in a frame is eligible exactly as on one device (§2.5 step 2), and
// `days_partition_start` records that sweep's minimum: the post-import audit requires the least of
// those over the partitions to be the round's frontier.
//
// After the round, `days_partition_end` records this partition's least pending time (the sweep
// after the merge), its cumulative transitions, and packs one frame per other partition from the
// shadow rings of its outbound cross channels (§2.3.2): the format of `executor/src/partition/
// frame.rs`, segments ascending by channel, each a channel's records of the round in emission
// order. A shadow ring has no consumer here and is never published, so its head and count stay 0
// and its round's records sit at slots `0..b`.

// The least valid value of the stock sweep's per-block partials (slots 0 and 1), as `days_horizon`
// combines them. Every lane returns the result.
__device__ void combine_sweep_partials(
    const ulong *stream_state,
    const ulong *params,
    ulong *minima,
    uint *validity,
    ulong &minimum,
    bool &valid
) {
    uint lane = threadIdx.x;
    ulong local = 0;
    bool present = false;
    for (ulong block = lane; block < CONTROL_SWEEP_BLOCKS; block += blockDim.x) {
        if (load_round_partial(stream_state, params, block, 1) == 0) {
            continue;
        }
        ulong candidate = load_round_partial(stream_state, params, block, 0);
        if (!present || candidate < local) {
            local = candidate;
            present = true;
        }
    }
    minima[lane] = local;
    validity[lane] = present ? 1 : 0;
    __syncthreads();
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            if (
                validity[lane + stride] != 0 &&
                (validity[lane] == 0 || minima[lane + stride] < minima[lane])
            ) {
                minima[lane] = minima[lane + stride];
                validity[lane] = 1;
            }
        }
        __syncthreads();
    }
    minimum = minima[0];
    valid = validity[0] != 0;
    __syncthreads();
}

#ifdef DAYS_MERGE_AUDIT
// Import and export each launch one block. Reuse its scratch and give lane zero
// the sole write to each visit counter.
static __device__ inline void store_partition_visits(ulong *counter, ulong *scratch, ulong visits) {
    uint lane = threadIdx.x;
    scratch[lane] = visits;
    __syncthreads();
    for (uint stride = blockDim.x / 2; stride != 0; stride >>= 1) {
        if (lane < stride) {
            scratch[lane] += scratch[lane + stride];
        }
        __syncthreads();
    }
    if (lane == 0) {
        *counter = scratch[0];
    }
    __syncthreads();
}
#endif

// One lane owns each touched LP's active list. Its contiguous group of segment descriptors
// may span several peer frames. The reduction reports the least faulting channel across groups.
extern "C" __global__ __launch_bounds__(1024) void days_partition_import(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong fault_channels[1024];
    __shared__ ulong fault_capacities[1024];
    __shared__ ulong fault_demands[1024];
    if (control[C_ERROR] != 0 || control[C_PART_ARMED] == 0) {
        return;
    }
    ulong base = partition[PP_IMPORT_TABLE_OFFSET];
    ulong group_count = partition[base];
    if (group_count == 0) {
        return;
    }
    ulong groups = base + 1;
    ulong rows = groups + group_count * 2 + 1;
    ulong fault = NONE;
    ulong fault_capacity = 0;
    ulong fault_demand = 0;
#ifdef DAYS_MERGE_AUDIT
    ulong visits = 0;
#endif
    for (ulong index = lane; index < group_count; index += blockDim.x) {
        ulong group = groups + index * 2;
        ulong node = partition[group + 1];
        ulong meta = params[P_LP_STREAM_META_OFFSET] + node * LP_STREAM_META_WORDS;
        ulong active = stream_state[meta + 2];
        ulong active_count = stream_state[meta + 3];
        ulong end = rows + partition[group + 2] * IMPORT_ROW_WORDS;
        for (ulong row = rows + partition[group] * IMPORT_ROW_WORDS; row < end; row += IMPORT_ROW_WORDS) {
#ifdef DAYS_MERGE_AUDIT
            ++visits;
#endif
            ulong stream = partition[row];
            ulong written = partition[row + 1];
            ulong source = base + partition[row + 2];
            ulong stream_base = stream * META_WORDS;
            ulong offset = stream_state[stream_base];
            ulong capacity = stream_state[stream_base + 1];
            ulong head = stream_state[stream_base + 2];
            ulong count = stream_state[stream_base + 3];
            // `count <= capacity` is a ring invariant, so the subtraction cannot wrap.
            if (written > capacity - count) {
                // This row belongs to the receiver and is restaged before every import. On
                // failure return its capacity and demand in place of the input count and offset.
                partition[row + 1] = PP_IMPORT_OVERFLOW | capacity;
                partition[row + 2] = count + written;
                if (stream < fault) {
                    fault = stream;
                    fault_capacity = capacity;
                    fault_demand = count + written;
                }
                continue;
            }
            for (ulong record = 0; record < written; ++record) {
                ulong physical = (head + count + record) % max(capacity, 1ul);
                ulong target = offset + physical * CHANNEL_EVENT_WORDS;
                ulong from = source + record * CHANNEL_EVENT_WORDS;
                for (uint word = 0; word < CHANNEL_EVENT_WORDS; ++word) {
                    stream_records[target + word] = partition[from + word];
                }
            }
            stream_state[stream_base + 3] = count + written;
            ulong high_water = params[P_CHANNEL_HIGH_WATER_OFFSET];
            if (high_water != 0) {
                record_channel_high_water(high_water, stream_state, stream, count + written);
            }
            if (count == 0) {
                ulong entry = active + active_count * ACTIVE_STREAM_ENTRY_WORDS;
                active_count += 1;
                stream_state[entry] = stream;
                ulong first = offset + (head % max(capacity, 1ul)) * CHANNEL_EVENT_WORDS;
                for (uint word = 0; word < 4; ++word) {
                    stream_state[entry + 1 + word] = stream_records[first + word];
                }
            }
        }
        stream_state[meta + 3] = active_count;
    }
#ifdef DAYS_MERGE_AUDIT
    store_partition_visits(control + C_PART_IMPORT_VISITS, fault_channels, visits);
#endif
    if (!__syncthreads_or(fault != NONE)) {
        return;
    }
    fault_channels[lane] = fault;
    fault_capacities[lane] = fault_capacity;
    fault_demands[lane] = fault_demand;
    __syncthreads();
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride && fault_channels[lane + stride] < fault_channels[lane]) {
            fault_channels[lane] = fault_channels[lane + stride];
            fault_capacities[lane] = fault_capacities[lane + stride];
            fault_demands[lane] = fault_demands[lane + stride];
        }
        __syncthreads();
    }
    if (lane == 0 && fault_channels[0] != NONE) {
        control[C_ERROR] = ERROR_CAPACITY;
        control[C_ERROR_ARENA] = ARENA_CHANNEL_INBOX;
        control[C_ERROR_NODE] = fault_channels[0];
        control[C_ERROR_CAPACITY] = fault_capacities[0];
        control[C_ERROR_DEMAND] = fault_demands[0];
    }
}

// After the post-import sweep: its minimum (the audit), and the round disarmed. The guard is the
// stock sweep's plus the arm, so it reads exactly the partials that sweep wrote.
extern "C" __global__ __launch_bounds__(1024) void days_partition_start(DAYS_BUFFERS) {
    __shared__ ulong minima[1024];
    __shared__ uint validity[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_PART_ARMED] == 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    ) {
        return;
    }
    ulong minimum;
    bool valid;
    combine_sweep_partials(stream_state, params, minima, validity, minimum, valid);
    if (threadIdx.x == 0) {
        control[C_PART_IMPORT_MIN] = valid ? minimum : 0;
        control[C_PART_IMPORT_VALID] = valid ? 1 : 0;
        control[C_PART_ARMED] = 0;
    }
}

// Set bits of this bitmap word belonging to [start, end). Neighbouring lanes can split a
// word on small cuts, so one busy word can still use the whole warp.
static __device__ inline ulong shadow_bits_in_range(
    const ulong *bitmap, ulong word, ulong start, ulong end
) {
    ulong base = word * 64;
    ulong first = max(start, base) - base;
    ulong limit = min(end - base, 64ul);
    return bitmap[word] & (~0ul << first) & (~0ul >> (64 - limit));
}

// After the round's merge and the sweep that follows it: the partition's least pending time, its
// cumulative transitions, and its frames. One block; each lane takes a contiguous run of each
// destination's channels, ascending, so the in-block prefix sum of the segments' words places the
// segments in ascending channel order whatever the block size.
extern "C" __global__ __launch_bounds__(1024) void days_partition_end(DAYS_BUFFERS) {
    uint lane = threadIdx.x;
    __shared__ ulong minima[1024];
    __shared__ uint validity[1024];
    __shared__ ulong sums[1024];
    __shared__ ulong records_sum[1024];
    __shared__ ulong segments_sum[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_PART_ARMED] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    ) {
        return;
    }
    ulong minimum;
    bool valid;
    combine_sweep_partials(stream_state, params, minima, validity, minimum, valid);

    ulong transitions = 0;
    for (ulong index = lane; index < OWNED_LP_COUNT; index += blockDim.x) {
        transitions += lp_state[OWNED_LP(index) * LP_STATE_WORDS + L_TRANSITIONS];
    }
    sums[lane] = transitions;
    __syncthreads();
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            sums[lane] += sums[lane + stride];
        }
        __syncthreads();
    }
    if (lane == 0) {
        control[C_PART_LOCAL_MIN] = valid ? minimum : 0;
        control[C_PART_LOCAL_VALID] = valid ? 1 : 0;
        control[C_PART_TRANSITIONS] = sums[0];
    }
    __syncthreads();

#ifdef DAYS_MERGE_AUDIT
    ulong discovery_visits = 0;
    ulong copy_visits = 0;
#endif
    ulong round = control[C_ROUNDS] - 1;
    for (ulong destination = 0; destination < partition[PP_EXPORT_DEST_COUNT]; ++destination) {
        ulong row = partition[PP_EXPORT_DEST_OFFSET] + destination * PP_EXPORT_DEST_WORDS;
        ulong target = partition[row];
        ulong list = partition[row + 1];
        ulong channels = partition[row + 2];
        ulong frame = partition[row + 3];
        ulong *bitmap = remote_meta + partition[row + 4];
        ulong chunk = channels / blockDim.x;
        ulong remainder = channels % blockDim.x;
        ulong start = ulong(lane) * chunk + min(ulong(lane), remainder);
        ulong end = start + chunk + (ulong(lane) < remainder ? 1 : 0);
        ulong local_words = 0;
        ulong local_records = 0;
        ulong local_segments = 0;
        ulong local_minimum = NONE;
        uint local_bad = 0;
        for (ulong word = start / 64; start < end && word * 64 < end; ++word) {
            ulong bits = shadow_bits_in_range(bitmap, word, start, end);
            while (bits != 0) {
#ifdef DAYS_MERGE_AUDIT
                ++discovery_visits;
#endif
                ulong slot = word * 64 + ulong(__ffsll(bits) - 1);
                bits &= bits - 1;
                ulong channel = partition[list + slot];
                ulong stream_base = channel * META_WORDS;
                local_bad |= uint(stream_state[stream_base + 2] != 0 || stream_state[stream_base + 3] != 0);
                ulong written =
                    stream_state[params[P_CHANNEL_BATCH_OFFSET] + channel * CHANNEL_BATCH_WORDS];
                if (written != 0) {
                    local_words += 2 + written * CHANNEL_EVENT_WORDS;
                    local_records += written;
                    local_segments += 1;
                    local_minimum = min(local_minimum, stream_records[stream_state[stream_base]]);
                }
            }
        }
        sums[lane] = local_words;
        records_sum[lane] = local_records;
        segments_sum[lane] = local_segments;
        minima[lane] = local_minimum;
        validity[lane] = local_bad;
        // Entirely empty frames need only their header and book-keeping.
        if (__syncthreads_or(local_words != 0 || local_bad != 0)) {
            // Inclusive scan of the words; the other four are reductions carried by lane 1,023.
            for (uint offset = 1; offset < 1024; offset <<= 1) {
                ulong left_words = lane >= offset ? sums[lane - offset] : 0;
                ulong left_records = lane >= offset ? records_sum[lane - offset] : 0;
                ulong left_segments = lane >= offset ? segments_sum[lane - offset] : 0;
                ulong left_minimum = lane >= offset ? minima[lane - offset] : NONE;
                uint left_bad = lane >= offset ? validity[lane - offset] : 0;
                __syncthreads();
                sums[lane] += left_words;
                records_sum[lane] += left_records;
                segments_sum[lane] += left_segments;
                minima[lane] = min(minima[lane], left_minimum);
                validity[lane] |= left_bad;
                __syncthreads();
            }
            if (validity[1023] != 0) {
                if (lane == 0) {
                    control[C_ERROR] = ERROR_SHADOW_RING;
                    control[C_ERROR_NODE] = NONE;
                }
                return;
            }

            // Each eight-lane group takes one scan lane's ordered range at a time. Its frame
            // offset is already fixed. The group copies consecutive words of a segment together.
            constexpr uint COPY_LANES = 8;
            uint copy_lane = lane % COPY_LANES;
            for (
                ulong owner = lane / COPY_LANES;
                owner < blockDim.x;
                owner += blockDim.x / COPY_LANES
            ) {
                ulong prefix = owner == 0 ? 0 : sums[owner - 1];
                if (prefix == sums[owner]) {
                    continue;
                }
                ulong write = frame + FRAME_HEADER_WORDS + prefix;
                ulong first = owner * chunk + min(owner, remainder);
                ulong limit = first + chunk + ulong(owner < remainder);
                for (ulong word = first / 64; word * 64 < limit; ++word) {
                    ulong bits = shadow_bits_in_range(bitmap, word, first, limit);
                    while (bits != 0) {
                        ulong slot = word * 64 + ulong(__ffsll(bits) - 1);
                        bits &= bits - 1;
#ifdef DAYS_MERGE_AUDIT
                        // The group inspects one channel here, regardless of its payload size.
                        copy_visits += ulong(copy_lane == 0);
#endif
                        ulong channel = partition[list + slot];
                        ulong batch = params[P_CHANNEL_BATCH_OFFSET] + channel * CHANNEL_BATCH_WORDS;
                        ulong written = stream_state[batch];
                        ulong source = stream_state[channel * META_WORDS];
                        if (copy_lane == 0) {
                            partition[write] = channel;
                            partition[write + 1] = written;
                        }
                        ulong words = written * CHANNEL_EVENT_WORDS;
                        for (ulong part = copy_lane; part < words; part += COPY_LANES) {
                            partition[write + 2 + part] = stream_records[source + part];
                        }
                        write += 2 + words;
                    }
                }
            }
            // The preceding ranges may share a bitmap word. Clear each nonempty word with a
            // single writer after every range has read it, ready for the next round.
            __syncthreads();
            for (ulong word = lane; word * 64 < channels; word += blockDim.x) {
                if (bitmap[word] != 0) {
                    bitmap[word] = 0;
                }
            }
        }
        if (lane == 0) {
            partition[frame] = FRAME_VERSION;
            partition[frame + 1] = round;
            partition[frame + 2] = partition[PP_ME];
            partition[frame + 3] = target;
            partition[frame + 4] = segments_sum[1023];
            partition[frame + 5] = records_sum[1023];
            partition[frame + 6] = minima[1023];
            partition[frame + 7] = 0;
            control[C_PART_EXPORT_WORDS + destination] = FRAME_HEADER_WORDS + sums[1023];
        }
        __syncthreads();
    }
#ifdef DAYS_MERGE_AUDIT
    store_partition_visits(control + C_PART_EXPORT_VISITS, sums, discovery_visits);
    store_partition_visits(control + C_PART_COPY_VISITS, sums, copy_visits);
#endif
}
#endif
