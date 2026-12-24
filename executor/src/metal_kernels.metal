#include <metal_stdlib>
using namespace metal;

// Validation excludes mixed PFC and credit images. Only the credit library
// compiles the credit paths, before specialization of DAYS_MECHANISMS.
#ifndef DAYS_CREDIT
#define DAYS_CREDIT 0
#endif
#ifndef DAYS_SELECTIVE
#define DAYS_SELECTIVE 0
#endif
#ifndef DAYS_SPRAY
#define DAYS_SPRAY 0
#endif

// Swift delay-based RoCE compiles into its own library build when MECHANISM_SWIFT is set,
// keeping non-Swift pipelines completely untouched.
#ifndef DAYS_SWIFT
#define DAYS_SWIFT 0
#endif

// Only the HPCC library compiles INT stamping, live-INT tables and HPCC controller code.
#ifndef DAYS_HPCC
#define DAYS_HPCC 0
#endif
#if (DAYS_SELECTIVE || DAYS_SPRAY || DAYS_SWIFT) && DAYS_HPCC
#error "validation refuses HPCC with selective recovery, spraying or Swift"
#endif

// `RoundKernel::for_image` selects the mechanisms specialization for DCQCN, RoCE, ECN
// marking, stages, PFC or credit. This constant guards the same entry points as CUDA's
// `MECHANISMS`. The host checks the uploaded plan before dispatching the plain kernel
// (`device_mechanism::plain_round_kernel_refusal`), so it needs no device-side check.
constant bool DAYS_MECHANISMS [[function_constant(0)]];

// Helpers marked `[[gnu::noinline]]` are large or reached from many sites of `days_round`
// (`emit_child` from 40). With every copy inlined, Apple's compiler needs tens of minutes per
// round kernel. `round_kernel_specialization_gates` pins the list.

constant uint EVENT_WORDS = 14;
constant uint CHANNEL_EVENT_WORDS = 11;
constant uint SERVICE_EVENT_WORDS = 5;
constant uint GENERATOR_EVENT_WORDS = 10;
constant uint NODE_WORDS = 11;
constant uint GENERATOR_WORDS = 43;
constant uint FLOW_WORDS = 6;
constant uint LINK_WORDS = 4;
constant uint META_WORDS = 4;
constant uint QUEUE_META_WORDS = 5;
constant uint LP_STATE_WORDS = 7;
constant uint OBSERVATION_META_WORDS = 12;
constant uint INBOUND_META_WORDS = 2;
constant uint LP_STREAM_META_WORDS = 4;
constant uint OUTBOUND_META_WORDS = 2;
constant uint OUTBOUND_ENTRY_WORDS = 2;
constant uint CHANNEL_BATCH_WORDS = 4;
constant uint ACTIVE_STREAM_ENTRY_WORDS = 5;
constant uint TCP_RECEIVER_WORDS = 7;
// TCP ledger ring metadata matches `executor/src/tcp_ledger_ring.rs`.
//   +0 record-arena offset  +1 capacity  +2 count
//   +3 armed fallback-heap slot + 1, or zero if unarmed
//   +4 ring head            +5 occupancy high-water mark
constant uint TCP_LEDGER_META_WORDS = 6;
constant uint TCP_LEDGER_RECORD_WORDS = 5;
constant uint TCP_LEDGER_META_HEAD = 4;
constant uint TCP_LEDGER_META_HIGH_WATER = 5;
constant uint SCHEDULER_NODE_WORDS = 8;
constant uint SCHEDULER_CLASS_WORDS = 2;
constant ulong NONE = 0xfffffffffffffffful;

constant uint C_ERROR = 0;
constant uint C_ERROR_ARENA = 1;
constant uint C_ERROR_NODE = 2;
constant uint C_ERROR_CAPACITY = 3;
constant uint C_DONE = 4;
constant uint C_HORIZON_LO = 5;
constant uint C_HORIZON_HI = 6;
constant uint C_RUN_END_LO = 7;
constant uint C_RUN_END_HI = 8;
constant uint C_ROUNDS = 9;
constant uint C_TRANSITIONS = 10;
constant uint C_OUTBOX = 11;
constant uint C_OBSERVED = 12;
constant uint C_DEPARTURES = 13;
constant uint C_ARRIVALS = 14;
constant uint C_ACTIVE = 15;
constant uint C_FRONTIER = 16;
constant uint C_CONTINUATION = 17;
constant uint C_RELAUNCHES = 18;
constant uint C_ERROR_DEMAND = 19;
constant uint C_INDIRECT_OFFSET_WORDS = 20;

constant uint P_NODE_COUNT = 0;
constant uint P_FLOW_COUNT = 1;
constant uint P_LINK_COUNT = 2;
constant uint P_OUTBOX_CAPACITY = 3;
constant uint P_WORKLIST_CAPACITY = 4;
constant uint P_OBSERVED_CAPACITY = 5;
constant uint P_DEPARTURE_CAPACITY = 6;
constant uint P_ARRIVAL_CAPACITY = 7;
constant uint P_FULL_OBSERVATIONS = 8;
constant uint P_LOOKAHEAD = 9;
constant uint P_TRANSITION_CAPACITY = 10;
constant uint P_STOP_TIME = 11;
constant uint P_HAS_LOOKAHEAD = 12;
constant uint P_ROUND_CAPACITY = 13;
constant uint P_STREAMS_ENABLED = 14;
constant uint P_STREAM_COUNT = 15;
constant uint P_CHANNEL_COUNT = 16;
constant uint P_SERVICE_STREAM_BASE = 17;
constant uint P_GENERATOR_STREAM_BASE = 18;
constant uint P_LP_STREAM_META_OFFSET = 19;
constant uint P_LP_STREAM_IDS_OFFSET = 20;
constant uint P_LP_ACTIVE_IDS_OFFSET = 21;
constant uint P_OUTBOUND_META_OFFSET = 22;
constant uint P_OUTBOUND_ENTRIES_OFFSET = 23;
constant uint P_CHANNEL_BATCH_OFFSET = 24;
constant uint P_STAGING_CHANNEL_OFFSET = 25;
constant uint P_CHANNEL_HIGH_WATER_OFFSET = 26;
constant uint P_STREAM_ORDER_CHECKS = 27;
constant uint P_TCP_RECEIVER_OFFSET = 28;
constant uint P_TCP_LEDGER_META_OFFSET = 29;
constant uint P_ROUND_THREADS = 30;
// The round scratch region in `stream_state` starts with two words per LP, {root time, validity}.
// `days_horizon_sweep` evaluates `fel_root_time` once per owned LP. Reset and prepare can reuse it
// because no intervening write affects the FEL. Readback excludes this scratch from complete state.
constant uint P_ROUND_SCRATCH_OFFSET = 31;
constant uint ROUND_SCRATCH_CACHE_WORDS = 2;
// Absolute offset in `scheduler_state`, untagged for PFC or tagged with `CREDIT_REGION_FLAG`
// for credit. `NONE` means neither region exists. See `device_pfc.rs` and `device_credit.rs`.
constant uint P_PFC_OFFSET = 32;
// Absolute offset of the RoCE receiver region in `tcp_state`, or NONE without queue-pair
// receivers. Layout in `executor/src/device_mechanism.rs`.
constant uint P_ROCE_OFFSET = 33;
// Absolute offset of the stage region in `tcp_state`, or NONE without collective or compute
// stages. Layout in `executor/src/device_stage.rs`.
constant uint P_STAGE_OFFSET = 34;
// One stage row per flow, then the successor array (`executor/src/device_stage.rs`).
constant uint STAGE_ROW_WORDS = 5;
constant uint SR_FLAGS = 0;
constant uint SR_INBOUND_RECEIVED = 1;
constant uint SR_INBOUND_REQUIRED = 2;
constant uint SR_LOCAL_SUCCESSORS = 3;
constant uint SR_INBOUND_SUCCESSORS = 4;
constant ulong SR_LOCAL_COMPLETE = 1;
constant ulong SR_INBOUND_COMPLETE = 2;
constant ulong SR_HAS_LOCAL = 16;
constant ulong SR_HAS_INBOUND = 32;
constant ulong SR_IS_STAGE = 64;
// Local joins count completed predecessors in flag bits 32..47 and required ones in 48..63.
// `SR_LOCAL_CREDITED` prevents counting a completion twice. Inbound joins sum advances from
// each predecessor's last credited frontier, stored in the word before its inbound list.
constant ulong SR_LOCAL_JOIN = 128;
constant ulong SR_INBOUND_JOIN = 256;
constant ulong SR_LOCAL_CREDITED = 512;
constant ulong SR_INBOUND_CREDIT = 1ul << 31; // In the immutable list word.
constant ulong SR_JOIN_ONE = 1ul << 32;
constant uint PFC_ROW_HEADER_WORDS = 5;
constant uint PFC_INGRESS_WORDS = 43;
constant uint PI_LINK = 0;
constant uint PI_TARGET = 1;
constant uint PI_DELAY = 2;
constant uint PI_CAPACITY = 3;
constant uint PI_XOFF = 11;
constant uint PI_XON = 19;
constant uint PI_OCCUPANCY = 27;
constant uint PI_ASSERTED = 35;
constant ulong PFC_FRAME_BYTES = 64;
#if DAYS_CREDIT
// Hop-by-hop credit row layout matches `executor/src/device_credit.rs`.
constant ulong CREDIT_REGION_FLAG = 1ul << 63;
constant ulong CREDIT_REGION_OFFSET_MASK = ~CREDIT_REGION_FLAG;
constant uint CREDIT_ROW_HEADER_WORDS = 5;
constant uint CR_HAS_EGRESS = 0;
constant uint CR_INITIAL_CREDITS = 1;
constant uint CR_AVAILABLE_CREDITS = 2;
constant uint CR_UNIT_BYTES = 3;
constant uint CR_TAIL_COUNT = 4;
constant uint CREDIT_INGRESS_WORDS = 7;
constant uint CI_LINK = 0;
constant uint CI_TARGET = 1;
constant uint CI_DELAY = 2;
constant uint CI_UNIT_BYTES = 3;
constant uint CI_COALESCE_UNITS = 4;
constant uint CI_OCCUPANCY_UNITS = 5;
constant uint CI_PENDING_RETURN_UNITS = 6;
constant ulong CREDIT_RETURN_FRAME_BYTES = 64;
constant ulong CREDIT_ERR_SCHED = NONE - 1;
constant ulong CREDIT_ERR_DRR = NONE - 2;
constant ulong CREDIT_ERR_WRR = NONE - 3;
// Hop-by-hop credit return control frame (`PacketKind::CreditReturn`).
constant ulong CREDIT_RETURN_PACKET = 12;
#endif

// Test-hook-only vector offsets appended to the physical metadata buffers after planning. Each
// entity owns its own slot, so ordinary max writes preserve the actor model and need no atomics.
// These params follow the last production word, the stage offset at index 34.
#ifdef DAYS_DOMINANT_ARENA_HIGH_WATER
constant uint P_STREAM_HIGH_WATER_OFFSET = 35;
constant uint P_REMOTE_HIGH_WATER_OFFSET = 36;
constant uint P_QUEUE_HIGH_WATER_OFFSET = 37;
#define RECORD_STREAM_HIGH_WATER(params, state, entity, occupancy) \
    (state)[(params)[P_STREAM_HIGH_WATER_OFFSET] + (entity)] = max( \
        (state)[(params)[P_STREAM_HIGH_WATER_OFFSET] + (entity)], \
        (ulong)(occupancy) \
    )
#define RECORD_REMOTE_HIGH_WATER(params, meta, entity, occupancy) \
    (meta)[(params)[P_REMOTE_HIGH_WATER_OFFSET] + (entity)] = max( \
        (meta)[(params)[P_REMOTE_HIGH_WATER_OFFSET] + (entity)], \
        (ulong)(occupancy) \
    )
#define RECORD_QUEUE_HIGH_WATER(params, meta, entity, occupancy) \
    (meta)[(params)[P_QUEUE_HIGH_WATER_OFFSET] + (entity)] = max( \
        (meta)[(params)[P_QUEUE_HIGH_WATER_OFFSET] + (entity)], \
        (ulong)(occupancy) \
    )
#else
#define RECORD_STREAM_HIGH_WATER(params, state, entity, occupancy) ((void)0)
#define RECORD_REMOTE_HIGH_WATER(params, meta, entity, occupancy) ((void)0)
#define RECORD_QUEUE_HIGH_WATER(params, meta, entity, occupancy) ((void)0)
#endif

// Test hooks append one row per LP to `scheduler_state`. Each host counts
// RESUMEs scanned, queue pairs examined and parked-bitset words read in its own row, so no
// atomics are needed. Production builds compile `RECORD_RESUME_SCAN` to nothing.
#ifdef DAYS_RESUME_SCAN_COUNT
constant uint P_RESUME_SCAN_COUNT_OFFSET = 38;
constant uint RESUME_SCAN_COUNT_WORDS = 3;
#define RECORD_RESUME_SCAN(params, state, node, counter, amount) \
    ((state)[(params)[P_RESUME_SCAN_COUNT_OFFSET] + (node) * RESUME_SCAN_COUNT_WORDS + (counter)] += \
        (ulong)(amount))
#else
#define RECORD_RESUME_SCAN(params, state, node, counter, amount) ((void)0)
#endif
// The merge audit appends one counter row per LP to `stream_state`, then one source LP per
// flow to check generator ownership. Each merge thread updates only its own LP's counters.
// Production builds omit the audit and compile `RECORD_MERGE` to nothing.
#ifdef DAYS_MERGE_AUDIT
constant uint P_MERGE_AUDIT_OFFSET = 39;
constant uint MERGE_AUDIT_WORDS = 8;
constant uint MA_INVOCATIONS = 0;
constant uint MA_STREAMS_READ = 1;
constant uint MA_APPENDED = 2;
constant uint MA_MISMATCHES = 3;
constant uint MA_NONEMPTY_STREAMS = 4;
constant uint MA_STREAM_ENTRIES = 5;
// `days_exchange_merge` checks visibility before publishing channel writes.
constant uint MA_VISIBILITY_CHECKS = 6;
constant uint MA_VISIBILITY_MISMATCHES = 7;
#define RECORD_MERGE(params, state, node, counter, amount) \
    ((state)[(params)[P_MERGE_AUDIT_OFFSET] + (node) * MERGE_AUDIT_WORDS + (counter)] += \
        (ulong)(amount))
// After the LP rows and flow-source table, each channel has two words reset by `days_round_reset`.
// The producer computes FNV-1a over the words it writes this round. The consumer counts its pops.
// Each word has a single writer per kernel, so neither update needs atomics.
constant uint VISIBILITY_WORDS = 2;
constant ulong VISIBILITY_FNV_BASIS = 0xcbf29ce484222325ul;
constant ulong VISIBILITY_FNV_PRIME = 0x100000001b3ul;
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

#if DAYS_HPCC
// The spray word. No image has both, and no library compiles both.
constant uint P_HPCC_OFFSET = 40;
constant ulong GENERATOR_KIND_HPCC = 6;
constant ulong HPCC_DATA_PACKET = 21;
constant ulong HPCC_ACK_PACKET = 22;
constant ulong HPCC_NACK_PACKET = 23;
constant ulong HPCC_PACING_TIMER_PACKET = 24;
constant uint G_HPCC_BASE_RTT = 20;
constant uint G_HPCC_AI_BYTES = 21;
constant uint G_HPCC_MIN_RATE = 22;
constant uint G_HPCC_MAX_RATE = 23;
constant uint G_HPCC_INT_PER_HOP = 24;
constant uint G_HPCC_TARGET_MAX_STAGE = 25;
constant uint G_HPCC_INT_WIRE = 26;
constant uint G_HPCC_WINDOW = 27;
constant uint G_HPCC_REF_WINDOW = 28;
constant uint G_HPCC_CURRENT_RATE = 29;
constant uint G_HPCC_LAST_UPDATE_SEQ = 30;
constant uint G_HPCC_SMOOTHED_U = 31;
constant uint G_HPCC_INC_STAGE = 32;
constant uint G_HPCC_WINDOW_MIN = 33;
constant uint G_HPCC_WINDOW_MAX = 34;
constant uint HPCC_HEADER_WORDS = 4;
constant uint HPCC_HDR_MAX_HOPS = 0;
constant uint HPCC_HDR_ENTRY_WORDS = 1;
constant uint HPCC_HDR_OUTBOUND_ENTRY_WORDS = 2;
constant uint HPCC_HDR_HIST_DIR = 3;
constant uint HPCC_LP_WORDS = 8;
constant uint HPCC_LP_FLAGS = 0;
constant uint HPCC_LP_TX_BYTES = 1;
constant uint HPCC_LP_LIVE_OFFSET = 2;
constant uint HPCC_LP_LIVE_CAP = 3;
constant uint HPCC_LP_LIVE_COUNT = 4;
constant uint HPCC_LP_OUT_OFFSET = 5;
constant uint HPCC_LP_OUT_CAP = 6;
constant uint HPCC_LP_OUT_COUNT = 7;
constant ulong HPCC_LP_FLAG_HAS_STATE = 1;
constant ulong HPCC_LP_FLAG_STAMPS = 2;
constant uint HPCC_HIST_HEADER_WORDS = 2;
constant uint HPCC_HIST_CAP = 0;
constant uint HPCC_HIST_LEN = 1;
constant uint HPCC_HIST_ENTRY_WORDS = 4;
constant ulong HPCC_HASH_MUL = 0x9e3779b97f4a7c15ul;
constant ulong HPCC_BITS_PER_BYTE_NS = 8000000000ul;
constant ulong HPCC_PPM_SCALE = 1000000ul;
constant ulong HPCC_Q32_ONE = 1ul << 32;
#endif

// Each control sweep writes one partial per threadgroup in round scratch. Empty threadgroups
// write the reduction identity so the single-threadgroup combine can read the full fixed grid
// without stale values. `MTLDispatchType::Serial` orders these reads after all sweep writes.
constant ulong CONTROL_SWEEP_BLOCKS = 128;
constant ulong ROUND_SCRATCH_PARTIAL_WORDS = 8;

constant uint N_KIND = 0;
constant uint N_EGRESS = 1;
constant uint N_SEMANTIC_QUEUE_CAPACITY = 2;
constant uint N_READY_PENDING = 3;
constant uint N_SERVICE_VALID = 4;
constant uint N_NEXT_ORIGIN = 5;
constant uint N_NEXT_PAYLOAD = 6;
constant uint N_COUNTER_0 = 7;
constant uint N_COUNTER_1 = 8;
constant uint N_COUNTER_2 = 9;

constant uint S_KIND = 0;
constant uint S_CLASS_COUNT = 1;
constant uint S_CLASS_OFFSET = 2;
constant uint S_CURRENT_CLASS = 3;
constant uint S_AQM_KIND = 4;
constant uint S_AQM_RECORD = 5;
constant uint S_AQM_CAPACITY = 6;
constant uint S_AQM_KMIN = 7;
constant uint AQM_RECORD_KMAX = 0;
constant uint AQM_RECORD_PMAX_NUMERATOR = 1;
constant uint AQM_RECORD_SPAN = 2;
constant uint AQM_RECORD_QUEUE_KEY = 3;

constant uint SC_VALUE = 0;
constant uint SC_ACTIVE = 1;

constant uint E_TIME = 0;
constant uint E_PHASE = 1;
constant uint E_ORIGIN = 2;
constant uint E_SEQUENCE = 3;
constant uint E_TARGET = 4;
constant uint E_KIND = 5;
constant uint E_PAYLOAD = 6;
constant uint PK_ID = 7;
constant uint PK_FLOW = 8;
constant uint PK_SIZE = 9;
constant uint PK_KIND = 10;
constant uint PK_META_0 = 11;
constant uint PK_META_1 = 12;
constant uint PK_META_2 = 13;
constant ulong PK_ECN_FLAG = 1ul << 63;
#if DAYS_SPRAY
constant ulong PK_KIND_MASK = 0xFFul;
constant ulong PK_SPRAY_VALID = 1ul << 15;
constant uint PK_SPRAY_SHIFT = 16;
constant ulong PK_SPRAY_MASK = 0xFFFFFFFFul << PK_SPRAY_SHIFT;
constant uint P_SPRAY_OFFSET = 40;
constant uint SP_SEED = 0;
constant uint SP_MODE = 1;
constant uint SP_ENTROPY_COUNT = 2;
constant uint SP_SATURATED_PCT = 3;
constant uint SP_HOLD_NS = 4;
constant uint SP_FABRIC_KIND = 5;
constant uint SP_PARAM_A = 6;
constant uint SP_PARAM_B = 7;
constant uint SP_HOST_COUNT = 8;
constant uint SP_HOST_SWITCH_OFF = 9;
constant uint SP_HOST_UPLINK_OFF = 10;
constant uint SP_HOST_DOWNLINK_OFF = 11;
constant uint SP_LINK_A_OFF = 12;
constant uint SP_LINK_B_OFF = 13;
constant uint SP_LINK_C_OFF = 14;
constant uint SP_LINK_D_OFF = 15;
constant uint SP_FLOW_TABLE_OFF = 16;
constant uint SPRAY_FLOW_WORDS = 8;
constant uint SF_KEY = 0;
constant uint SF_ORDINAL = 1;
constant uint SF_SRC_SLOT = 2;
constant uint SF_DST_SLOT = 3;
constant uint SF_ROUTED = 4;
constant uint SF_FB_OFF = 5;
constant uint SF_CACHE_EPOCH = 6;
constant uint SF_CACHE_PACKED = 7;
constant uint SFB_CURSOR = 0;
constant uint SFB_HEAD = 1;
constant uint SFB_TAIL = 2;
constant uint SFB_COUNT = 3;
constant uint SFB_HEADER_WORDS = 4;
constant uint SPRAY_NONE_EV = 0xFFFFFFFFu;
constant ulong SPRAY_TAG_RANDOM = 0x53505241595f524eul;
constant ulong SPRAY_TAG_OFFSET = 0x53505241595f4f46ul;
constant ulong SPRAY_TAG_STRIDE = 0x53505241595f5354ul;
constant ulong SPRAY_TAG_HOP = 0x53505241595f4850ul;
constant ulong SPRAY_NOT_SPRAYED = NONE - 1ul;
constant ulong SPRAY_INVALID = NONE - 2ul;
#else
constant ulong PK_KIND_MASK = ~PK_ECN_FLAG;
#endif
#if DAYS_HPCC
// Narrow `kind_word & PK_KIND_MASK` to a 32-bit switch key without forming an
// `i63` operand, avoiding an Apple AGX GlobalISel legalization crash on `s31`.
inline uint hpcc_packet_kind_u32(ulong kind_word) {
    uint hi = uint(kind_word >> 32) & 0x7fffffffu;
    return hi == 0 ? uint(kind_word) : 0xffffffffu;
}
#endif

constant ulong HOST = 0;
constant ulong SWITCH = 1;
constant ulong PACKET_ARRIVAL = 0;
constant ulong TX_READY = 1;
constant ulong TX_COMPLETE = 2;
constant ulong REMOTE_ARRIVAL = 3;
constant ulong RETRANSMISSION_TIMEOUT = 4;
constant ulong PACING_TIMER = 5;
constant ulong DATA_PACKET = 0;
constant ulong FEEDBACK_PACKET = 1;
constant ulong TCP_DATA_PACKET = 2;
constant ulong TCP_ACK_PACKET = 3;
constant ulong PFC_PACKET = 4;
constant ulong DCQCN_CNP_PACKET = 5;
constant ulong ROCE_DATA_PACKET = 7;
constant ulong ROCE_ACK_PACKET = 8;
constant ulong ROCE_NACK_PACKET = 9;
constant ulong ROCE_PACING_TIMER_PACKET = 10;
// A same-server stage notification (delay-only NVLink) uses the sender's timer token, then
// an out-of-band frame on its host pair's lane carrying the whole chunk.
constant ulong STAGE_NOTIFY_PACKET = 11;
#if DAYS_SELECTIVE
constant ulong ROCE_SELECTIVE_ACK_PACKET = 13;
constant ulong ROCE_SELECTIVE_NACK_PACKET = 14;
#endif
#if DAYS_SWIFT
constant ulong SWIFT_DATA_PACKET = 15;
constant ulong SWIFT_ACK_PACKET = 16;
constant ulong SWIFT_NACK_PACKET = 17;
constant ulong SWIFT_RESOURCE_NACK_PACKET = 18;
constant ulong SWIFT_PACING_TIMER_PACKET = 19;
constant ulong SWIFT_DRAIN_TIMER_PACKET = 20;
#endif
constant ulong SCHED_FIFO = 0;
constant ulong SCHED_SP = 1;
constant ulong SCHED_DRR = 3;
constant ulong SCHED_WRR = 4;
constant ulong AQM_TAILDROP = 0;
constant ulong AQM_ECN = 1;

// Generator/controller ABI. CUBIC keeps exact 10^9-nanosegment fixed point and all transition
// arithmetic below uses the existing multi-limb integer primitives; no floating point is used.
constant uint G_VALID = 0;
constant uint G_OWNER = 1;
constant uint G_PACKETS = 2;
constant uint G_BYTES = 3;
constant uint G_STATUS = 4;
constant uint G_DEPARTURE = 5;
constant uint G_PAYLOAD = 6;
constant uint G_FEEDBACK = 8;
constant uint G_OUTSTANDING = 9;
constant uint G_UNACKNOWLEDGED = 10;
constant uint G_KIND = 11;
constant uint G_TCP_TOTAL = 12;
constant uint G_TCP_MSS = 13;
constant uint G_TCP_ACK_SIZE = 14;
constant uint G_TCP_NEXT = 15;
constant uint G_TCP_HIGHEST_ACK = 16;
constant uint G_TCP_FLIGHT = 17;
constant uint G_TCP_DUP_ACKS = 18;
constant uint G_TCP_RECOVERY_HIGH = 19;
constant uint G_TCP_LAST_ATTEMPT = 20;
constant uint G_TCP_TIMER_GENERATION = 21;
constant uint G_TCP_TIMER_ACTIVE = 22;
constant uint G_TCP_TIMER_ATTEMPT = 23;
constant uint G_TCP_TIMER_SEQUENCE = 24;
constant uint G_TCP_TIMER_DEADLINE = 25;
constant uint G_TCP_TIMER_STORED_GENERATION = 26;
constant uint G_TCP_TIMER_RTO = 27;
constant uint G_TCP_SRTT = 28;
constant uint G_TCP_RTTVAR = 29;
constant uint G_TCP_RTO = 30;
constant uint G_CONTROL = 31;
constant uint G_RATE_FIRST = 12;
constant uint G_RATE_INTERVAL = 13;
constant uint G_RATE_PACKET_SIZE = 14;
constant uint G_RATE_TOTAL = 15;
constant uint G_RATE_NUMERATOR = 16;
constant uint G_RATE_DENOMINATOR = 17;
constant uint G_RATE_CREDIT_LOW = 18;
constant uint G_RATE_CREDIT_HIGH = 19;
// DCQCN generator row (kind 3): words 12..19 keep the Rate layout above; the reaction-point
// controller (`executor/src/dcqcn.rs`) follows. Configuration words are immutable image data the
// transitions read; the initial rate and CNP size are not needed on device and stay host-side.
constant ulong GENERATOR_KIND_DCQCN = 3;
// The Mellanox-form DCQCN controller occupies words 20..=35 of a DCQCN or RoCE generator row, as
// `device_mechanism.rs` encodes them: configuration in 20..=28 (the fast-recovery count in the low
// 32 bits of 28, the target clamp in bit 32), state in 29..=35 (the stage in the low 32 bits of 35,
// then `armed`, `alpha_pending`, `decrease_pending` and `increase_armed` from bit 32).
constant uint G_DCQCN_MIN_RATE = 20;
constant uint G_DCQCN_MAX_RATE = 21;
constant uint G_DCQCN_ADDITIVE_RATE = 22;
constant uint G_DCQCN_HYPER_RATE = 23;
constant uint G_DCQCN_G = 24;
constant uint G_DCQCN_ALPHA_INTERVAL = 25;
constant uint G_DCQCN_DECREASE_INTERVAL = 26;
constant uint G_DCQCN_INCREASE_INTERVAL = 27;
constant uint G_DCQCN_STEPS_CLAMP = 28;
constant uint G_DCQCN_ALPHA = 29;
constant uint G_DCQCN_CURRENT_RATE = 30;
constant uint G_DCQCN_TARGET_RATE = 31;
constant uint G_DCQCN_NEXT_ALPHA = 32;
constant uint G_DCQCN_NEXT_DECREASE = 33;
constant uint G_DCQCN_NEXT_INCREASE = 34;
constant uint G_DCQCN_STATE = 35;
constant ulong DCQCN_CLAMP_BIT = 1ul << 32;
constant ulong DCQCN_ARMED_BIT = 1ul << 32;
constant ulong DCQCN_ALPHA_PENDING_BIT = 1ul << 33;
constant ulong DCQCN_DECREASE_PENDING_BIT = 1ul << 34;
constant ulong DCQCN_INCREASE_ARMED_BIT = 1ul << 35;
constant ulong DCQCN_STAGE_MASK = 0xfffffffful;
constant ulong DCQCN_ALPHA_ONE = 1ul << 63;
// The pacing credit scale (quanta per bit and second), shared with the RoCE pacer.
constant ulong DCQCN_SCALE = 1000000000ul;
// A DCQCN flow's notification-point state lives in that flow's per-flow receiver row of
// `tcp_state` (the row TCP uses for its cumulative-ACK receiver). Validation makes a flow's
// receiver either TCP or DCQCN, so the row is free, and DCQCN adds no words to any plane. Words
// 4..6 stay zero: they are the TCP receive-range metadata the readback compaction reads.
//   +0 marker: 2 = no CNP sent yet, 3 = +1 holds the last CNP time
//   +1 last CNP time  +2 CNP interval  +3 CNP size
constant ulong DCQCN_RECEIVER_NO_CNP = 2;
constant ulong DCQCN_RECEIVER_LAST_CNP = 3;
constant uint DR_LAST_CNP = 1;
constant uint DR_CNP_INTERVAL = 2;
constant uint DR_CNP_SIZE = 3;
// A RoCE queue-pair generator (kind 4) shares DCQCN's pacer words 12..15 and 18..19 and its
// controller words 20..35. Word 6 (`G_PAYLOAD`) is the stable pacing token.
//   16 next PSN  17 cumulative acknowledgment  36 window bytes  37 variable window
//   38 window-parked  40 pacer armed  41 timeout deadline  42 timeout
// The flow's receiver row holds marker 4 and, at +1, the absolute `tcp_state` offset of its
// record in the RoCE region; words 2..6 stay zero (the readback compaction reads 4..6).
constant ulong GENERATOR_KIND_ROCE = 4;
// A compute stage is a Constant generator (kind 0) whose interval word is its duration
// (the validator pins `interval_ns == duration_ns != 0`).
constant ulong GENERATOR_KIND_CONSTANT = 0;
constant uint G_COMPUTE_DURATION = 13;
// A stage notify's constant generator holds its lane latency in the first-departure word
// and its chunk in the packet-size word; `G_COMPUTE_DURATION` is its lead.
constant uint G_NOTIFY_LANE = 12;
constant uint G_NOTIFY_BYTES = 14;
constant uint G_ROCE_NEXT_PSN = 16;
constant uint G_ROCE_SND_UNA = 17;
constant uint G_ROCE_WINDOW = 36;
constant uint G_ROCE_VARIABLE_WINDOW = 37;
constant uint G_ROCE_WINDOW_PARKED = 38;
// `RoceCongestionControl` encodes DCQCN as 0 and no congestion control as 1.
constant uint G_ROCE_CONGESTION_CONTROL = 39;
constant uint G_ROCE_PACER_ARMED = 40;
constant uint G_ROCE_RTO_DEADLINE = 41;
constant uint G_ROCE_RTO = 42;
constant ulong ROCE_RECEIVER_MARKER = 4;
constant uint RR_TOTAL = 0;
constant uint RR_ACK_EVERY = 1;
constant uint RR_ACK_SIZE = 2;
constant uint RR_NACK_INTERVAL = 3;
constant uint RR_DUPLICATE_ACK = 4;
constant uint RR_EXPECTED = 5;
constant uint RR_SINCE_ACK = 6;
constant uint RR_NACK_PSN = 7;
constant uint RR_NACK_TIME = 8;
constant uint RR_FLAGS = 9;
constant ulong RR_FLAG_LAST_NACK = 1;
constant ulong ROCE_ACTION_ACK = 0;
constant ulong ROCE_ACTION_DUPLICATE_ACK = 1;
constant ulong ROCE_ACTION_NACK = 2;
constant ulong ROCE_ACTION_NACK_SUPPRESSED = 3;
constant ulong ROCE_ACTION_NONE = 4;
#if DAYS_SELECTIVE
constant ulong ROCE_SELECTIVE_RECEIVER_MARKER = 6;
constant uint SRX_TOTAL = 0;
constant uint SRX_MTU = 1;
constant uint SRX_ACK_SIZE = 2;
constant uint SRX_REORDER = 3;
constant uint SRX_WORDS = 4;
// Matches RR_EXPECTED (5) so stage_after_event reads selective frontiers directly.
constant uint SRX_EXPECTED_PSN = 5;
constant uint SRX_EXPECTED_ORD = 6;
constant uint SRX_HIGH_ORD = 7;
constant uint SRX_BITMAP = 8;

constant uint STX_REORDER = 0;
constant uint STX_RETRY_LIMIT = 1;
constant uint STX_WORDS = 2;
constant uint STX_UNA_ORD = 3;
constant uint STX_HIGH_ORD = 4;
constant uint STX_REPAIR_COUNT = 5;
constant uint STX_REPAIR_CURSOR = 6;
constant uint STX_TIMER_GEN = 7;
constant uint STX_ACTIVE_GEN = 8;
constant uint STX_RETRY_COUNT = 9;
constant uint STX_FLAGS = 10;
constant uint STX_FIRST_SEND_NS = 11;
constant uint STX_ACKED = 12;
constant ulong STX_FLAG_EXHAUSTED = 1;
constant ulong STX_FLAG_FIRST_SEND = 2;
#endif

#if DAYS_SWIFT
// Swift delay-based RoCE generator (kind 5) and receiver record layout, shared with
// `device_mechanism.rs` and `cuda_kernels.cu`.
constant ulong GENERATOR_KIND_SWIFT = 5;
constant uint G_SWIFT_MTU = 12;
constant uint G_SWIFT_TOTAL = 13;
constant uint G_SWIFT_NEXT_PSN = 14;
constant uint G_SWIFT_SND_UNA = 15;
constant uint G_SWIFT_RTO = 16;
constant uint G_SWIFT_MIN_RTO = 17;
constant uint G_SWIFT_RTO_DEADLINE = 18;
constant uint G_SWIFT_BASE_TARGET = 19;
constant uint G_SWIFT_HOP_NS = 20;
constant uint G_SWIFT_FLOW_SCALE = 21;
constant uint G_SWIFT_SRTT = 22;
constant uint G_SWIFT_SDELAY = 23;
constant uint G_SWIFT_FCWND = 24;
constant uint G_SWIFT_NCWND = 25;
constant uint G_SWIFT_FABRIC_MARKER = 26;
constant uint G_SWIFT_NIC_MARKER = 27;
constant uint G_SWIFT_IPG = 28;
constant uint G_SWIFT_LAST_SEND = 29;
constant uint G_SWIFT_MIN_CWND = 30;
constant uint G_SWIFT_MAX_CWND = 31;
constant uint G_SWIFT_AI_BETA = 32;
constant uint G_SWIFT_MAXCUT_EMA = 33;
constant uint G_SWIFT_HOPS_TARGET = 34;
constant uint G_SWIFT_STATE = 35;
constant uint G_SWIFT_SCALE_OFFSET = 36;
constant ulong SWIFT_STATE_NIC_DECREASE_BIT = 1ul << 32;
constant ulong SWIFT_STATE_HAS_SAMPLE_BIT = 1ul << 33;
constant ulong SWIFT_STATE_HAS_SENT_BIT = 1ul << 34;
constant ulong SWIFT_STATE_IN_RETRANSMIT_BIT = 1ul << 35;
constant ulong SWIFT_STATE_PACER_ARMED_BIT = 1ul << 36;
constant ulong SWIFT_STATE_PAUSE_PARKED_BIT = 1ul << 37;
constant ulong SWIFT_RECEIVER_MARKER = 7;
constant uint SWIFT_RECEIVER_HEADER_WORDS = 22;
constant uint SW_TOTAL = 0;
constant uint SW_MTU = 1;
constant uint SW_ACK_EVERY = 2;
constant uint SW_ACK_SIZE = 3;
constant uint SW_NACK_INTERVAL = 4;
constant uint SW_DRAIN_PAYLOAD = 5;
constant uint SW_RX_PACKETS = 6;
constant uint SW_RX_BYTES = 7;
constant uint SW_RX_SERVICE_BPS = 8;
constant uint SW_CONFIG_PACKED = 9;
constant uint SW_EXPECTED = 10;
constant uint SW_SINCE_ACK = 11;
constant uint SW_NACK_PSN = 12;
constant uint SW_NACK_TIME = 13;
constant uint SW_USED_PACKETS = 14;
constant uint SW_USED_BYTES = 15;
constant uint SW_EMA_PACKETS = 16;
constant uint SW_EMA_BYTES_LO = 17;
constant uint SW_EMA_BYTES_HI = 18;
constant uint SW_LAST_FINISH = 19;
constant uint SW_RING_STATE = 20;
constant uint SW_FLAGS = 21;
constant ulong SW_FLAG_LAST_NACK = 1;
constant ulong SW_FLAG_DRAIN_ARMED = 2;
constant ulong SWIFT_Q16 = 65536ul;
constant ulong SWIFT_MAX_TIME_NS = (1ul << 56) - 1ul;
constant ulong SWIFT_TIME_MASK = (1ul << 56) - 1ul;
constant uint SWIFT_LEVEL_SHIFT = 56;
constant ulong SWIFT_LEVEL_MASK = 31ul;
constant ulong SWIFT_DEPARTED_BIT = 1ul << 61;
constant ulong SWIFT_META_RESERVED_MASK = ~((1ul << 62) - 1ul);
constant ulong SWIFT_RETRANSMIT_LIMIT = 5;
constant ulong SWIFT_RETRANSMIT_TIMEOUT_SCALAR = 2;
#endif

constant uint CTL_KIND = 0;
constant uint CTL_MSS = 1;
constant uint CTL_CWND = 2;
constant uint CTL_SSTHRESH = 3;
constant uint CTL_PHASE = 4;
constant uint CTL_DUP_ACKS = 5;
constant uint CTL_RECOVERY_HIGH = 6;
constant uint CTL_EXTRA_0 = 7;
constant uint CTL_W_LAST_MAX = 8;
constant uint CTL_EPOCH = 9;
constant uint CTL_SRTT = 10;
constant uint CTL_K = 11;
// When CTL_KIND is zero these CUBIC slots are spare. Alpha + 1 selects DCTCP.
constant uint CTL_DCTCP_ALPHA = 8;
constant uint CTL_DCTCP_WINDOW_END = 9;
constant uint CTL_DCTCP_BYTES_ACKED = 10;
constant uint CTL_DCTCP_BYTES_MARKED = 11;
constant ulong DCTCP_SCALE = 65536;
constant ulong DCTCP_RECEIVER_MARKER = 5;

constant ulong TCP_SLOW_START = 0;
constant ulong TCP_CONGESTION_AVOIDANCE = 1;
constant ulong TCP_FAST_RECOVERY = 2;
constant ulong CUBIC_SCALE = 1000000000ul;
constant ulong CUBIC_MAX_WINDOW = 2000000000000000ul;
constant ulong TCP_MIN_RTO = 1000000000ul;
constant ulong TCP_MAX_RTO = 60000000000ul;
constant ulong TCP_RTO_GRANULARITY = 1000000ul;

constant ulong ERROR_CAPACITY = 1;
constant ulong ERROR_TRANSITION_CAPACITY = 2;
constant ulong ERROR_SEMANTIC = 3;
constant ulong ARENA_FEL = 1;
constant ulong ARENA_QUEUE = 2;
constant ulong ARENA_OUTBOX = 3;
constant ulong ARENA_WORKLIST = 4;
constant ulong ARENA_OBSERVED = 5;
constant ulong ARENA_DEPARTURES = 6;
constant ulong ARENA_ARRIVALS = 7;
constant ulong ARENA_CHANNEL_INBOX = 8;
constant ulong ARENA_SERVICE_STREAM = 9;
constant ulong ARENA_GENERATOR_STREAM = 10;
constant ulong ARENA_TCP_RECEIVER = 11;
constant ulong ARENA_TCP_SEGMENT_LEDGER = 12;
constant ulong ARENA_REMOTE_STAGING = 13;

constant uint L_FINISHED = 0;
constant uint L_TRANSITIONS = 1;
constant uint L_ERROR = 2;
constant uint L_ERROR_ARENA = 3;
constant uint L_ERROR_NODE = 4;
constant uint L_ERROR_CAPACITY = 5;
constant uint L_ERROR_DEMAND = 6;

inline bool key_less(const thread ulong *left, const thread ulong *right) {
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

inline bool stored_key_less(
    const device ulong *records,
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

inline bool stored_cross_key_less(
    const device ulong *left_records,
    ulong left_slot,
    const device ulong *right_records,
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

inline bool stored_word_cross_key_less(
    const device ulong *left_records,
    ulong left_word,
    const device ulong *right_records,
    ulong right_word
) {
    for (uint word = 0; word < 4; ++word) {
        if (left_records[left_word + word] != right_records[right_word + word]) {
            return left_records[left_word + word] < right_records[right_word + word];
        }
    }
    return false;
}

inline bool stored_thread_key_less(
    const device ulong *left_records,
    ulong left_slot,
    const thread ulong *right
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

inline bool stored_word_thread_key_less(
    const device ulong *left_records,
    ulong left_word,
    const thread ulong *right
) {
    for (uint word = 0; word < 4; ++word) {
        if (left_records[left_word + word] != right[word]) {
            return left_records[left_word + word] < right[word];
        }
    }
    return false;
}

inline void copy_thread_to_device(
    const thread ulong *source,
    device ulong *target,
    ulong slot
) {
    ulong offset = slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        target[offset + word] = source[word];
    }
}

inline void copy_device_to_thread(
    const device ulong *source,
    ulong slot,
    thread ulong *target
) {
    ulong offset = slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        target[word] = source[offset + word];
    }
}

inline void copy_device_record(
    const device ulong *source,
    ulong source_slot,
    device ulong *target,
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
inline uint stream_record_words(ulong stream, const device ulong *params) {
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        return CHANNEL_EVENT_WORDS;
    }
    if (stream < params[P_GENERATOR_STREAM_BASE]) {
        return SERVICE_EVENT_WORDS;
    }
    return GENERATOR_EVENT_WORDS;
}

inline ulong stream_record_offset(
    ulong stream,
    ulong physical,
    const device ulong *params,
    const device ulong *stream_state
) {
    return stream_state[stream * META_WORDS] +
        physical * ulong(stream_record_words(stream, params));
}

inline void encode_stream_record(
    const thread ulong *record,
    ulong stream,
    const device ulong *params,
    device ulong *encoded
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

inline void decode_stream_record(
    const device ulong *encoded,
    ulong stream,
    ulong node,
    const device ulong *params,
    thread ulong *record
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
// meta1, meta2]`. Transliterated from `cuda_kernels.cu`; see that file for the design note.
inline void encode_channel_record(const thread ulong *record, device ulong *encoded) {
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

inline void swap_records(device ulong *records, ulong left_slot, ulong right_slot) {
    ulong left = left_slot * EVENT_WORDS;
    ulong right = right_slot * EVENT_WORDS;
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        ulong value = records[left + word];
        records[left + word] = records[right + word];
        records[right + word] = value;
    }
}

inline ulong saturating_add_ulong(ulong left, ulong right) {
    return right > NONE - left ? NONE : left + right;
}

inline void set_capacity_error(
    device ulong *error,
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

inline void set_semantic_error(device ulong *error, ulong code, ulong node) {
    if (error[L_ERROR] == 0) {
        error[L_ERROR] = ERROR_SEMANTIC + code;
        error[L_ERROR_NODE] = node;
    }
}

// `pending_events` includes only live events. Remove a superseded retransmission timeout from
// the fallback heap in the transition that supersedes it. TCP ledger metadata word +3 holds
// the absolute record slot plus one, or zero if unarmed. Heap moves update this word only
// when it points to the moved record, so an imported stale timer cannot take ownership.
inline ulong tcp_timer_slot_word(ulong flow, const device ulong *params) {
    return params[P_TCP_LEDGER_META_OFFSET] + flow * TCP_LEDGER_META_WORDS + 3;
}

inline ulong heap_timer_owner(
    const device ulong *params,
    const device ulong *tcp_state,
    const device ulong *records,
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

inline void heap_swap(
    const device ulong *params,
    device ulong *tcp_state,
    device ulong *records,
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

inline void heap_move(
    const device ulong *params,
    device ulong *tcp_state,
    device ulong *records,
    ulong source_slot,
    ulong target_slot
) {
    ulong owner = heap_timer_owner(params, tcp_state, records, source_slot);
    copy_device_record(records, source_slot, records, target_slot);
    if (owner != NONE) {
        tcp_state[tcp_timer_slot_word(owner, params)] = target_slot + 1;
    }
}

[[gnu::noinline]]
inline bool heap_push(
    ulong node,
    const thread ulong *record,
    device ulong *error,
    const device ulong *params,
    device ulong *meta,
    device ulong *records,
    device ulong *tcp_state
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

inline bool heap_pop(
    ulong node,
    const device ulong *params,
    device ulong *meta,
    device ulong *records,
    device ulong *tcp_state,
    thread ulong *record,
    thread ulong &timer_owner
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

inline bool heap_root_time(
    ulong node,
    const device ulong *meta,
    const device ulong *records,
    thread ulong &time
) {
    ulong base = node * META_WORDS;
    if (meta[base + 3] == 0) {
        return false;
    }
    time = records[meta[base] * EVENT_WORDS + E_TIME];
    return true;
}

inline ulong stream_arena(ulong stream, const device ulong *params) {
    if (stream < params[P_SERVICE_STREAM_BASE]) {
        return ARENA_CHANNEL_INBOX;
    }
    if (stream < params[P_GENERATOR_STREAM_BASE]) {
        return ARENA_SERVICE_STREAM;
    }
    return ARENA_GENERATOR_STREAM;
}

inline void active_update_stream_key(
    ulong node,
    ulong active_index,
    ulong stream,
    ulong physical,
    const device ulong *params,
    device ulong *stream_state,
    const device ulong *stream_records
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

inline bool active_add(
    ulong node,
    ulong stream,
    const thread ulong *record,
    const device ulong *params,
    device ulong *error,
    device ulong *stream_state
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

inline void active_update_key(
    ulong node,
    ulong active_index,
    const device ulong *params,
    device ulong *stream_state,
    const device ulong *records,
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

inline ulong active_find(
    ulong node,
    ulong stream,
    const device ulong *params,
    const device ulong *stream_state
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

inline bool active_refresh_source(
    ulong node,
    ulong stream,
    const device ulong *params,
    device ulong *error,
    device ulong *stream_state,
    const device ulong *records,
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

inline void active_remove(
    ulong node,
    ulong active_index,
    const device ulong *params,
    device ulong *stream_state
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
//
// Forced inline, as CUDA's `__forceinline__` is. With plain `inline`, the queue-pair ACK/NACK
// driver's call site (the third) slowed the mechanisms pipeline on DCQCN images that never reach it.
[[gnu::always_inline]] inline bool heap_remove_timer(
    ulong node,
    ulong flow,
    ulong attempt,
    ulong deadline,
    device ulong *error,
    const device ulong *params,
    device ulong *meta,
    device ulong *records,
    device ulong *stream_state,
    device ulong *tcp_state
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

inline bool stream_push(
    ulong node,
    ulong stream,
    const thread ulong *record,
    bool activate,
    const device ulong *params,
    device ulong *error,
    device ulong *stream_state,
    device ulong *stream_records
) {
    ulong base = stream * META_WORDS;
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
        if (!stored_word_thread_key_less(stream_records, tail_word, record)) {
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
    RECORD_STREAM_HIGH_WATER(params, stream_state, stream, count + 1);
    return count != 0 || !activate ||
        active_add(node, stream, record, params, error, stream_state);
}

inline bool fallback_push(
    ulong node,
    const thread ulong *record,
    const device ulong *params,
    device ulong *error,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *stream_state,
    device ulong *tcp_state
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

inline bool classified_push(
    ulong node,
    const thread ulong *record,
    const device ulong *params,
    device ulong *error,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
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

inline bool active_key_less(
    const device ulong *stream_state,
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

inline bool fel_peek(
    ulong node,
    const device ulong *params,
    const device ulong *fel_meta,
    const device ulong *fel_records,
    const device ulong *stream_state,
    const device ulong *stream_records,
    thread ulong *record,
    thread ulong &selected_active,
    thread ulong &selected_stream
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
        ulong base = selected_stream * META_WORDS;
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

inline bool fel_root_time(
    ulong node,
    const device ulong *params,
    const device ulong *fel_meta,
    const device ulong *fel_records,
    const device ulong *stream_state,
    const device ulong *stream_records,
    thread ulong &time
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

inline bool fel_pop_selected(
    ulong node,
    ulong selected_active,
    ulong selected_stream,
    const device ulong *params,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state,
    thread ulong *record,
    thread ulong &timer_owner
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
    ulong base = selected_stream * META_WORDS;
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

inline bool fel_pop(
    ulong node,
    const device ulong *params,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state,
    thread ulong *record,
    thread ulong &timer_owner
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

inline bool before_horizon(ulong time, const device ulong *control) {
    return control[C_HORIZON_HI] != 0 || time < control[C_HORIZON_LO];
}

inline bool queue_push(
    ulong node,
    const thread ulong *record,
    device ulong *error,
    const device ulong *params,
    device ulong *meta,
    device ulong *records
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
    RECORD_QUEUE_HIGH_WATER(params, meta, node, count + 1);
    return true;
}

// Match Scalar's `PacketKind::is_roce_control` after masking the ECN bit. RoCE ACKs, RoCE NACKs
// and DCQCN CNPs use the feedback class.
inline bool roce_control_kind(ulong kind_word) {
#if DAYS_HPCC
    uint kind = hpcc_packet_kind_u32(kind_word);
    return kind == uint(DCQCN_CNP_PACKET) || kind == uint(ROCE_ACK_PACKET) ||
        kind == uint(ROCE_NACK_PACKET) || kind == uint(HPCC_ACK_PACKET) ||
        kind == uint(HPCC_NACK_PACKET);
#else
    ulong kind = kind_word & PK_KIND_MASK;
    return kind == DCQCN_CNP_PACKET || kind == ROCE_ACK_PACKET || kind == ROCE_NACK_PACKET
#if DAYS_SELECTIVE
        || kind == ROCE_SELECTIVE_ACK_PACKET || kind == ROCE_SELECTIVE_NACK_PACKET
#endif
#if DAYS_SWIFT
        || kind == SWIFT_ACK_PACKET || kind == SWIFT_NACK_PACKET
        || kind == SWIFT_RESOURCE_NACK_PACKET
#endif
        ;
#endif
}

// Match Scalar's `enqueue_source_packet` key (rank, has_source_time, source_time_ns, flow, id).
// Only the mechanisms kernel needs to rank RoCE control packets first. `right_control` describes
// the new packet. `E_PHASE` marks a known source time in `E_TIME`. Restored packets use phase 0.
inline bool source_queue_key_less_or_equal(
    const device ulong *records,
    ulong left_slot,
    const thread ulong *right,
    bool right_control
) {
    ulong left = left_slot * EVENT_WORDS;
    if (DAYS_MECHANISMS) {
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

[[gnu::noinline]]
inline bool source_queue_insert(
    ulong node,
    const thread ulong *record,
    device ulong *error,
    const device ulong *params,
    device ulong *meta,
    device ulong *records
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
    bool control = DAYS_MECHANISMS && roce_control_kind(record[PK_KIND]);
    if (DAYS_MECHANISMS && control) {
        // Insert after the leading control packets whose keys are less than or equal to the new
        // key, as in Scalar's `enqueue_source_packet`. If there are packets behind this prefix,
        // shift only the prefix toward the head, leaving the queued data in place.
        ulong run = 0;
        while (run < count) {
            ulong slot = offset + (head + run) % capacity;
            if (!roce_control_kind(records[slot * EVENT_WORDS + PK_KIND]) ||
                !source_queue_key_less_or_equal(records, slot, record, true)) {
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
        RECORD_QUEUE_HIGH_WATER(params, meta, node, count + 1);
        return true;
    }
    ulong insertion = count;
    while (insertion != 0) {
        ulong previous = insertion - 1;
        ulong previous_slot = offset + (head + previous) % max(capacity, 1ul);
        if (source_queue_key_less_or_equal(records, previous_slot, record, false)) {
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
    RECORD_QUEUE_HIGH_WATER(params, meta, node, count + 1);
    return true;
}

inline bool queue_pop(
    ulong node,
    device ulong *meta,
    const device ulong *records,
    thread ulong *record
) {
    ulong base = node * QUEUE_META_WORDS;
    ulong offset = meta[base];
    ulong capacity = meta[base + 1];
    ulong head = meta[base + 2];
    ulong count = meta[base + 3];
    if (count == 0) {
        return false;
    }
    copy_device_to_thread(records, offset + head, record);
    meta[base + 2] = (head + 1) % max(capacity, 1ul);
    meta[base + 3] = count - 1;
    return true;
}

inline bool queue_remove_at(
    ulong node,
    ulong logical,
    device ulong *meta,
    device ulong *records,
    thread ulong *record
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
        return queue_pop(node, meta, records, record);
    }
    ulong physical = (head + logical) % max(capacity, 1ul);
    copy_device_to_thread(records, offset + physical, record);
    for (ulong cursor = logical; cursor + 1 < count; ++cursor) {
        ulong source = offset + (head + cursor + 1) % max(capacity, 1ul);
        ulong target = offset + (head + cursor) % max(capacity, 1ul);
        copy_device_record(records, source, records, target);
    }
    meta[base + 3] = count - 1;
    return true;
}

inline bool queue_front(
    ulong node,
    const device ulong *meta,
    const device ulong *records,
    thread ulong *record
) {
    ulong base = node * QUEUE_META_WORDS;
    if (meta[base + 3] == 0) {
        return false;
    }
    copy_device_to_thread(records, meta[base] + meta[base + 2], record);
    return true;
}

inline ulong event_phase(ulong kind) {
    if (kind == TX_COMPLETE || kind == RETRANSMISSION_TIMEOUT || kind == PACING_TIMER) {
        return 1;
    }
    if (kind == TX_READY) {
        return 2;
    }
    return 0;
}

inline void add_summary(
    device ulong *summary,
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

inline bool append_observed(
    ulong node,
    const thread ulong *packet,
    device ulong *error,
    const device ulong *params,
    device ulong *observation_meta,
    device ulong *observed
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

inline bool record_sourced(
    ulong node,
    const thread ulong *packet,
    device ulong *error,
    const device ulong *params,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed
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

inline bool record_departure(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures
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

inline bool record_arrival(
    ulong node,
    const thread ulong *event,
    ulong disposition,
    device ulong *error,
    const device ulong *params,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals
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

// The producer reserves space from the round-start snapshot. The consumer sees the appended
// records only after merge. See `append_remote` in `cuda_kernels.cu` for the batch layout.
inline bool append_remote(
    ulong node,
    const thread ulong *record,
    device ulong *error,
    const device ulong *params,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records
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
            ulong previous = written != 0 ? slot : tail;
            if (written != 0 || pending != 0) {
                previous = previous == 0 ? capacity - 1 : previous - 1;
                if (!stored_word_thread_key_less(
                    stream_records,
                    offset + previous * CHANNEL_EVENT_WORDS,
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
    RECORD_REMOTE_HIGH_WATER(params, remote_meta, node, index + 1);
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

[[gnu::noinline]]
inline bool emit_child(
    ulong node,
    const thread ulong *parent,
    ulong target,
    ulong kind,
    ulong time,
    const thread ulong *packet,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong sequence = node_state[node_base + N_NEXT_ORIGIN];
    if (sequence == NONE) {
        set_semantic_error(error, 1, node);
        return false;
    }
    node_state[node_base + N_NEXT_ORIGIN] = sequence + 1;
    ulong child[EVENT_WORDS];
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

inline bool checked_add(ulong left, ulong right, thread ulong &result) {
    result = left + right;
    return result >= left;
}

inline bool u128_add(
    ulong left_low,
    ulong left_high,
    ulong right_low,
    ulong right_high,
    thread ulong &result_low,
    thread ulong &result_high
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

inline bool u128_mul_u64(
    ulong left_low,
    ulong left_high,
    ulong right,
    thread ulong &result_low,
    thread ulong &result_high
) {
    if (left_high != 0 && mulhi(left_high, right) != 0) {
        return false;
    }
    result_low = left_low * right;
    ulong low_high = mulhi(left_low, right);
    ulong high_low = left_high * right;
    if (low_high > NONE - high_low) {
        return false;
    }
    result_high = low_high + high_low;
    return true;
}

inline bool u128_mul(
    ulong left_low,
    ulong left_high,
    ulong right_low,
    ulong right_high,
    thread ulong &result_low,
    thread ulong &result_high
) {
    if ((left_high != 0 && right_high != 0) ||
        mulhi(left_low, right_high) != 0 || mulhi(left_high, right_low) != 0) {
        return false;
    }
    result_low = left_low * right_low;
    ulong high = mulhi(left_low, right_low);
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

inline bool u128_from_mul_u64(
    ulong left,
    ulong right,
    thread ulong &result_low,
    thread ulong &result_high
) {
    result_low = left * right;
    result_high = mulhi(left, right);
    return true;
}

inline bool u128_at_least(
    ulong left_low,
    ulong left_high,
    ulong right_low,
    ulong right_high
) {
    return left_high > right_high || (left_high == right_high && left_low >= right_low);
}

inline void u128_sub(
    ulong left_low,
    ulong left_high,
    ulong right_low,
    ulong right_high,
    thread ulong &result_low,
    thread ulong &result_high
) {
    result_low = left_low - right_low;
    result_high = left_high - right_high - (left_low < right_low ? 1ul : 0ul);
}

inline void big_clear(thread uint *value, uint limbs) {
    for (uint limb = 0; limb < limbs; ++limb) {
        value[limb] = 0;
    }
}

inline int big_compare(
    const thread uint *left,
    const thread uint *right,
    uint limbs
) {
    for (int limb = int(limbs) - 1; limb >= 0; --limb) {
        if (left[limb] != right[limb]) {
            return left[limb] < right[limb] ? -1 : 1;
        }
    }
    return 0;
}

inline ulong big_div_u64(
    const thread uint *value,
    uint limbs,
    ulong divisor,
    thread uint *quotient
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

inline uint big_div_u32(
    const thread uint *value,
    uint limbs,
    uint divisor,
    thread uint *quotient
) {
    ulong remainder = 0;
    for (int limb = int(limbs) - 1; limb >= 0; --limb) {
        ulong current = (remainder << 32) | ulong(value[uint(limb)]);
        quotient[uint(limb)] = uint(current / ulong(divisor));
        remainder = current % ulong(divisor);
    }
    return uint(remainder);
}

inline void big_multiply(
    const thread uint *left,
    uint left_limbs,
    const thread uint *right,
    uint right_limbs,
    thread uint *product,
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

inline void u64_limbs(ulong value, thread uint *limbs) {
    limbs[0] = uint(value);
    limbs[1] = uint(value >> 32);
}

inline void multiply_u64(ulong left, ulong right, thread uint *product) {
    uint left_limbs[2];
    uint right_limbs[2];
    u64_limbs(left, left_limbs);
    u64_limbs(right, right_limbs);
    big_multiply(left_limbs, 2, right_limbs, 2, product, 4);
}

inline ulong saturating_add_u64(ulong left, ulong right) {
    ulong result = left + right;
    return result < left ? NONE : result;
}

inline ulong saturating_mul_u64(ulong left, ulong right) {
    return left != 0 && right > NONE / left ? NONE : left * right;
}

inline ulong quotient_u64_saturating(const thread uint *quotient, uint limbs) {
    for (uint limb = 2; limb < limbs; ++limb) {
        if (quotient[limb] != 0) {
            return NONE;
        }
    }
    return ulong(quotient[0]) | (ulong(quotient[1]) << 32);
}

inline ulong mul_div_u64(ulong value, ulong numerator, ulong denominator) {
    uint product[4];
    uint quotient[4];
    multiply_u64(value, numerator, product);
    big_div_u64(product, 4, max(denominator, 1ul), quotient);
    return quotient_u64_saturating(quotient, 4);
}

inline ulong weighted_div_u64(ulong value, ulong multiplier, ulong addend, ulong denominator) {
    uint value_limbs[2];
    uint multiplier_limbs[2];
    uint product[4];
    u64_limbs(value, value_limbs);
    u64_limbs(multiplier, multiplier_limbs);
    big_multiply(value_limbs, 2, multiplier_limbs, 2, product, 4);
    ulong sum = ulong(product[0]) + ulong(uint(addend));
    product[0] = uint(sum);
    ulong carry = sum >> 32;
    sum = ulong(product[1]) + ulong(uint(addend >> 32)) + carry;
    product[1] = uint(sum);
    carry = sum >> 32;
    for (uint limb = 2; limb < 4 && carry != 0; ++limb) {
        sum = ulong(product[limb]) + carry;
        product[limb] = uint(sum);
        carry = sum >> 32;
    }
    uint quotient[4];
    big_div_u64(product, 4, max(denominator, 1ul), quotient);
    return quotient_u64_saturating(quotient, 4);
}

inline void cube_u64(ulong value, thread uint *cube) {
    uint square[4];
    uint value_limbs[2];
    multiply_u64(value, value, square);
    u64_limbs(value, value_limbs);
    big_multiply(square, 4, value_limbs, 2, cube, 6);
}

inline ulong cubic_k_ns(ulong gap_scaled) {
    if (gap_scaled == 0) {
        return 0;
    }
    // (W_max - cwnd_epoch) / C in ns cubed is at most 5e33 < 2^114.
    uint radicand[6];
    multiply_u64(gap_scaled, 2500000000000000000ul, radicand);
    radicand[4] = 0;
    radicand[5] = 0;
    ulong low = 0;
    ulong high = 1ul << 38;
    for (uint iteration = 0; iteration < 38; ++iteration) {
        ulong middle = low + (high - low) / 2;
        uint candidate[6];
        cube_u64(middle, candidate);
        if (big_compare(candidate, radicand, 6) <= 0) {
            low = middle;
        } else {
            high = middle;
        }
    }
    return low;
}

inline ulong cubic_magnitude(ulong distance) {
    // d^3 is 192 bits and the numerator 2*d^3 is 193 bits. Seven limbs cover the exact value;
    // division then saturates only when the scalar quotient exceeds u64.
    uint cube[6];
    cube_u64(distance, cube);
    uint doubled[7];
    big_clear(doubled, 7);
    uint carry = 0;
    for (uint limb = 0; limb < 6; ++limb) {
        uint next = cube[limb] >> 31;
        doubled[limb] = (cube[limb] << 1) | carry;
        carry = next;
    }
    doubled[6] = carry;
    // Split 5e18 into exact integral divisions. For non-negative integers,
    // nested floor divisions equal division by the product. Keeping each divisor
    // within 32 bits avoids a Metal compiler miscompile observed for larger
    // divisors in large CUBIC congestion-avoidance corpora.
    uint divided_by_five[7];
    uint divided_by_first_billion[7];
    uint quotient[7];
    big_div_u32(doubled, 7, 5, divided_by_five);
    big_div_u32(divided_by_five, 7, 1000000000, divided_by_first_billion);
    big_div_u32(divided_by_first_billion, 7, 1000000000, quotient);
    return quotient_u64_saturating(quotient, 7);
}

inline ulong cubic_window_scaled(ulong w_max_scaled, ulong k_ns, ulong elapsed_ns) {
    bool negative = elapsed_ns < k_ns;
    ulong distance = negative ? k_ns - elapsed_ns : elapsed_ns - k_ns;
    ulong magnitude = cubic_magnitude(distance);
    if (negative) {
        return max(w_max_scaled > magnitude ? w_max_scaled - magnitude : 0, CUBIC_SCALE);
    }
    return min(
        max(saturating_add_u64(w_max_scaled, magnitude), CUBIC_SCALE),
        CUBIC_MAX_WINDOW
    );
}

inline ulong controller_cwnd_bytes(const thread ulong *control) {
    return control[CTL_KIND] == 0
        ? control[CTL_CWND]
        : mul_div_u64(control[CTL_CWND], max(control[CTL_MSS], 1ul), CUBIC_SCALE);
}

// Days TCP v1. A nonzero kind word holds W_est + 1, preserving the device stride.
inline void cubic_start_epoch(thread ulong *control, ulong now_ns) {
    ulong cwnd = control[CTL_CWND];
    control[CTL_EPOCH] = now_ns;
    if (control[CTL_EXTRA_0] == 0) {
        control[CTL_EXTRA_0] = cwnd;
    }
    if (control[CTL_W_LAST_MAX] == 0) {
        control[CTL_W_LAST_MAX] = cwnd;
    }
    control[CTL_KIND] = cwnd + 1;
    ulong peak = control[CTL_EXTRA_0];
    control[CTL_K] = cubic_k_ns(peak > cwnd ? peak - cwnd : 0);
}

inline void cubic_avoidance(thread ulong *control, ulong acked, ulong now_ns) {
    if (control[CTL_EPOCH] == NONE) {
        cubic_start_epoch(control, now_ns);
    }
    ulong elapsed = now_ns >= control[CTL_EPOCH] ? now_ns - control[CTL_EPOCH] : 0;
    ulong cwnd = control[CTL_CWND];
    ulong estimate = control[CTL_KIND] - 1;
    bool below_prior = estimate < control[CTL_W_LAST_MAX];
    ulong growth = mul_div_u64(
        acked, below_prior ? 9 * CUBIC_SCALE : CUBIC_SCALE, below_prior ? 17 * cwnd : cwnd
    );
    estimate = min(saturating_add_u64(estimate, growth), CUBIC_MAX_WINDOW);
    control[CTL_KIND] = estimate + 1;
    ulong peak = control[CTL_EXTRA_0];
    if (cubic_window_scaled(peak, control[CTL_K], elapsed) < estimate) {
        control[CTL_CWND] = max(cwnd, estimate);
    } else {
        ulong target = cubic_window_scaled(
            peak, control[CTL_K], saturating_add_u64(elapsed, control[CTL_SRTT])
        );
        target = min(max(target, cwnd), cwnd + cwnd / 2);
        ulong delta = mul_div_u64(target - cwnd, CUBIC_SCALE, cwnd);
        control[CTL_CWND] = min(cwnd + delta, CUBIC_MAX_WINDOW);
    }
}

inline void cubic_reduce(thread ulong *control, ulong flight) {
    ulong scaled = min(mul_div_u64(flight, CUBIC_SCALE, control[CTL_MSS]), CUBIC_MAX_WINDOW);
    control[CTL_SSTHRESH] = max(mul_div_u64(scaled, 7, 10), 2 * CUBIC_SCALE);
    control[CTL_W_LAST_MAX] = control[CTL_CWND];
    control[CTL_EPOCH] = NONE;
    control[CTL_K] = 0;
    control[CTL_KIND] = 1;
}

inline void controller_fast_retransmit(thread ulong *control, ulong flight) {
    if (control[CTL_KIND] == 0) {
        ulong minimum = saturating_mul_u64(control[CTL_MSS], 2);
        control[CTL_SSTHRESH] = max(flight / 2, minimum);
        control[CTL_CWND] = saturating_add_u64(
            control[CTL_SSTHRESH], saturating_mul_u64(control[CTL_MSS], 3)
        );
        control[CTL_EXTRA_0] = 0;
    } else {
        cubic_reduce(control, flight);
        ulong current = control[CTL_CWND];
        control[CTL_EXTRA_0] = current < control[CTL_EXTRA_0]
            ? mul_div_u64(current, 17, 20)
            : current;
        control[CTL_CWND] = min(control[CTL_SSTHRESH] + 3 * CUBIC_SCALE, CUBIC_MAX_WINDOW);
    }
    control[CTL_PHASE] = TCP_FAST_RECOVERY;
}

inline bool controller_duplicate_ack(thread ulong *control, ulong flight) {
    control[CTL_DUP_ACKS] = saturating_add_u64(control[CTL_DUP_ACKS], 1);
    if (control[CTL_PHASE] == TCP_FAST_RECOVERY) {
        control[CTL_CWND] = control[CTL_KIND] == 0
            ? saturating_add_u64(control[CTL_CWND], control[CTL_MSS])
            : min(control[CTL_CWND] + CUBIC_SCALE, CUBIC_MAX_WINDOW);
    } else if (control[CTL_DUP_ACKS] == 3 && control[CTL_RECOVERY_HIGH] == 0) {
        controller_fast_retransmit(control, flight);
        return true;
    }
    return false;
}

// RFC 8257 section 3.3. Only an advancing ACK contributes. Return true if
// this observation replaces the ordinary Reno growth: with a reduction, or,
// for an ACK with ECE (RFC 3168 section 6.1.2), with the same window.
inline bool dctcp_observe(
    thread ulong *control,
    ulong bytes,
    ulong acknowledgment,
    ulong next_sequence,
    bool ece
) {
    ulong total = saturating_add_u64(control[CTL_DCTCP_BYTES_ACKED], bytes);
    ulong marked = saturating_add_u64(control[CTL_DCTCP_BYTES_MARKED], ece ? bytes : 0ul);
    bool recovering = control[CTL_RECOVERY_HIGH] != 0 || control[CTL_PHASE] == TCP_FAST_RECOVERY;
    if (acknowledgment <= control[CTL_DCTCP_WINDOW_END]) {
        control[CTL_DCTCP_BYTES_ACKED] = total;
        control[CTL_DCTCP_BYTES_MARKED] = marked;
        if (!ece || recovering) {
            return false;
        }
        control[CTL_DUP_ACKS] = 0;
        return true;
    }
    // Include the crossing ACK and capture SND.NXT before the sender refills.
    // Fast path for ordinary windows, full-width division for large byte counts.
    ulong fraction = marked <= (NONE >> 16)
        ? (marked << 16) / total
        : mul_div_u64(marked, DCTCP_SCALE, total);
    ulong alpha = control[CTL_DCTCP_ALPHA] - 1;
    if (alpha < 16) {
        alpha = 0;
    }
    alpha = min(DCTCP_SCALE, alpha - alpha / 16 + fraction / 16);
    control[CTL_DCTCP_ALPHA] = alpha + 1;
    control[CTL_DCTCP_WINDOW_END] = next_sequence;
    control[CTL_DCTCP_BYTES_ACKED] = 0;
    control[CTL_DCTCP_BYTES_MARKED] = 0;
    if (marked == 0 || recovering) {
        return false;
    }
    // Floor the full product divided by 2 * SCALE = 2^17.
    ulong cwnd = control[CTL_CWND];
    ulong factor = 2 * DCTCP_SCALE - alpha;
    ulong reduced = (mulhi(cwnd, factor) << 47) | ((cwnd * factor) >> 17);
    control[CTL_CWND] = max(control[CTL_MSS], reduced);
    control[CTL_SSTHRESH] = control[CTL_CWND];
    control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
    control[CTL_DUP_ACKS] = 0;
    control[CTL_EXTRA_0] = 0;
    return true;
}

inline void controller_new_ack(
    thread ulong *control,
    ulong acknowledged_bytes,
    ulong now_ns,
    ulong rtt_sample,
    ulong acknowledgment
) {
    control[CTL_DUP_ACKS] = 0;
    ulong high = control[CTL_RECOVERY_HIGH];
    if (acknowledgment > high) {
        control[CTL_RECOVERY_HIGH] = 0;
    }
    bool cubic = control[CTL_KIND] != 0;
    ulong acked = acknowledged_bytes;
    ulong segment = control[CTL_MSS];
    if (cubic) {
        ulong sample = max(rtt_sample, 1ul);
        control[CTL_SRTT] = control[CTL_SRTT] == 0
            ? sample
            : weighted_div_u64(control[CTL_SRTT], 7, sample, 8);
        acked = mul_div_u64(acknowledged_bytes, CUBIC_SCALE, segment);
        segment = CUBIC_SCALE;
    }

    if (control[CTL_PHASE] == TCP_FAST_RECOVERY) {
        if (high != 0 && acknowledgment >= high) {
            control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
            control[CTL_CWND] = max(control[CTL_SSTHRESH], segment);
            if (cubic) {
                cubic_start_epoch(control, now_ns);
            } else {
                control[CTL_EXTRA_0] = 0;
            }
        } else {
            ulong debit = acked >= segment ? acked - segment : acked;
            ulong cwnd = control[CTL_CWND];
            control[CTL_CWND] = max(segment, cwnd > debit ? cwnd - debit : 0);
        }
    } else if (control[CTL_PHASE] == TCP_SLOW_START) {
        ulong window = saturating_add_u64(control[CTL_CWND], min(segment, acked));
        control[CTL_CWND] = cubic ? min(window, CUBIC_MAX_WINDOW) : window;
        if (control[CTL_CWND] >= control[CTL_SSTHRESH]) {
            control[CTL_PHASE] = TCP_CONGESTION_AVOIDANCE;
            if (cubic) {
                cubic_start_epoch(control, now_ns);
            } else {
                control[CTL_CWND] = control[CTL_SSTHRESH];
                control[CTL_EXTRA_0] = 0;
            }
        }
    } else if (cubic) {
        cubic_avoidance(control, acked, now_ns);
    } else {
        control[CTL_EXTRA_0] = saturating_add_u64(control[CTL_EXTRA_0], acked);
        while (control[CTL_EXTRA_0] >= max(control[CTL_CWND], 1ul)) {
            control[CTL_EXTRA_0] -= max(control[CTL_CWND], 1ul);
            control[CTL_CWND] = saturating_add_u64(control[CTL_CWND], segment);
        }
    }
}

inline void controller_timeout(thread ulong *control, ulong flight, ulong recovery_high) {
    if (control[CTL_KIND] == 0) {
        control[CTL_SSTHRESH] = max(flight / 2, saturating_mul_u64(control[CTL_MSS], 2));
        control[CTL_CWND] = control[CTL_MSS];
        control[CTL_EXTRA_0] = 0;
    } else {
        cubic_reduce(control, flight);
        control[CTL_CWND] = CUBIC_SCALE;
        control[CTL_EXTRA_0] = 0;
    }
    control[CTL_PHASE] = TCP_SLOW_START;
    control[CTL_DUP_ACKS] = 0;
    control[CTL_RECOVERY_HIGH] = recovery_high;
}

inline ulong update_rto(thread ulong &srtt, thread ulong &rtt_var, ulong sample) {
    sample = max(sample, 1ul);
    if (srtt == 0) {
        srtt = sample;
        rtt_var = sample / 2;
    } else {
        ulong deviation = srtt > sample ? srtt - sample : sample - srtt;
        rtt_var = weighted_div_u64(rtt_var, 3, deviation, 4);
        srtt = weighted_div_u64(srtt, 7, sample, 8);
    }
    ulong variance = max(saturating_mul_u64(rtt_var, 4), TCP_RTO_GRANULARITY);
    return min(max(saturating_add_u64(srtt, variance), TCP_MIN_RTO), TCP_MAX_RTO);
}

inline bool serialization_ns(
    ulong bytes,
    ulong rate,
    thread ulong &result
) {
    if (rate == 0) {
        return false;
    }
    ulong scale = 8000000000ul;
    ulong high = mulhi(bytes, scale);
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

// DRR and WRR skip packets whose priority is paused, preserving Scalar's eligible order.
// The low byte holds the data class. XOR it with the next byte for CNP, RoCE ACK and
// RoCE NACK feedback. Higher bits can hold the host's queue-pair slot.
// Use one overload per packet address space.
inline ulong pfc_class_of(ulong word, ulong kind_word) {
#if DAYS_HPCC
    uint kind = hpcc_packet_kind_u32(kind_word);
    if (kind == uint(DCQCN_CNP_PACKET) || kind == uint(ROCE_ACK_PACKET) ||
        kind == uint(ROCE_NACK_PACKET) || kind == uint(HPCC_ACK_PACKET) ||
        kind == uint(HPCC_NACK_PACKET)) {
        word ^= word >> 8;
    }
#else
    ulong kind = kind_word & PK_KIND_MASK;
    if (kind == DCQCN_CNP_PACKET || kind == ROCE_ACK_PACKET || kind == ROCE_NACK_PACKET
#if DAYS_SELECTIVE
        || kind == ROCE_SELECTIVE_ACK_PACKET || kind == ROCE_SELECTIVE_NACK_PACKET
#endif
#if DAYS_SWIFT
        || kind == SWIFT_ACK_PACKET || kind == SWIFT_NACK_PACKET
        || kind == SWIFT_RESOURCE_NACK_PACKET
#endif
    ) {
        word ^= word >> 8;
    }
#endif
    return word & 0xfful;
}

inline ulong pfc_packet_priority(
    const device ulong *packet,
    const device ulong *params,
    const device ulong *scheduler_state
) {
    return pfc_class_of(
        scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + packet[PK_FLOW]],
        packet[PK_KIND]);
}

inline ulong pfc_packet_priority(
    const thread ulong *packet,
    const device ulong *params,
    const device ulong *scheduler_state
) {
    return pfc_class_of(
        scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + packet[PK_FLOW]],
        packet[PK_KIND]);
}

// A flow's data class (the class a queue pair's pacer pauses on).
inline ulong pfc_flow_data_class(
    ulong flow,
    const device ulong *params,
    const device ulong *scheduler_state
) {
    return scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + flow] & 0xfful;
}

// The host PFC row stores eight parked bitsets after its queue-pair list.
// Each class takes `ceil(Q / 64)` words for the Q pairs in that list.
inline ulong pfc_parked_bitset(ulong list, ulong pairs, ulong priority) {
    return list + 1 + pairs + priority * ((pairs + 63) / 64);
}

// Mark the pair in its data class when a paused tick parks it.
inline void pfc_mark_parked(
    ulong pfc_row,
    ulong flow,
    const device ulong *params,
    device ulong *scheduler_state
) {
    ulong word = scheduler_state[params[P_PFC_OFFSET] + params[P_NODE_COUNT] + flow];
    ulong slot = word >> 16;
    ulong list = scheduler_state[pfc_row + 4];
    ulong bitset = pfc_parked_bitset(list, scheduler_state[list], word & 0xfful);
    scheduler_state[bitset + slot / 64] |= 1ul << (slot % 64);
}

inline bool scheduler_first_packet_for_class(
    ulong node,
    ulong class_count,
    ulong class_index,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    const device ulong *params,
    const device ulong *scheduler_state,
    ulong paused_mask,
    thread ulong &position,
    thread ulong &size
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong offset = queue_meta[meta_base];
    ulong capacity = queue_meta[meta_base + 1];
    ulong head = queue_meta[meta_base + 2];
    ulong count = queue_meta[meta_base + 3];
    for (ulong logical = 0; logical < count; ++logical) {
        ulong physical = (head + logical) % max(capacity, 1ul);
        ulong record_base = (offset + physical) * EVENT_WORDS;
        if (DAYS_MECHANISMS && paused_mask != 0 &&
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

inline bool drr_select_position(
    ulong node,
    device ulong *error,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    device ulong *scheduler_state,
    const device ulong *params,
    ulong paused_mask,
    thread ulong &position
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    ulong current = scheduler_state[node_base + S_CURRENT_CLASS];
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
            scheduler_first_packet_for_class(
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
            scheduler_state[node_base + S_CURRENT_CLASS] = class_index;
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
        if (!scheduler_first_packet_for_class(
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
        if (!scheduler_first_packet_for_class(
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
    scheduler_state[node_base + S_CURRENT_CLASS] = selected_class;
    position = selected_position;
    return true;
}

inline bool wrr_select_position(
    ulong node,
    device ulong *error,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    device ulong *scheduler_state,
    const device ulong *params,
    ulong paused_mask,
    thread ulong &position
) {
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    ulong current = scheduler_state[node_base + S_CURRENT_CLASS];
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
                scheduler_first_packet_for_class(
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
                scheduler_state[node_base + S_CURRENT_CLASS] = current;
                position = candidate;
                return true;
            }
            scheduler_state[class_base + SC_ACTIVE] = 0;
            current = (current + 1) % class_count;
            scheduler_state[node_base + S_CURRENT_CLASS] = current;
        }
    }
    set_semantic_error(error, 34, node);
    return false;
}

// `splitmix::mix`: SplitMix64's output function (the ECN ramp's draw, `ecn_ramp.rs`).
inline ulong splitmix64(ulong value) {
    value += 0x9e3779b97f4a7c15ul;
    value = (value ^ (value >> 30)) * 0xbf58476d1ce4e5b9ul;
    value = (value ^ (value >> 27)) * 0x94d049bb133111ebul;
    return value ^ (value >> 31);
}

inline bool switch_admission_action(
    ulong node,
    const thread ulong *packet,
    ulong taildrop_capacity,
    device ulong *error,
    const device ulong *queue_meta,
    const device ulong *scheduler_state,
    thread ulong &action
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
    // Step and ramp ECN marking require the mechanisms kernel. The plain kernel accepts
    // only TailDrop. Reject an unrecognized policy word.
    if (DAYS_MECHANISMS && policy == AQM_ECN) {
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
#if DAYS_HPCC
        uint kind = hpcc_packet_kind_u32(packet[PK_KIND]);
        if ((kind != uint(DATA_PACKET) && kind != uint(TCP_DATA_PACKET) &&
                kind != uint(ROCE_DATA_PACKET) && kind != uint(HPCC_DATA_PACKET)) ||
            post_bytes < kmin) {
#else
        ulong kind = packet[PK_KIND] & PK_KIND_MASK;
#if DAYS_SWIFT
        if ((kind != DATA_PACKET && kind != TCP_DATA_PACKET && kind != ROCE_DATA_PACKET &&
             kind != SWIFT_DATA_PACKET) ||
            post_bytes < kmin) {
#else
        if ((kind != DATA_PACKET && kind != TCP_DATA_PACKET && kind != ROCE_DATA_PACKET) ||
            post_bytes < kmin) {
#endif
#endif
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
        action = mulhi(draw, scheduler_state[record + AQM_RECORD_SPAN]) < bound ? 1 : 0;
        return true;
    }
    set_semantic_error(error, 58, node);
    return false;
}

inline bool sp_queue_insert(
    ulong node,
    const thread ulong *record,
    device ulong *error,
    const device ulong *params,
    device ulong *queue_meta,
    device ulong *queue_records,
    const device ulong *scheduler_state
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
    RECORD_QUEUE_HIGH_WATER(params, queue_meta, node, count + 1);
    return true;
}

inline bool flow_route(
    const thread ulong *packet,
    const device ulong *flows,
    thread ulong &offset,
    thread ulong &length,
    thread ulong &terminal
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

inline bool packet_egress(
    ulong node,
    const thread ulong *packet,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    thread ulong &egress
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

inline bool packet_remote_target(
    const thread ulong *packet,
    ulong egress,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    thread ulong &target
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

#if DAYS_SPRAY
inline bool pk_has_spray(ulong kind_word) {
    return (kind_word & PK_SPRAY_VALID) != 0ul;
}

inline uint pk_spray_val(ulong kind_word) {
    return (uint)((kind_word >> PK_SPRAY_SHIFT) & 0xFFFFFFFFul);
}

inline ulong pk_with_spray(ulong kind_word, uint value) {
    return (kind_word & ~(PK_SPRAY_VALID | PK_SPRAY_MASK))
        | PK_SPRAY_VALID
        | ((ulong)value << PK_SPRAY_SHIFT);
}

inline ulong spray_mix(ulong z) {
    z += 0x9e3779b97f4a7c15ul;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ul;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebul;
    return z ^ (z >> 31);
}

inline ulong spray_hash2(ulong seed, ulong tag, ulong w0, ulong w1) {
    ulong x = spray_mix(seed ^ tag);
    x = spray_mix(x ^ w0);
    return spray_mix(x ^ w1);
}

inline ulong spray_hash4(ulong seed, ulong tag, ulong w0, ulong w1, ulong w2, ulong w3) {
    ulong x = spray_mix(seed ^ tag);
    x = spray_mix(x ^ w0);
    x = spray_mix(x ^ w1);
    x = spray_mix(x ^ w2);
    return spray_mix(x ^ w3);
}

inline uint spray_candidate_count(
    ulong fabric_kind,
    uint param_a,
    uint param_b,
    uint src_sw,
    uint dst_sw
) {
    if (src_sw >= param_a || dst_sw >= param_a || param_b == 0u) {
        return 0u;
    }
    if (src_sw == dst_sw) {
        return 1u;
    }
    if (fabric_kind == 0ul) {
        if ((src_sw / param_b) == (dst_sw / param_b)) {
            return param_b;
        }
        return param_b * param_b;
    }
    return param_b;
}

inline ulong spray_cached_epoch_packed(
    ulong seed,
    ulong key,
    uint domain,
    ulong epoch,
    device ulong *row
) {
    ulong packed = row[SF_CACHE_PACKED];
    if ((packed >> 63) != 0ul && row[SF_CACHE_EPOCH] == epoch) {
        return packed;
    }
    uint offset = 0u;
    bool desc = false;
    if (domain > 1u) {
        offset = (uint)(spray_hash2(seed, SPRAY_TAG_OFFSET, key, epoch) % (ulong)domain);
        desc = (spray_hash2(seed, SPRAY_TAG_STRIDE, key, epoch) & 1ul) != 0ul;
    }
    packed = (1ul << 63) | ((ulong)(desc ? 1u : 0u) << 62) | (ulong)offset;
    row[SF_CACHE_EPOCH] = epoch;
    row[SF_CACHE_PACKED] = packed;
    return packed;
}

inline uint spray_permute_in_epoch(uint domain, uint i, uint offset, bool desc) {
    if (domain <= 1u) {
        return 0u;
    }
    if (!desc) {
        ulong sum = (ulong)offset + (ulong)i;
        return (uint)(sum >= (ulong)domain ? sum - (ulong)domain : sum);
    }
    return offset >= i ? (offset - i) : (domain - (i - offset));
}

[[gnu::noinline]] void spray_feedback_expire(device ulong *fb, uint e, ulong now) {
    device ulong *until = fb + SFB_HEADER_WORDS;
    device ulong *prev = until + e;
    device ulong *next = prev + e;
    uint cur = (uint)fb[SFB_HEAD];
    while (cur != SPRAY_NONE_EV && until[cur] <= now) {
        uint nxt = (uint)next[cur];
        until[cur] = 0ul;
        prev[cur] = (ulong)SPRAY_NONE_EV;
        next[cur] = (ulong)SPRAY_NONE_EV;
        fb[SFB_COUNT] -= 1ul;
        cur = nxt;
    }
    fb[SFB_HEAD] = (ulong)cur;
    if (cur == SPRAY_NONE_EV) {
        fb[SFB_TAIL] = (ulong)SPRAY_NONE_EV;
    } else {
        prev[cur] = (ulong)SPRAY_NONE_EV;
    }
}

[[gnu::noinline]] bool spray_record_marked_feedback(
    ulong flow,
    ulong now,
    uint ev,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong base = params[P_SPRAY_OFFSET];
    if (base == NONE || tcp_state[base + SP_MODE] != 3ul) {
        return true;
    }
    device ulong *row = tcp_state + tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (row[SF_ROUTED] == 0ul || row[SF_FB_OFF] == NONE) {
        return true;
    }
    uint e = (uint)tcp_state[base + SP_ENTROPY_COUNT];
    ulong hold_ns = tcp_state[base + SP_HOLD_NS];
    if (ev >= e || hold_ns == 0ul) {
        return false;
    }
    ulong expiry;
    if (!checked_add(now, hold_ns, expiry)) {
        return false;
    }
    device ulong *fb = tcp_state + row[SF_FB_OFF];
    spray_feedback_expire(fb, e, now);
    device ulong *until = fb + SFB_HEADER_WORDS;
    device ulong *prev = until + e;
    device ulong *next = prev + e;
    ulong old = until[ev];
    if (old != 0ul) {
        if (old >= expiry) {
            return true;
        }
        uint p = (uint)prev[ev];
        uint n = (uint)next[ev];
        if (p == SPRAY_NONE_EV) {
            fb[SFB_HEAD] = (ulong)n;
        } else {
            next[p] = (ulong)n;
        }
        if (n == SPRAY_NONE_EV) {
            fb[SFB_TAIL] = (ulong)p;
        } else {
            prev[n] = (ulong)p;
        }
        prev[ev] = (ulong)SPRAY_NONE_EV;
        next[ev] = (ulong)SPRAY_NONE_EV;
        fb[SFB_COUNT] -= 1ul;
    }
    until[ev] = expiry;
    uint tail = (uint)fb[SFB_TAIL];
    prev[ev] = (ulong)tail;
    next[ev] = (ulong)SPRAY_NONE_EV;
    if (tail == SPRAY_NONE_EV) {
        fb[SFB_HEAD] = (ulong)ev;
    } else {
        next[tail] = (ulong)ev;
    }
    fb[SFB_TAIL] = (ulong)ev;
    fb[SFB_COUNT] += 1ul;
    return true;
}

[[gnu::noinline]] ulong spray_commit_kind(
    ulong flow,
    ulong kind_word,
    ulong now,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong base = params[P_SPRAY_OFFSET];
    if (base == NONE || pk_has_spray(kind_word)) {
        return kind_word;
    }
    ulong pk = kind_word & PK_KIND_MASK;
    if (pk != DATA_PACKET && pk != TCP_DATA_PACKET && pk != ROCE_DATA_PACKET) {
        return kind_word;
    }
    device ulong *row = tcp_state + tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (row[SF_ROUTED] == 0ul) {
        return kind_word;
    }
    ulong j = row[SF_ORDINAL];
    ulong next_j;
    if (!checked_add(j, 1ul, next_j)) {
        return NONE;
    }
    ulong seed = tcp_state[base + SP_SEED];
    ulong mode = tcp_state[base + SP_MODE];
    ulong key = row[SF_KEY];
    uint src_slot = (uint)row[SF_SRC_SLOT];
    uint dst_slot = (uint)row[SF_DST_SLOT];
    uint src_sw = (uint)tcp_state[tcp_state[base + SP_HOST_SWITCH_OFF] + src_slot];
    uint dst_sw = (uint)tcp_state[tcp_state[base + SP_HOST_SWITCH_OFF] + dst_slot];
    uint m = spray_candidate_count(
        tcp_state[base + SP_FABRIC_KIND],
        (uint)tcp_state[base + SP_PARAM_A],
        (uint)tcp_state[base + SP_PARAM_B],
        src_sw,
        dst_sw
    );
    if (m == 0u) {
        return NONE;
    }
    uint choice = 0u;
    if (mode == 0ul) {
        choice = (uint)(spray_hash2(seed, SPRAY_TAG_RANDOM, key, j) % (ulong)m);
    } else if (mode == 1ul) {
        ulong epoch = j / (ulong)m;
        uint idx = (uint)(j % (ulong)m);
        ulong packed = spray_cached_epoch_packed(seed, key, m, epoch, row);
        choice = spray_permute_in_epoch(
            m, idx, (uint)(packed & 0xFFFFFFFFul), ((packed >> 62) & 1ul) != 0ul);
    } else if (mode == 2ul) {
        uint e = (uint)tcp_state[base + SP_ENTROPY_COUNT];
        ulong epoch = j / (ulong)e;
        uint idx = (uint)(j % (ulong)e);
        ulong packed = spray_cached_epoch_packed(seed, key, e, epoch, row);
        choice = spray_permute_in_epoch(
            e, idx, (uint)(packed & 0xFFFFFFFFul), ((packed >> 62) & 1ul) != 0ul);
    } else {
        uint e = (uint)tcp_state[base + SP_ENTROPY_COUNT];
        ulong sat_pct = tcp_state[base + SP_SATURATED_PCT];
        if (row[SF_FB_OFF] == NONE || e == 0u) {
            return NONE;
        }
        device ulong *fb = tcp_state + row[SF_FB_OFF];
        spray_feedback_expire(fb, e, now);
        ulong cursor = fb[SFB_CURSOR];
        ulong epoch = cursor / (ulong)e;
        uint start_i = (uint)(cursor % (ulong)e);
        ulong packed = spray_cached_epoch_packed(seed, key, e, epoch, row);
        uint offset = (uint)(packed & 0xFFFFFFFFul);
        bool desc = ((packed >> 62) & 1ul) != 0ul;
        bool saturated = fb[SFB_COUNT] * 100ul >= (ulong)e * sat_pct;
        if (saturated) {
            ulong next_cursor;
            if (!checked_add(cursor, 1ul, next_cursor)) {
                return NONE;
            }
            choice = spray_permute_in_epoch(e, start_i, offset, desc);
            fb[SFB_CURSOR] = next_cursor;
        } else {
            device ulong *until = fb + SFB_HEADER_WORDS;
            bool found = false;
            for (uint step = 0u; step < e; ++step) {
                uint idx = start_i + step;
                if (idx >= e) {
                    idx -= e;
                }
                uint ev = spray_permute_in_epoch(e, idx, offset, desc);
                if (until[ev] == 0ul) {
                    ulong next_cursor;
                    if (!checked_add(cursor, (ulong)step + 1ul, next_cursor)) {
                        return NONE;
                    }
                    choice = ev;
                    fb[SFB_CURSOR] = next_cursor;
                    found = true;
                    break;
                }
            }
            if (!found) {
                return NONE;
            }
        }
    }
    row[SF_ORDINAL] = next_j;
    return pk_with_spray(kind_word, choice);
}

[[gnu::noinline]] ulong spray_query_hop(
    uint query_kind,
    ulong arg,
    ulong flow,
    ulong kind_word,
    const device ulong *flows,
    const device ulong *links,
    const device ulong *params,
    const device ulong *tcp_state
) {
    ulong base = params[P_SPRAY_OFFSET];
    if (base == NONE || !pk_has_spray(kind_word)) {
        return SPRAY_NOT_SPRAYED;
    }
    ulong pk = kind_word & PK_KIND_MASK;
    if (pk != DATA_PACKET && pk != TCP_DATA_PACKET && pk != ROCE_DATA_PACKET) {
        return SPRAY_NOT_SPRAYED;
    }
    const device ulong *row =
        tcp_state + tcp_state[base + SP_FLOW_TABLE_OFF] + flow * SPRAY_FLOW_WORDS;
    if (row[SF_ROUTED] == 0ul) {
        return SPRAY_NOT_SPRAYED;
    }
    uint src_slot = (uint)row[SF_SRC_SLOT];
    uint dst_slot = (uint)row[SF_DST_SLOT];
    ulong fabric_kind = tcp_state[base + SP_FABRIC_KIND];
    uint param_a = (uint)tcp_state[base + SP_PARAM_A];
    uint param_b = (uint)tcp_state[base + SP_PARAM_B];
    uint src_sw = (uint)tcp_state[tcp_state[base + SP_HOST_SWITCH_OFF] + src_slot];
    uint dst_sw = (uint)tcp_state[tcp_state[base + SP_HOST_SWITCH_OFF] + dst_slot];
    uint m = spray_candidate_count(fabric_kind, param_a, param_b, src_sw, dst_sw);
    if (m == 0u) {
        return SPRAY_INVALID;
    }
    uint choice = pk_spray_val(kind_word);
    ulong mode = tcp_state[base + SP_MODE];
    uint rank = 0u;
    if (mode == 0ul || mode == 1ul) {
        if (choice >= m) {
            return SPRAY_INVALID;
        }
        rank = choice;
    } else {
        ulong seed = tcp_state[base + SP_SEED];
        ulong key = row[SF_KEY];
        if (src_sw == dst_sw) {
            rank = 0u;
        } else if (fabric_kind == 0ul) {
            uint w = param_b;
            if ((src_sw / w) == (dst_sw / w)) {
                rank = (uint)(spray_hash4(
                    seed, SPRAY_TAG_HOP, key, (ulong)choice, (ulong)src_sw, 0ul) % (ulong)w);
            } else {
                uint g = (uint)(spray_hash4(
                    seed, SPRAY_TAG_HOP, key, (ulong)choice, (ulong)src_sw, 0ul) % (ulong)w);
                uint pod_s = src_sw / w;
                uint a_src = param_a + pod_s * w + g;
                uint c = (uint)(spray_hash4(
                    seed, SPRAY_TAG_HOP, key, (ulong)choice, (ulong)a_src, 1ul) % (ulong)w);
                rank = g * w + c;
            }
        } else {
            rank = (uint)(spray_hash4(
                seed, SPRAY_TAG_HOP, key, (ulong)choice, (ulong)src_sw, 0ul) % (ulong)param_b);
        }
    }
    ulong l0 = tcp_state[tcp_state[base + SP_HOST_UPLINK_OFF] + src_slot];
    ulong down = tcp_state[tcp_state[base + SP_HOST_DOWNLINK_OFF] + dst_slot];
    ulong l1 = down;
    ulong l2 = 0ul;
    ulong l3 = 0ul;
    ulong l4 = 0ul;
    ulong l5 = 0ul;
    uint sp_len = 2u;
    if (src_sw != dst_sw) {
        if (fabric_kind == 0ul) {
            ulong w = (ulong)param_b;
            ulong k = w * 2ul;
            ulong s = (ulong)src_sw;
            ulong d = (ulong)dst_sw;
            ulong pod_s = s / w;
            ulong pod_d = d / w;
            ulong d_idx = d % w;
            ulong la = tcp_state[base + SP_LINK_A_OFF];
            ulong lb = tcp_state[base + SP_LINK_B_OFF];
            if (pod_s == pod_d) {
                ulong g = (ulong)rank;
                l1 = tcp_state[la + s * w + g];
                l2 = tcp_state[lb + (pod_s * w + g) * w + d_idx];
                l3 = down;
                sp_len = 4u;
            } else {
                ulong lc = tcp_state[base + SP_LINK_C_OFF];
                ulong ld = tcp_state[base + SP_LINK_D_OFF];
                ulong g = (ulong)rank / w;
                ulong c = (ulong)rank % w;
                l1 = tcp_state[la + s * w + g];
                l2 = tcp_state[lc + (pod_s * w + g) * w + c];
                l3 = tcp_state[ld + (g * w + c) * k + pod_d];
                l4 = tcp_state[lb + (pod_d * w + g) * w + d_idx];
                l5 = down;
                sp_len = 6u;
            }
        } else {
            ulong asws = (ulong)param_a;
            ulong psws = (ulong)param_b;
            ulong p = (ulong)rank;
            l1 = tcp_state[tcp_state[base + SP_LINK_A_OFF] + (ulong)src_sw * psws + p];
            l2 = tcp_state[tcp_state[base + SP_LINK_B_OFF] + p * asws + (ulong)dst_sw];
            l3 = down;
            sp_len = 4u;
        }
    }
    ulong terminal = flows[flow * FLOW_WORDS + 1];
    if (query_kind == 0u) {
        if (links[l0 * LINK_WORDS] == arg) return l0;
        if (links[l1 * LINK_WORDS] == arg) return l1;
        if (sp_len >= 4u) {
            if (links[l2 * LINK_WORDS] == arg) return l2;
            if (links[l3 * LINK_WORDS] == arg) return l3;
        }
        if (sp_len == 6u) {
            if (links[l4 * LINK_WORDS] == arg) return l4;
            if (links[l5 * LINK_WORDS] == arg) return l5;
        }
        return terminal == arg ? NONE : SPRAY_INVALID;
    }
    if (query_kind == 1u) {
        if (l0 == arg) return links[l1 * LINK_WORDS];
        if (sp_len == 2u) {
            return l1 == arg ? terminal : SPRAY_INVALID;
        }
        if (l1 == arg) return links[l2 * LINK_WORDS];
        if (l2 == arg) return links[l3 * LINK_WORDS];
        if (sp_len == 4u) {
            return l3 == arg ? terminal : SPRAY_INVALID;
        }
        if (l3 == arg) return links[l4 * LINK_WORDS];
        if (l4 == arg) return links[l5 * LINK_WORDS];
        return l5 == arg ? terminal : SPRAY_INVALID;
    }
    if (links[l1 * LINK_WORDS] == arg) return l0;
    if (sp_len == 2u) {
        return terminal == arg ? l1 : NONE;
    }
    if (links[l2 * LINK_WORDS] == arg) return l1;
    if (links[l3 * LINK_WORDS] == arg) return l2;
    if (sp_len == 4u) {
        return terminal == arg ? l3 : NONE;
    }
    if (links[l4 * LINK_WORDS] == arg) return l3;
    if (links[l5 * LINK_WORDS] == arg) return l4;
    return terminal == arg ? l5 : NONE;
}
#endif

// The mechanisms kernel also routes RoCE data (kind 7) on the forward path.
inline bool flow_route_mechanisms(
    const thread ulong *packet,
    const device ulong *flows,
    thread ulong &offset,
    thread ulong &length,
    thread ulong &terminal
) {
    ulong flow_base = packet[PK_FLOW] * FLOW_WORDS;
#if DAYS_HPCC
    uint kind = hpcc_packet_kind_u32(packet[PK_KIND]);
    if (kind == uint(DATA_PACKET) || kind == uint(TCP_DATA_PACKET) ||
        kind == uint(ROCE_DATA_PACKET) || kind == uint(HPCC_DATA_PACKET)) {
#else
    ulong kind = packet[PK_KIND] & PK_KIND_MASK;
#if DAYS_SWIFT
    if (kind == DATA_PACKET || kind == TCP_DATA_PACKET || kind == ROCE_DATA_PACKET ||
        kind == SWIFT_DATA_PACKET) {
#else
    if (kind == DATA_PACKET || kind == TCP_DATA_PACKET || kind == ROCE_DATA_PACKET) {
#endif
#endif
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

inline bool packet_egress_mechanisms(
    ulong node,
    const thread ulong *packet,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
#if DAYS_SPRAY
    const device ulong *params,
    const device ulong *tcp_state,
#endif
    thread ulong &egress
) {
#if DAYS_SPRAY
    ulong sp = spray_query_hop(
        0u, node, packet[PK_FLOW], packet[PK_KIND], flows, links, params, tcp_state);
    if (sp != SPRAY_NOT_SPRAYED) {
        if (sp == SPRAY_INVALID) {
            return false;
        }
        egress = sp;
        return true;
    }
#endif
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

inline bool packet_remote_target_mechanisms(
    const thread ulong *packet,
    ulong egress,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
#if DAYS_SPRAY
    const device ulong *params,
    const device ulong *tcp_state,
#endif
    thread ulong &target
) {
#if DAYS_SPRAY
    ulong sp = spray_query_hop(
        1u, egress, packet[PK_FLOW], packet[PK_KIND], flows, links, params, tcp_state);
    if (sp != SPRAY_NOT_SPRAYED) {
        if (sp == SPRAY_INVALID) {
            return false;
        }
        target = sp;
        return true;
    }
#endif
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

inline void packet_clear(thread ulong *packet) {
    for (uint word = 0; word < EVENT_WORDS; ++word) {
        packet[word] = 0;
    }
}

inline bool allocate_tcp_payload(
    ulong node,
    device ulong *node_state,
    const device ulong *params,
    thread ulong &payload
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

inline void tcp_record_copy(const thread ulong *packet, device ulong *target) {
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
inline ulong tcp_ledger_slot(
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
inline ulong tcp_ledger_lower_bound(
    ulong offset,
    ulong capacity,
    ulong head,
    ulong count,
    ulong sequence,
    const device ulong *tcp_state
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

inline bool tcp_ledger_find(
    ulong flow,
    ulong sequence,
    const device ulong *params,
    const device ulong *tcp_state,
    thread ulong &record
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + flow * TCP_LEDGER_META_WORDS;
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

inline bool tcp_ledger_insert(
    ulong flow,
    const thread ulong *packet,
    device ulong *error,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + flow * TCP_LEDGER_META_WORDS;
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
            // Replacing a segment leaves the head, count and peak unchanged.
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
        // Append in sequence order without shifting records.
        target = tcp_ledger_slot(offset, capacity, head, count);
    } else if (insertion == 0) {
        // Move the head back one slot to insert at the front.
        ulong retreated = (head == 0 ? capacity : head) - 1;
        tcp_state[meta + TCP_LEDGER_META_HEAD] = retreated;
        target = offset + retreated * TCP_LEDGER_RECORD_WORDS;
    } else {
        // An interior insertion shifts records within the live ring.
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
    // Only an insertion can raise the ledger's occupancy peak.
    ulong grown = count + 1;
    tcp_state[meta + 2] = grown;
    if (grown > tcp_state[meta + TCP_LEDGER_META_HIGH_WATER]) {
        tcp_state[meta + TCP_LEDGER_META_HIGH_WATER] = grown;
    }
    return true;
}

inline bool tcp_ledger_acknowledge(
    ulong flow,
    ulong acknowledgment,
    device ulong *error,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong meta = params[P_TCP_LEDGER_META_OFFSET] + flow * TCP_LEDGER_META_WORDS;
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
                // A partial cumulative ACK changes the head record's key in place.
                tcp_state[first + 1] -= acknowledged;
                tcp_state[first + 2] = acknowledgment;
            } else {
                keep += 1;
            }
        }
    }
    // Advance the head past the acknowledged prefix without copying the remaining records.
    ulong span = capacity == 0 ? 1 : capacity;
    ulong advanced = head + keep;
    if (advanced >= span) {
        advanced -= span;
    }
    tcp_state[meta + TCP_LEDGER_META_HEAD] = advanced;
    tcp_state[meta + 2] = count - keep;
    return true;
}

inline bool tcp_receive_range(
    ulong flow,
    ulong start,
    ulong end,
    device ulong *error,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong row = params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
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

inline bool tcp_enqueue_attempt(
    ulong node,
    ulong flow,
    ulong sequence,
    ulong size_bytes,
    ulong now_ns,
    bool retransmission,
    const thread ulong *parent,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *tcp_state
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
#if DAYS_SPRAY
    if (DAYS_MECHANISMS) {
        ulong sk = spray_commit_kind(packet[PK_FLOW], packet[PK_KIND], parent[E_TIME], params, tcp_state);
        if (sk == NONE) {
            set_semantic_error(error, 44, node);
            return false;
        }
        packet[PK_KIND] = sk;
    }
#endif
    if (
        !tcp_ledger_insert(flow, packet, error, params, tcp_state) ||
        !source_queue_insert(node, packet, error, params, queue_meta, queue_records) ||
        !record_sourced(node, packet, error, params, summary, observation_meta, observed)
    ) {
        return false;
    }
    ulong generator = flow * GENERATOR_WORDS;
    generators[generator + G_TCP_LAST_ATTEMPT] = payload;
    if (!retransmission) {
        if (
            generators[generator + G_PACKETS] == NONE ||
            generators[generator + G_BYTES] > NONE - size_bytes
        ) {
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

[[gnu::noinline]]
inline bool prepare_tcp_attempts(
    ulong node,
    ulong flow,
    const thread ulong *parent,
    bool retransmit,
    ulong retransmit_sequence,
    bool fill_window,
    bool preserve_scheduled_send,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *tcp_state
) {
    ulong generator = flow * GENERATOR_WORDS;
    if (retransmit && retransmit_sequence < generators[generator + G_TCP_TOTAL]) {
        ulong record;
        if (!tcp_ledger_find(flow, retransmit_sequence, params, tcp_state, record)) {
            set_semantic_error(error, 47, node);
            return false;
        }
        ulong size = tcp_state[record + 1];
        if (!tcp_enqueue_attempt(
            node,
            flow,
            retransmit_sequence,
            size,
            parent[E_TIME],
            true,
            parent,
            error,
            params,
            node_state,
            generators,
            queue_meta,
            queue_records,
            summary,
            observation_meta,
            observed,
            tcp_state
        )) {
            return false;
        }
    }

    if (fill_window) {
        while (true) {
            ulong control[12];
            for (uint word = 0; word < 12; ++word) {
                control[word] = generators[generator + G_CONTROL + word];
            }
            ulong cwnd = controller_cwnd_bytes(control);
            ulong flight = generators[generator + G_TCP_FLIGHT];
            ulong allowance = cwnd > flight ? cwnd - flight : 0;
            ulong sequence = generators[generator + G_TCP_NEXT];
            ulong total = generators[generator + G_TCP_TOTAL];
            if (allowance == 0 || sequence >= total) {
                break;
            }
            // CUBIC keeps fractional credit until the next segment or tail fits.
            ulong segment = min(generators[generator + G_TCP_MSS], total - sequence);
            if (segment > allowance && generators[generator + G_CONTROL + CTL_KIND] != 0) {
                break;
            }
            ulong size = min(segment, allowance);
            if (size == 0 || sequence > NONE - size || flight > NONE - size) {
                set_semantic_error(error, 48, node);
                return false;
            }
            generators[generator + G_TCP_NEXT] = sequence + size;
            generators[generator + G_TCP_FLIGHT] = flight + size;
            if (!tcp_enqueue_attempt(
                node,
                flow,
                sequence,
                size,
                parent[E_TIME],
                false,
                parent,
                error,
                params,
                node_state,
                generators,
                queue_meta,
                queue_records,
                summary,
                observation_meta,
                observed,
                tcp_state
            )) {
                return false;
            }
            // A recovery duplicate or partial ACK permits one fresh segment.
            if (generators[generator + G_CONTROL + CTL_PHASE] == TCP_FAST_RECOVERY) {
                break;
            }
        }
    }

    generators[generator + G_OUTSTANDING] = generators[generator + G_TCP_FLIGHT];
    generators[generator + G_UNACKNOWLEDGED] = generators[generator + G_TCP_FLIGHT];
    if (!preserve_scheduled_send) {
        generators[generator + G_STATUS] =
            generators[generator + G_TCP_HIGHEST_ACK] >= generators[generator + G_TCP_TOTAL]
                ? 2
                : 1;
    }

    bool install_timer =
        !preserve_scheduled_send &&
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
        generators[generator + G_TCP_TIMER_ATTEMPT] =
            generators[generator + G_TCP_LAST_ATTEMPT];
        generators[generator + G_TCP_TIMER_SEQUENCE] =
            generators[generator + G_TCP_HIGHEST_ACK];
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
            node,
            parent,
            node,
            RETRANSMISSION_TIMEOUT,
            deadline,
            timer_packet,
            error,
            params,
            node_state,
            fel_meta,
            fel_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            tcp_state
        )) {
            return false;
        }
    }

    ulong node_base = node * NODE_WORDS;
    if (
        queue_meta[node * QUEUE_META_WORDS + 3] != 0 &&
        node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0
    ) {
        ulong ready[EVENT_WORDS];
        if (!queue_front(node, queue_meta, queue_records, ready)) {
            set_semantic_error(error, 51, node);
            return false;
        }
        node_state[node_base + N_READY_PENDING] = 1;
        return emit_child(
            node,
            parent,
            node,
            TX_READY,
            parent[E_TIME],
            ready,
            error,
            params,
            node_state,
            fel_meta,
            fel_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            tcp_state
        );
    }
    return true;
}

// DCQCN reaction and notification points follow `DcqcnController` and the Scalar handlers.
// The controller schedules no timer events. Apply rate changes strictly before the supplied
// bound and advance alpha when it is read. A deadline of NONE never fires. Q63 alpha updates
// use the high half of a 64-by-64-bit product.

// floor(a * b / 2^63) for a, b <= 2^63.
inline ulong dcqcn_mul_shr63(ulong a, ulong b) {
    return (mulhi(a, b) << 1) | ((a * b) >> 63);
}

inline ulong dcqcn_increase_due(const device ulong *row) {
    return (row[G_DCQCN_STATE] & DCQCN_INCREASE_ARMED_BIT) != 0 ? row[G_DCQCN_NEXT_INCREASE] : NONE;
}

inline ulong dcqcn_decrease_due(const device ulong *row) {
    return (row[G_DCQCN_STATE] & DCQCN_DECREASE_PENDING_BIT) != 0 ? row[G_DCQCN_NEXT_DECREASE] : NONE;
}

// `DcqcnController::due_ns`.
inline ulong dcqcn_due(const device ulong *row) {
    return min(dcqcn_increase_due(row), dcqcn_decrease_due(row));
}

// `alpha_through`: every alpha tick with time <= `time`.
inline void dcqcn_alpha_through(device ulong *row, ulong time) {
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
    row[G_DCQCN_NEXT_ALPHA] = mulhi(ticks, interval) != 0 || span > NONE - next ? NONE : next + span;
}

// `decrease_check` at an instant where a decrease is pending.
inline void dcqcn_decrease_check(device ulong *row, ulong time) {
    row[G_DCQCN_NEXT_DECREASE] = saturating_add_u64(time, row[G_DCQCN_DECREASE_INTERVAL]);
    ulong state = row[G_DCQCN_STATE];
    ulong current = row[G_DCQCN_CURRENT_RATE];
    if ((row[G_DCQCN_STEPS_CLAMP] & DCQCN_CLAMP_BIT) != 0 || (state & DCQCN_STAGE_MASK) != 0) {
        row[G_DCQCN_TARGET_RATE] = current;
    }
    ulong alpha = row[G_DCQCN_ALPHA];
    // R - ceil(R * alpha / 2^64) = floor(R * (1 - alpha / 2)).
    ulong reduction = mulhi(current, alpha) + ((current * alpha) != 0 ? 1ul : 0ul);
    row[G_DCQCN_CURRENT_RATE] = max(current - reduction, row[G_DCQCN_MIN_RATE]);
    row[G_DCQCN_STATE] = (state & ~(DCQCN_STAGE_MASK | DCQCN_DECREASE_PENDING_BIT)) |
        DCQCN_INCREASE_ARMED_BIT;
    row[G_DCQCN_NEXT_INCREASE] = saturating_add_u64(time, row[G_DCQCN_INCREASE_INTERVAL]);
}

// `increase_fire`.
inline void dcqcn_increase_fire(device ulong *row, ulong time) {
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
inline void dcqcn_materialize(device ulong *row, ulong bound) {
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
inline ulong dcqcn_first_decrease_at_or_after(const device ulong *row, ulong time) {
    ulong anchor = row[G_DCQCN_NEXT_DECREASE];
    if (anchor >= time || anchor == NONE) {
        return anchor;
    }
    ulong interval = row[G_DCQCN_DECREASE_INTERVAL];
    ulong span = time - anchor;
    ulong steps = span / interval + (span % interval != 0 ? 1ul : 0ul);
    ulong offset = steps * interval;
    return mulhi(steps, interval) != 0 || offset > NONE - anchor ? NONE : anchor + offset;
}

// `DcqcnController::on_feedback`: a CNP, or an ACK or NACK carrying the ECN echo, at `now`.
inline void dcqcn_on_feedback(device ulong *row, ulong now) {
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
inline void dcqcn_settle(device ulong *row, ulong bound) {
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
inline void dcqcn_materialize_if_due(device ulong *row, bool frozen, ulong bound) {
    if (!frozen && dcqcn_due(row) < bound) {
        dcqcn_materialize(row, bound);
    }
}

// Predict the pending tick without accruing credit. DCQCN uses a unit denominator.
inline ulong dcqcn_tick_status(const device ulong *row, ulong size) {
    ulong tick_low, tick_high, cost_low, cost_high, credit_low, credit_high;
    u128_from_mul_u64(row[G_RATE_NUMERATOR], row[G_RATE_INTERVAL], tick_low, tick_high);
    u128_from_mul_u64(size, 8ul * DCQCN_SCALE, cost_low, cost_high);
    bool scheduled = u128_add(
            row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
            credit_low, credit_high) &&
        u128_at_least(credit_low, credit_high, cost_low, cost_high);
    return scheduled ? 0 : 1;
}

// Pace at the controller's current rate. Apply changes due through the tick before
// reading the rate, then freeze the controller if the flow finishes or stops.
[[gnu::noinline]]
inline bool dcqcn_pacing_timer(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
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
#if DAYS_SPRAY
    if (DAYS_MECHANISMS) {
        ulong sk = spray_commit_kind(sourced_packet[PK_FLOW], sourced_packet[PK_KIND], event[E_TIME], params, tcp_state);
        if (sk == NONE) {
            set_semantic_error(error, 62, node);
            return false;
        }
        sourced_packet[PK_KIND] = sk;
    }
#endif
    if (!source_queue_insert(node, sourced_packet, error, params, queue_meta, queue_records) ||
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

// A finished or stopped flow has a frozen controller and ignores CNPs.
[[gnu::noinline]]
inline bool dcqcn_cnp_arrival(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *generators,
    const device ulong *flows,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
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
[[gnu::noinline]]
inline bool dcqcn_data_arrival(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    device ulong *receiver = tcp_state + params[P_TCP_RECEIVER_OFFSET] +
        event[PK_FLOW] * TCP_RECEIVER_WORDS;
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
#if DAYS_SPRAY
    cnp[PK_KIND] |= event[PK_KIND] & (PK_SPRAY_VALID | PK_SPRAY_MASK);
#endif
    cnp[PK_META_0] = event[PK_ID];
    if (!source_queue_insert(node, cnp, error, params, queue_meta, queue_records) ||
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

// PFC uses threshold crossings for XOFF and XON. The upstream LP updates its pause
// bitsets on frame arrival. Only the downstream LP updates the ingress records it monitors.
// Both read the same immutable flow priorities.

// The LP's PFC queue row, or NONE when the image or this queue carries no PFC state.
inline ulong pfc_queue_row(
    ulong node,
    const device ulong *params,
    const device ulong *scheduler_state
) {
#if DAYS_CREDIT
    return NONE;
#else
    ulong region = params[P_PFC_OFFSET];
    return region == NONE ? NONE : scheduler_state[region + node];
#endif
}

#if DAYS_CREDIT
// Scalar `CreditEgressState::packet_units` / `CreditIngressState::packet_units`:
// `size_bytes.div_ceil(unit_bytes)`, or 0 when `size_bytes == 0`.
inline ulong credit_packet_units(ulong size_bytes, ulong unit_bytes) {
    if (size_bytes == 0 || unit_bytes == 0) {
        return 0;
    }
    return (size_bytes - 1) / unit_bytes + 1;
}

// Return NONE if the image or this LP has no credit row.
inline ulong credit_queue_row(
    ulong node,
    const device ulong *params,
    const device ulong *scheduler_state
) {
    ulong region = params[P_PFC_OFFSET];
    return region == NONE || (region & CREDIT_REGION_FLAG) == 0
        ? NONE : scheduler_state[(region & CREDIT_REGION_OFFSET_MASK) + node];
}

// A tick blocked by insufficient credits marks the pair in the host's link-wide bitset.
inline void credit_mark_parked(
    ulong credit_row,
    ulong flow,
    const device ulong *params,
    device ulong *scheduler_state
) {
    ulong region = params[P_PFC_OFFSET] & CREDIT_REGION_OFFSET_MASK;
    ulong slot = scheduler_state[region + params[P_NODE_COUNT] + flow];
    ulong pairs = scheduler_state[credit_row + CR_TAIL_COUNT];
    ulong bitset = credit_row + CREDIT_ROW_HEADER_WORDS + pairs;
    scheduler_state[bitset + slot / 64] |= 1ul << (slot % 64);
}

// Find the switch's ingress tracker for this link, or return NONE.
[[gnu::noinline]] ulong credit_ingress_for_link(
    ulong credit_row,
    ulong link,
    const device ulong *scheduler_state
) {
    ulong count = scheduler_state[credit_row + CR_TAIL_COUNT];
    ulong base = credit_row + CREDIT_ROW_HEADER_WORDS;
    for (ulong index = 0; index < count; ++index) {
        ulong ingress = base + index * CREDIT_INGRESS_WORDS;
        if (scheduler_state[ingress + CI_LINK] == link) {
            return ingress;
        }
    }
    return NONE;
}

// Preview the scheduler's next packet without advancing it. Return the logical queue
// position, NONE for an empty or credit-blocked queue, or a CREDIT_ERR_* code for
// malformed scheduler state.
[[gnu::noinline]] ulong credit_next_eligible_position(
    ulong node,
    ulong credit_row,
    ulong scheduler_kind,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    const device ulong *scheduler_state
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong count = queue_meta[meta_base + 3];
    if (count == 0) {
        return NONE;
    }
    if (scheduler_state[credit_row + CR_HAS_EGRESS] == 0) {
        return 0;
    }
    ulong available = scheduler_state[credit_row + CR_AVAILABLE_CREDITS];
    if (scheduler_kind != NONE && available == 0) {
        return NONE;
    }
    ulong unit_bytes = scheduler_state[credit_row + CR_UNIT_BYTES];
    ulong offset = queue_meta[meta_base];
    ulong capacity = max(queue_meta[meta_base + 1], 1ul);
    ulong head = queue_meta[meta_base + 2];
    if (scheduler_kind == NONE || scheduler_kind == SCHED_FIFO || scheduler_kind == SCHED_SP) {
        ulong size = queue_records[(offset + head) * EVENT_WORDS + PK_SIZE];
        return available >= credit_packet_units(size, unit_bytes) ? 0 : NONE;
    }
    // Unified single-pass non-mutating peek for DRR and WRR (`paused_mask == 0`).
    ulong node_base = node * SCHEDULER_NODE_WORDS;
    ulong class_count = scheduler_state[node_base + S_CLASS_COUNT];
    ulong class_offset = scheduler_state[node_base + S_CLASS_OFFSET];
    ulong current = scheduler_state[node_base + S_CURRENT_CLASS];
    bool is_drr = scheduler_kind == SCHED_DRR;
    if (!is_drr && scheduler_kind != SCHED_WRR) {
        return CREDIT_ERR_SCHED;
    }
    if (class_count == 0 || current >= class_count) {
        return is_drr ? CREDIT_ERR_DRR : CREDIT_ERR_WRR;
    }
    ulong primary_pos = NONE;
    ulong primary_size = 0;
    ulong fallback_pos = NONE;
    ulong fallback_size = 0;
    ulong minimum_rounds = NONE;
    for (ulong step = 0; step < class_count; ++step) {
        ulong class_index = is_drr ? step : (current + step) % class_count;
        ulong class_base = class_offset + class_index * SCHEDULER_CLASS_WORDS;
        ulong value = scheduler_state[class_base + SC_VALUE];
        ulong active = scheduler_state[class_base + SC_ACTIVE];
        if (!is_drr && (value == 0 || active > value)) {
            return CREDIT_ERR_WRR;
        }
        ulong candidate = NONE;
        ulong size = 0;
        for (ulong logical = 0; logical < count; ++logical) {
            ulong record_base = (offset + (head + logical) % capacity) * EVENT_WORDS;
            if (queue_records[record_base + PK_FLOW] % class_count == class_index) {
                candidate = logical;
                size = queue_records[record_base + PK_SIZE];
                break;
            }
        }
        if (candidate == NONE) {
            continue;
        }
        if (is_drr) {
            if (class_index >= current && primary_pos == NONE &&
                active > 0 && size <= active) {
                primary_pos = candidate;
                primary_size = size;
            }
            if (value == 0) {
                return CREDIT_ERR_DRR;
            }
            ulong rounds = 1;
            if (size > active) {
                ulong needed = size - active;
                rounds = (needed - 1) / value + 1;
            }
            if (fallback_pos == NONE || rounds < minimum_rounds) {
                fallback_pos = candidate;
                fallback_size = size;
                minimum_rounds = rounds;
            }
        } else {
            if (primary_pos == NONE && active < value) {
                primary_pos = candidate;
                primary_size = size;
            }
            if (fallback_pos == NONE) {
                fallback_pos = candidate;
                fallback_size = size;
            }
        }
    }
    ulong winner_pos = primary_pos != NONE ? primary_pos : fallback_pos;
    ulong winner_size = primary_pos != NONE ? primary_size : fallback_size;
    if (winner_pos == NONE) {
        return is_drr ? CREDIT_ERR_DRR : CREDIT_ERR_WRR;
    }
    return available >= credit_packet_units(winner_size, unit_bytes) ? winner_pos : NONE;
}
#endif


// Scalar `PfcQueueState::is_paused`: some controller still asserts pause for the priority.
inline bool pfc_priority_paused(
    ulong row,
    ulong priority,
    const device ulong *scheduler_state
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

inline ulong pfc_paused_mask(ulong row, const device ulong *scheduler_state) {
    ulong mask = 0;
    for (ulong priority = 0; priority < 8; ++priority) {
        if (pfc_priority_paused(row, priority, scheduler_state)) {
            mask |= 1ul << priority;
        }
    }
    return mask;
}

// Logical position of the first queued packet whose priority is not paused, or NONE.
inline ulong pfc_first_eligible(
    ulong node,
    ulong paused_mask,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    const device ulong *params,
    const device ulong *scheduler_state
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

inline void pfc_copy_queue_record(
    ulong node,
    ulong logical,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    thread ulong *record
) {
    ulong meta_base = node * QUEUE_META_WORDS;
    ulong physical = (queue_meta[meta_base + 2] + logical) % max(queue_meta[meta_base + 1], 1ul);
    copy_device_to_thread(queue_records, queue_meta[meta_base] + physical, record);
}

// Scalar `packet_incoming_link_at`: the route hop that delivers the packet to this LP.
inline ulong packet_incoming_link(
    ulong node,
    const thread ulong *packet,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links
#if DAYS_SPRAY
    ,
    const device ulong *params,
    const device ulong *tcp_state
#endif
) {
#if DAYS_SPRAY
    ulong sp = spray_query_hop(
        2u, node, packet[PK_FLOW], packet[PK_KIND], flows, links, params, tcp_state);
    if (sp != SPRAY_NOT_SPRAYED) {
        return sp == SPRAY_INVALID ? NONE : sp;
    }
#endif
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
inline ulong pfc_enabled_ingress(
    ulong row,
    ulong link,
    ulong priority,
    const device ulong *scheduler_state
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

#if DAYS_CREDIT
// Send a 64-byte PAUSE, RESUME or credit return on the ingress link's reverse control
// lane. Use its configured delay and the issuing LP's next origin sequence.
static_assert(
    PI_LINK == CI_LINK && PI_TARGET == CI_TARGET && PI_DELAY == CI_DELAY &&
    PFC_FRAME_BYTES == CREDIT_RETURN_FRAME_BYTES,
    "emit_pfc_frame shares the reverse-control header layout between PFC and credit"
);
#endif
// `emit_pfc_frame`: a 64-byte control payload whose identity is the emitting LP's next origin
// sequence, delivered on the ingress monitor's reverse control lane after its exact delay.
inline bool emit_pfc_frame(
    ulong node,
    const thread ulong *parent,
    ulong ingress,
    ulong flow,
    ulong priority,
    ulong pause,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    const device ulong *scheduler_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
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
#if DAYS_CREDIT
    frame[PK_KIND] = CREDIT_RETURN_PACKET;
    frame[PK_META_0] = scheduler_state[ingress + CI_LINK];
    frame[PK_META_1] = priority; // The shared reverse lane carries the returned unit count here.
#else
    frame[PK_KIND] = PFC_PACKET;
    frame[PK_META_0] = scheduler_state[ingress + PI_LINK];
    frame[PK_META_1] = priority;
    frame[PK_META_2] = pause;
#endif
    return emit_child(
        node, parent, scheduler_state[ingress + PI_TARGET], REMOTE_ARRIVAL, time, frame, error,
        params, node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state,
        stream_records, tcp_state);
}

#if DAYS_HPCC
// Exact 128-bit by 64-bit restoring division: (n_lo, n_hi) / d for d != 0.
inline void u128_div_u64(
    ulong n_lo,
    ulong n_hi,
    ulong d,
    thread ulong &q_lo,
    thread ulong &q_hi
) {
    q_hi = n_hi / d;
    ulong rem = n_hi % d;
    q_lo = 0;
    #pragma clang loop unroll(disable)
    for (int bit = 63; bit >= 0; --bit) {
        bool carry = (rem >> 63) != 0;
        rem = (rem << 1) | ((n_lo >> uint(bit)) & 1ul);
        if (carry || rem >= d) {
            rem -= d;
            q_lo |= 1ul << uint(bit);
        }
    }
}

// Exact 128-bit by 128-bit restoring division: (n_lo, n_hi) / (d_lo, d_hi) for d != 0.
inline void u128_div_rem(
    ulong n_lo,
    ulong n_hi,
    ulong d_lo,
    ulong d_hi,
    thread ulong &q_lo,
    thread ulong &q_hi,
    thread ulong &r_lo,
    thread ulong &r_hi
) {
    if (n_hi == 0 && d_hi == 0) {
        q_lo = n_lo / d_lo;
        q_hi = 0;
        r_lo = n_lo % d_lo;
        r_hi = 0;
        return;
    }
    q_lo = 0;
    q_hi = 0;
    r_lo = 0;
    r_hi = 0;
    #pragma clang loop unroll(disable)
    for (int bit = 127; bit >= 0; --bit) {
        ulong n_bit = bit >= 64
            ? ((n_hi >> uint(bit - 64)) & 1ul)
            : ((n_lo >> uint(bit)) & 1ul);
        bool carry = (r_hi >> 63) != 0;
        r_hi = (r_hi << 1) | (r_lo >> 63);
        r_lo = (r_lo << 1) | n_bit;
        if (carry || u128_at_least(r_lo, r_hi, d_lo, d_hi)) {
            u128_sub(r_lo, r_hi, d_lo, d_hi, r_lo, r_hi);
            if (bit >= 64) {
                q_hi |= 1ul << uint(bit - 64);
            } else {
                q_lo |= 1ul << uint(bit);
            }
        }
    }
}

inline ulong hpcc_hash(ulong payload) {
    ulong x = payload * HPCC_HASH_MUL;
    return x ^ (x >> 32);
}

inline ulong hpcc_clamp_window_u128(
    ulong w_min,
    ulong w_max,
    ulong cand_lo,
    ulong cand_hi
) {
    if (cand_hi == 0 && cand_lo <= w_min) {
        return w_min;
    }
    if (cand_hi != 0 || cand_lo >= w_max) {
        return w_max;
    }
    return cand_lo;
}

inline ulong hpcc_rate_from_window(
    ulong min_rate,
    ulong max_rate,
    ulong base_rtt,
    ulong window_bytes
) {
    if (base_rtt == 0) {
        return max_rate;
    }
    ulong p_lo, p_hi, q_lo, q_hi;
    u128_from_mul_u64(window_bytes, HPCC_BITS_PER_BYTE_NS, p_lo, p_hi);
    u128_div_u64(p_lo, p_hi, base_rtt, q_lo, q_hi);
    if (q_hi == 0 && q_lo <= min_rate) {
        return min_rate;
    }
    if (q_hi != 0 || q_lo >= max_rate) {
        return max_rate;
    }
    return q_lo;
}

inline ulong hpcc_mul_div_floor_q32(
    ulong bytes,
    ulong denom_a,
    ulong denom_b,
    thread bool &ok
) {
    if (denom_a == 0 || denom_b == 0) {
        ok = false;
        return 0;
    }
    ulong d_lo, d_hi, p_lo, p_hi, q_lo, q_hi, r_lo, r_hi;
    u128_from_mul_u64(denom_a, denom_b, d_lo, d_hi);
    u128_from_mul_u64(bytes, HPCC_BITS_PER_BYTE_NS, p_lo, p_hi);
    u128_div_rem(p_lo, p_hi, d_lo, d_hi, q_lo, q_hi, r_lo, r_hi);
    if (q_hi != 0 || q_lo >= HPCC_Q32_ONE) {
        ok = false;
        return 0;
    }
    ulong frac = 0;
    #pragma clang loop unroll(disable)
    for (uint bit = 0; bit < 32; ++bit) {
        bool carry = (r_hi >> 63) != 0;
        r_hi = (r_hi << 1) | (r_lo >> 63);
        r_lo = r_lo << 1;
        frac <<= 1;
        if (carry || u128_at_least(r_lo, r_hi, d_lo, d_hi)) {
            u128_sub(r_lo, r_hi, d_lo, d_hi, r_lo, r_hi);
            frac |= 1ul;
        }
    }
    ok = true;
    return (q_lo << 32) | frac;
}

inline ulong hpcc_link_util_q32(
    ulong base_rtt,
    ulong prev_q,
    ulong prev_ts,
    ulong prev_tx,
    ulong curr_q,
    ulong curr_ts,
    ulong curr_tx,
    ulong rate_bps,
    thread bool &ok
) {
    if (curr_ts <= prev_ts || curr_tx < prev_tx) {
        ok = false;
        return 0;
    }
    ulong dt = curr_ts - prev_ts;
    ulong dtx = curr_tx - prev_tx;
    ulong q_min = curr_q < prev_q ? curr_q : prev_q;
    ulong sum = 0;
    #pragma clang loop unroll(disable)
    for (uint term = 0; term < 2; ++term) {
        bool term_ok = false;
        ulong value = hpcc_mul_div_floor_q32(
            term == 0 ? q_min : dtx, rate_bps, term == 0 ? base_rtt : dt, term_ok);
        ulong next_sum;
        if (!term_ok || !checked_add(sum, value, next_sum)) {
            ok = false;
            return 0;
        }
        sum = next_sum;
    }
    ok = true;
    return sum;
}

inline ulong hpcc_ewma_q32(ulong base_rtt, ulong prev_u, ulong u_max, ulong dt) {
    if (base_rtt == 0) {
        return u_max;
    }
    ulong tau = dt < base_rtt ? dt : base_rtt;
    ulong keep = base_rtt - tau;
    ulong a_lo, a_hi, b_lo, b_hi, sum_lo, sum_hi, q_lo, q_hi;
    u128_from_mul_u64(keep, prev_u, a_lo, a_hi);
    u128_from_mul_u64(tau, u_max, b_lo, b_hi);
    u128_add(a_lo, a_hi, b_lo, b_hi, sum_lo, sum_hi);
    u128_div_u64(sum_lo, sum_hi, base_rtt, q_lo, q_hi);
    return q_lo;
}

inline void hpcc_compute_wind(
    const device ulong *row,
    ulong wc,
    ulong inc_stage,
    ulong u_next,
    thread ulong &w_out,
    thread ulong &stage_out
) {
    ulong ai_bytes = row[G_HPCC_AI_BYTES];
    ulong w_min = row[G_HPCC_WINDOW_MIN];
    ulong w_max = row[G_HPCC_WINDOW_MAX];
    ulong packed = row[G_HPCC_TARGET_MAX_STAGE];
    ulong target_ppm = packed & 0xfffffffful;
    ulong max_stage = packed >> 32;
    ulong eta = (target_ppm << 32) / HPCC_PPM_SCALE;
    if (u_next >= eta || inc_stage >= max_stage) {
        if (u_next == 0) {
            w_out = w_max;
            stage_out = 0;
            return;
        }
        ulong p_lo, p_hi, s_lo, s_hi, c_lo, c_hi;
        u128_from_mul_u64(wc, eta, p_lo, p_hi);
        u128_div_u64(p_lo, p_hi, u_next, s_lo, s_hi);
        if (!u128_add(s_lo, s_hi, ai_bytes, 0, c_lo, c_hi)) {
            w_out = w_max;
        } else {
            w_out = hpcc_clamp_window_u128(w_min, w_max, c_lo, c_hi);
        }
        stage_out = 0;
    } else {
        ulong c_lo, c_hi;
        u128_add(wc, 0, ai_bytes, 0, c_lo, c_hi);
        w_out = hpcc_clamp_window_u128(w_min, w_max, c_lo, c_hi);
        stage_out = inc_stage + 1;
    }
}

inline ulong hpcc_lp_row(ulong node, const device ulong *params) {
    ulong base = params[P_HPCC_OFFSET];
    return base == NONE ? NONE : base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
}

inline ulong hpcc_live_int_find(
    ulong node,
    ulong payload,
    const device ulong *params,
    const device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    if (base == NONE || payload == NONE) {
        return NONE;
    }
    ulong row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
    ulong cap = tcp_state[row + HPCC_LP_LIVE_CAP];
    if (cap == 0) {
        return NONE;
    }
    ulong table = tcp_state[row + HPCC_LP_LIVE_OFFSET];
    ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
    ulong mask = cap - 1;
    ulong slot = hpcc_hash(payload) & mask;
    for (ulong probe = 0; probe < cap; ++probe) {
        ulong key = tcp_state[table + slot * entry_words];
        if (key == payload) {
            return slot;
        }
        if (key == NONE) {
            return NONE;
        }
        slot = (slot + 1) & mask;
    }
    return NONE;
}

inline void hpcc_live_int_delete_at(
    ulong node,
    ulong slot,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    ulong row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
    ulong table = tcp_state[row + HPCC_LP_LIVE_OFFSET];
    ulong cap = tcp_state[row + HPCC_LP_LIVE_CAP];
    ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
    ulong mask = cap - 1;
    ulong hole = slot;
    ulong cur = (slot + 1) & mask;
    while (true) {
        ulong cur_off = table + cur * entry_words;
        ulong key = tcp_state[cur_off];
        if (key == NONE) {
            break;
        }
        ulong home = hpcc_hash(key) & mask;
        if (((hole - home) & mask) < ((cur - home) & mask)) {
            ulong hole_off = table + hole * entry_words;
            ulong hops = tcp_state[cur_off + 1];
            ulong words = 2 + hops * 3;
            for (ulong w = 0; w < words; ++w) {
                tcp_state[hole_off + w] = tcp_state[cur_off + w];
            }
            hole = cur;
        }
        cur = (cur + 1) & mask;
    }
    tcp_state[table + hole * entry_words] = NONE;
    tcp_state[row + HPCC_LP_LIVE_COUNT] -= 1;
}

inline bool hpcc_live_int_insert_words(
    ulong node,
    ulong payload,
    ulong hop_count,
    ulong src_hops_offset,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    if (base == NONE || payload == NONE) {
        return false;
    }
    ulong max_hops = tcp_state[base + HPCC_HDR_MAX_HOPS];
    ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
    if (hop_count == 0 || hop_count > max_hops) {
        return false;
    }
    ulong row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
    ulong table = tcp_state[row + HPCC_LP_LIVE_OFFSET];
    ulong cap = tcp_state[row + HPCC_LP_LIVE_CAP];
    ulong count = tcp_state[row + HPCC_LP_LIVE_COUNT];
    if (cap == 0 || count + 1 >= cap) {
        return false;
    }
    ulong mask = cap - 1;
    ulong slot = hpcc_hash(payload) & mask;
    for (ulong probe = 0; probe < cap; ++probe) {
        ulong dst = table + slot * entry_words;
        ulong key = tcp_state[dst];
        if (key == NONE) {
            tcp_state[dst] = payload;
            tcp_state[dst + 1] = hop_count;
            ulong words = hop_count * 3;
            for (ulong w = 0; w < words; ++w) {
                tcp_state[dst + 2 + w] = tcp_state[src_hops_offset + w];
            }
            tcp_state[row + HPCC_LP_LIVE_COUNT] = count + 1;
            return true;
        }
        if (key == payload) {
            return false;
        }
        slot = (slot + 1) & mask;
    }
    return false;
}

inline bool hpcc_outbound_push(
    ulong node,
    ulong target,
    ulong payload,
    ulong existing_slot,
    bool append_hop,
    ulong qlen_bytes,
    ulong now_ns,
    ulong tx_before,
    const device ulong *params,
    device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    ulong max_hops = tcp_state[base + HPCC_HDR_MAX_HOPS];
    ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
    ulong out_entry_words = tcp_state[base + HPCC_HDR_OUTBOUND_ENTRY_WORDS];
    ulong row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
    ulong out_offset = tcp_state[row + HPCC_LP_OUT_OFFSET];
    ulong out_cap = tcp_state[row + HPCC_LP_OUT_CAP];
    ulong out_count = tcp_state[row + HPCC_LP_OUT_COUNT];
    if (out_count >= out_cap) {
        return false;
    }
    ulong prev_hops = 0;
    ulong prev_off = 0;
    if (existing_slot != NONE) {
        prev_off = tcp_state[row + HPCC_LP_LIVE_OFFSET] + existing_slot * entry_words;
        prev_hops = tcp_state[prev_off + 1];
    }
    ulong new_hops = prev_hops + (append_hop ? 1ul : 0ul);
    if (new_hops == 0 || new_hops > max_hops) {
        return false;
    }
    ulong dst = out_offset + out_count * out_entry_words;
    tcp_state[dst] = target;
    tcp_state[dst + 1] = payload;
    tcp_state[dst + 2] = new_hops;
    ulong copy_words = prev_hops * 3;
    for (ulong w = 0; w < copy_words; ++w) {
        tcp_state[dst + 3 + w] = tcp_state[prev_off + 2 + w];
    }
    if (append_hop) {
        ulong h = dst + 3 + copy_words;
        tcp_state[h] = qlen_bytes;
        tcp_state[h + 1] = now_ns;
        tcp_state[h + 2] = tx_before;
    }
    tcp_state[row + HPCC_LP_OUT_COUNT] = out_count + 1;
    return true;
}

inline bool hpcc_on_ack(
    ulong node,
    ulong flow,
    device ulong *row,
    ulong live_slot,
    ulong ack_seq,
    ulong snd_nxt,
    const device ulong *params,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
    ulong lp_row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
    ulong live_off = tcp_state[lp_row + HPCC_LP_LIVE_OFFSET] + live_slot * entry_words;
    ulong hops = tcp_state[live_off + 1];
    ulong flow_base = flow * FLOW_WORDS;
    ulong route_off = flows[flow_base + 2];
    ulong route_len = flows[flow_base + 3];
    if (hops == 0 || route_len < 2 || hops != route_len - 1) {
        return false;
    }
    for (ulong i = 0; i < hops; ++i) {
        ulong link_id = routes[route_off + 1 + i];
        if (link_id >= params[P_LINK_COUNT] || links[link_id * LINK_WORDS + 2] == 0) {
            return false;
        }
    }
    ulong hist_dir = tcp_state[base + HPCC_HDR_HIST_DIR];
    ulong hist_off = tcp_state[hist_dir + flow];
    if (hist_off == NONE) {
        return false;
    }
    ulong hist_cap = tcp_state[hist_off + HPCC_HIST_CAP];
    ulong hist_len = tcp_state[hist_off + HPCC_HIST_LEN];
    if (hist_cap != hops) {
        return false;
    }
    if (hist_len == 0 || hist_len != hops) {
        for (ulong i = 0; i < hops; ++i) {
            ulong h_dst = hist_off + HPCC_HIST_HEADER_WORDS + i * HPCC_HIST_ENTRY_WORDS;
            ulong l_src = live_off + 2 + i * 3;
            tcp_state[h_dst] = routes[route_off + 1 + i];
            tcp_state[h_dst + 1] = tcp_state[l_src];
            tcp_state[h_dst + 2] = tcp_state[l_src + 1];
            tcp_state[h_dst + 3] = tcp_state[l_src + 2];
        }
        tcp_state[hist_off + HPCC_HIST_LEN] = hops;
        if (hist_len == 0 && ack_seq > row[G_HPCC_LAST_UPDATE_SEQ] &&
            snd_nxt > row[G_HPCC_LAST_UPDATE_SEQ]) {
            row[G_HPCC_LAST_UPDATE_SEQ] = snd_nxt;
        }
        return true;
    }
    // Pass 1: staleness check without mutating history.
    for (ulong i = 0; i < hops; ++i) {
        ulong h_off = hist_off + HPCC_HIST_HEADER_WORDS + i * HPCC_HIST_ENTRY_WORDS;
        ulong l_off = live_off + 2 + i * 3;
        ulong prev_link = tcp_state[h_off];
        ulong curr_link = routes[route_off + 1 + i];
        if (prev_link == curr_link &&
            (tcp_state[l_off + 1] < tcp_state[h_off + 2] ||
             tcp_state[l_off + 2] < tcp_state[h_off + 3])) {
            return true;
        }
    }
    // Pass 2: compute peak utilization and detect overflow before mutating history.
    ulong base_rtt = row[G_HPCC_BASE_RTT];
    bool has_peak = false;
    ulong peak_u = 0;
    ulong peak_dt = 0;
    for (ulong i = 0; i < hops; ++i) {
        ulong h_off = hist_off + HPCC_HIST_HEADER_WORDS + i * HPCC_HIST_ENTRY_WORDS;
        ulong l_off = live_off + 2 + i * 3;
        ulong prev_link = tcp_state[h_off];
        ulong curr_link = routes[route_off + 1 + i];
        ulong prev_ts = tcp_state[h_off + 2];
        ulong curr_ts = tcp_state[l_off + 1];
        if (prev_link == curr_link && curr_ts != prev_ts) {
            bool ok = false;
            ulong rate_bps = links[curr_link * LINK_WORDS + 2];
            ulong u = hpcc_link_util_q32(
                base_rtt,
                tcp_state[h_off + 1],
                prev_ts,
                tcp_state[h_off + 3],
                tcp_state[l_off],
                curr_ts,
                tcp_state[l_off + 2],
                rate_bps,
                ok);
            if (!ok) {
                return false;
            }
            ulong dt = curr_ts - prev_ts;
            if (!has_peak || u > peak_u) {
                has_peak = true;
                peak_u = u;
                peak_dt = dt;
            }
        }
    }
    // Pass 3: update history entries in place.
    for (ulong i = 0; i < hops; ++i) {
        ulong h_off = hist_off + HPCC_HIST_HEADER_WORDS + i * HPCC_HIST_ENTRY_WORDS;
        ulong l_off = live_off + 2 + i * 3;
        ulong prev_link = tcp_state[h_off];
        ulong curr_link = routes[route_off + 1 + i];
        ulong prev_ts = tcp_state[h_off + 2];
        ulong curr_ts = tcp_state[l_off + 1];
        if (prev_link != curr_link || curr_ts != prev_ts) {
            tcp_state[h_off] = curr_link;
            tcp_state[h_off + 1] = tcp_state[l_off];
            tcp_state[h_off + 2] = curr_ts;
            tcp_state[h_off + 3] = tcp_state[l_off + 2];
        }
    }
    if (!has_peak) {
        return true;
    }
    ulong u_next = hpcc_ewma_q32(base_rtt, row[G_HPCC_SMOOTHED_U], peak_u, peak_dt);
    ulong w_new = 0;
    ulong stage_proposed = 0;
    hpcc_compute_wind(row, row[G_HPCC_REF_WINDOW], row[G_HPCC_INC_STAGE], u_next, w_new,
        stage_proposed);
    ulong r_new = hpcc_rate_from_window(
        row[G_HPCC_MIN_RATE], row[G_HPCC_MAX_RATE], base_rtt, w_new);
    bool full_update = ack_seq > row[G_HPCC_LAST_UPDATE_SEQ];
    row[G_HPCC_WINDOW] = w_new;
    row[G_HPCC_CURRENT_RATE] = r_new;
    row[G_HPCC_SMOOTHED_U] = u_next;
    if (full_update) {
        row[G_HPCC_REF_WINDOW] = w_new;
        if (snd_nxt > row[G_HPCC_LAST_UPDATE_SEQ]) {
            row[G_HPCC_LAST_UPDATE_SEQ] = snd_nxt;
        }
        row[G_HPCC_INC_STAGE] = stage_proposed;
    }
    return true;
}

inline bool hpcc_switch_int_drop(
    ulong node,
    ulong egress,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    const device ulong *flows,
    const device ulong *routes,
    device ulong *tcp_state
) {
    uint pkt_kind = hpcc_packet_kind_u32(event[PK_KIND]);
    if (pkt_kind != uint(HPCC_DATA_PACKET) && pkt_kind != uint(HPCC_ACK_PACKET) &&
        pkt_kind != uint(HPCC_NACK_PACKET)) {
        return true;
    }
    if (pkt_kind == uint(HPCC_DATA_PACKET)) {
        ulong flow_base = event[PK_FLOW] * FLOW_WORDS;
        bool is_first = flows[flow_base + 3] >= 2 && routes[flows[flow_base + 2] + 1] == egress;
        if (is_first) {
            return true;
        }
    }
    ulong slot = hpcc_live_int_find(node, event[PK_ID], params, tcp_state);
    if (slot == NONE) {
        set_semantic_error(error, 89, node);
        return false;
    }
    hpcc_live_int_delete_at(node, slot, params, tcp_state);
    return true;
}

inline bool hpcc_int_dequeue(
    ulong role,
    ulong node,
    ulong egress,
    ulong target,
    const thread ulong *selected,
    ulong waiting_after_dequeue,
    ulong now_ns,
    device ulong *error,
    const device ulong *params,
    const device ulong *flows,
    const device ulong *routes,
    device ulong *tcp_state
) {
    uint pkt_kind = hpcc_packet_kind_u32(selected[PK_KIND]);
    bool is_data = pkt_kind == uint(HPCC_DATA_PACKET);
    bool is_fb = pkt_kind == uint(HPCC_ACK_PACKET) || pkt_kind == uint(HPCC_NACK_PACKET);
    bool need_transfer = false;
    bool need_lookup = false;
    bool append_hop = false;
    ulong tx_before = 0;
    if (role == HOST) {
        if (!is_fb) {
            return true;
        }
        need_transfer = true;
        need_lookup = true;
    } else {
        ulong lp_row = hpcc_lp_row(node, params);
        if (lp_row == NONE || (tcp_state[lp_row + HPCC_LP_FLAGS] & HPCC_LP_FLAG_HAS_STATE) == 0) {
            if (is_data || is_fb) {
                set_semantic_error(error, 89, node);
                return false;
            }
            return true;
        }
        bool stamps = (tcp_state[lp_row + HPCC_LP_FLAGS] & HPCC_LP_FLAG_STAMPS) != 0;
        tx_before = tcp_state[lp_row + HPCC_LP_TX_BYTES];
        if (is_data) {
            ulong next_tx;
            if (!stamps || !checked_add(tx_before, selected[PK_SIZE], next_tx)) {
                set_semantic_error(error, 89, node);
                return false;
            }
            tcp_state[lp_row + HPCC_LP_TX_BYTES] = next_tx;
            ulong flow_base = selected[PK_FLOW] * FLOW_WORDS;
            bool is_first = flows[flow_base + 3] >= 2 &&
                routes[flows[flow_base + 2] + 1] == egress;
            need_transfer = true;
            need_lookup = !is_first;
            append_hop = true;
        } else {
            if (stamps) {
                ulong next_tx;
                if (!checked_add(tx_before, selected[PK_SIZE], next_tx)) {
                    set_semantic_error(error, 89, node);
                    return false;
                }
                tcp_state[lp_row + HPCC_LP_TX_BYTES] = next_tx;
            }
            if (is_fb) {
                need_transfer = true;
                need_lookup = true;
            }
        }
    }
    if (!need_transfer) {
        return true;
    }
    ulong slot = NONE;
    if (need_lookup) {
        slot = hpcc_live_int_find(node, selected[PK_ID], params, tcp_state);
        if (slot == NONE) {
            set_semantic_error(error, 89, node);
            return false;
        }
    }
    if (!hpcc_outbound_push(
            node, target, selected[PK_ID], slot, append_hop, waiting_after_dequeue, now_ns,
            tx_before, params, tcp_state)) {
        set_semantic_error(error, 89, node);
        return false;
    }
    if (slot != NONE) {
        hpcc_live_int_delete_at(node, slot, params, tcp_state);
    }
    return true;
}

inline bool hpcc_exchange_merge_node(
    ulong target,
    device ulong *error,
    const device ulong *params,
    const device ulong *inbound_meta,
    const device ulong *inbound_producers,
    device ulong *tcp_state
) {
    ulong base = params[P_HPCC_OFFSET];
    if (base == NONE) {
        return true;
    }
    ulong lp_row = base + HPCC_HEADER_WORDS + target * HPCC_LP_WORDS;
    if ((tcp_state[lp_row + HPCC_LP_FLAGS] & HPCC_LP_FLAG_HAS_STATE) == 0) {
        return true;
    }
    ulong out_entry_words = tcp_state[base + HPCC_HDR_OUTBOUND_ENTRY_WORDS];
    ulong inbound_base = target * INBOUND_META_WORDS;
    ulong edge_start = inbound_meta[inbound_base];
    ulong edge_count = inbound_meta[inbound_base + 1];
    for (ulong edge = edge_start; edge < edge_start + edge_count; ++edge) {
        ulong producer = inbound_producers[edge];
        ulong prod_row = base + HPCC_HEADER_WORDS + producer * HPCC_LP_WORDS;
        ulong out_count = tcp_state[prod_row + HPCC_LP_OUT_COUNT];
        ulong out_offset = tcp_state[prod_row + HPCC_LP_OUT_OFFSET];
        for (ulong i = 0; i < out_count; ++i) {
            ulong src = out_offset + i * out_entry_words;
            if (tcp_state[src] == target) {
                if (!hpcc_live_int_insert_words(
                        target, tcp_state[src + 1], tcp_state[src + 2], src + 3, params,
                        tcp_state)) {
                    set_semantic_error(error, 90, target);
                    return false;
                }
            }
        }
    }
    return true;
}
#endif

// RoCE queue pairs follow the sender and Go-back-N receiver rules in `executor/src/roce.rs`.
// The source LP owns the generator row. The target LP owns the receiver record.
// ACKs and NACKs carry the ECN echo back to the sender.

// The zero-byte pacing token, the payload of every pacing tick and timeout of the queue pair.
inline void roce_token_packet(const device ulong *row, ulong flow, thread ulong *packet) {
    packet_clear(packet);
    packet[PK_ID] = row[G_PAYLOAD];
    packet[PK_FLOW] = flow;
#if DAYS_HPCC
    packet[PK_KIND] = row[G_KIND] == GENERATOR_KIND_HPCC
        ? HPCC_PACING_TIMER_PACKET : ROCE_PACING_TIMER_PACKET;
#else
    packet[PK_KIND] = ROCE_PACING_TIMER_PACKET;
#endif
}

// `roce::packet_size`: `min(mtu, total - psn)`.
inline ulong roce_packet_size(const device ulong *row, ulong psn) {
    ulong remaining = row[G_RATE_TOTAL] - psn;
    return row[G_RATE_PACKET_SIZE] < remaining ? row[G_RATE_PACKET_SIZE] : remaining;
}

// Callers skip this check for a zero window. Otherwise the window binds when
// `next_psn - snd_una >= w`. A variable window uses `max(1, floor(window * R_C / R_max))`.
inline bool roce_window_bound(const device ulong *row) {
#if DAYS_HPCC
    if (row[G_KIND] == GENERATOR_KIND_HPCC) {
        return row[G_ROCE_NEXT_PSN] - row[G_ROCE_SND_UNA] >= row[G_HPCC_WINDOW];
    }
#endif
    ulong window = row[G_ROCE_WINDOW];
    if (row[G_ROCE_VARIABLE_WINDOW] != 0) {
        window = mul_div_u64(window, row[G_DCQCN_CURRENT_RATE], max(row[G_DCQCN_MAX_RATE], 1ul));
        window = max(window, 1ul);
    }
    return row[G_ROCE_NEXT_PSN] - row[G_ROCE_SND_UNA] >= window;
}

#if DAYS_HPCC
// `hpcc::turn_has_come`: the time of a full frame at the present rate has passed since the last
// frame. G_RATE_FIRST is the time of the last frame, or the start of a flow that has sent nothing.
inline bool hpcc_turn_has_come(const device ulong *row, ulong now) {
    ulong last = row[G_RATE_FIRST];
    if (row[G_BYTES] == 0) {
        return last <= now;
    }
    ulong frame_low, frame_high, passed_low, passed_high;
    u128_from_mul_u64(
        row[G_RATE_PACKET_SIZE] + row[G_HPCC_INT_WIRE], HPCC_BITS_PER_BYTE_NS, frame_low, frame_high);
    u128_from_mul_u64(
        row[G_HPCC_CURRENT_RATE], now > last ? now - last : 0, passed_low, passed_high);
    return u128_at_least(passed_low, passed_high, frame_low, frame_high);
}

// `hpcc::ready`: whether a tick at `now` sends a frame.
inline bool hpcc_ready(const device ulong *row, ulong now) {
    return row[G_ROCE_NEXT_PSN] < row[G_RATE_TOTAL] && !roce_window_bound(row) &&
        hpcc_turn_has_come(row, now);
}

// `hpcc::next_tick_ns`: when the turn comes, but at most one base RTT ahead. False on overflow.
inline bool hpcc_next_tick(const device ulong *row, ulong now, thread ulong &time) {
    time = now;
    if (hpcc_turn_has_come(row, now)) {
        return true;
    }
    ulong look;
    if (!checked_add(now, row[G_HPCC_BASE_RTT], look)) {
        return false;
    }
    ulong turn = row[G_RATE_FIRST];
    if (row[G_BYTES] == 0) {
        time = min(turn, look);
        return true;
    }
    ulong rate = row[G_HPCC_CURRENT_RATE];
    ulong units_low, units_high, frame_low, frame_high;
    u128_from_mul_u64(
        row[G_RATE_PACKET_SIZE] + row[G_HPCC_INT_WIRE], HPCC_BITS_PER_BYTE_NS, units_low, units_high);
    if (!u128_add(units_low, units_high, rate - 1, 0, units_low, units_high)) {
        return false;
    }
    u128_div_u64(units_low, units_high, rate, frame_low, frame_high);
    if (frame_high != 0 || !checked_add(turn, frame_low, turn)) {
        return false;
    }
    time = min(turn, look);
    return true;
}

// `hpcc::restart_pacer`: set the next tick after a tick, a reply, a timeout or a release of the
// link. A scheduled tick stays. False on overflow.
inline bool hpcc_restart(device ulong *row, ulong now, ulong stop, thread bool &emit_tick) {
    emit_tick = false;
    if (row[G_ROCE_PACER_ARMED] != 0) {
        return true;
    }
    row[G_ROCE_WINDOW_PARKED] = 0;
    if (row[G_ROCE_NEXT_PSN] >= row[G_RATE_TOTAL]) {
        row[G_STATUS] = 1;
        return true;
    }
    if (row[G_STATUS] == 3) {
        return true;
    }
    row[G_STATUS] = 1;
    if (roce_window_bound(row)) {
        row[G_ROCE_WINDOW_PARKED] = 1;
        return true;
    }
    ulong time;
    if (!hpcc_next_tick(row, now, time)) {
        return false;
    }
    row[G_DEPARTURE] = time;
    if (time > stop) {
        row[G_STATUS] = 3;
        return true;
    }
    row[G_ROCE_PACER_ARMED] = 1;
    emit_tick = true;
    return true;
}
#endif

// `settle_roce_sender`: the status (`roce::settled_status`) and the outstanding-byte mirrors.
inline void roce_settle(device ulong *row, ulong parked_status) {
    ulong total = row[G_RATE_TOTAL];
    ulong status = parked_status;
    if (row[G_ROCE_SND_UNA] >= total) {
        status = 2;
    } else if (row[G_ROCE_PACER_ARMED] != 0) {
        // `roce::armed_status`: Scheduled when one more tick of credit covers the next packet and
        // the window, if any, is open.
        status = 1;
#if DAYS_HPCC
        if (row[G_KIND] == GENERATOR_KIND_HPCC) {
            status = hpcc_ready(row, row[G_DEPARTURE]) ? 0 : 1;
        } else
#endif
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

// For feedback during a window park, use the pacing floor in G_DEPARTURE. At or before
// the floor, stay parked while the window binds unless a variable-window rate change is
// due by the floor. Otherwise rearm at the floor. Feedback strictly after the floor
// restarts pacing at `now` on a new grid.
// Other restarts use the next grid point strictly after `now`. Emit a tick through the
// stop time, stop the pacer beyond it and return false on time overflow.
inline bool roce_restart(
    device ulong *row,
    ulong now,
    ulong stop,
    bool feedback,
    thread bool &emit_tick
) {
#if DAYS_HPCC
    if (row[G_KIND] == GENERATOR_KIND_HPCC) {
        return hpcc_restart(row, now, stop, emit_tick);
    }
#endif
    emit_tick = false;
    // Only feedback at or before the pacing floor can preserve a window park.
    bool window_parked = row[G_ROCE_WINDOW_PARKED] != 0;
    row[G_ROCE_WINDOW_PARKED] = 0;
    ulong total = row[G_RATE_TOTAL];
    if (row[G_ROCE_PACER_ARMED] != 0 || row[G_ROCE_NEXT_PSN] >= total ||
        row[G_ROCE_SND_UNA] >= total) {
        return true;
    }
    if (feedback && window_parked) {
        ulong park_floor = row[G_DEPARTURE];
        if (now <= park_floor) {
            if (row[G_ROCE_WINDOW] != 0 && roce_window_bound(row) &&
                !(row[G_ROCE_VARIABLE_WINDOW] != 0 && dcqcn_due(row) <= park_floor)) {
                row[G_ROCE_WINDOW_PARKED] = 1;
                return true;
            }
            if (park_floor <= stop) {
                row[G_ROCE_PACER_ARMED] = 1;
                emit_tick = true;
            } else {
                row[G_STATUS] = 3;
            }
            return true;
        }
    }
    ulong first = row[G_RATE_FIRST];
    ulong interval = row[G_RATE_INTERVAL];
    ulong time = first;
    if (feedback && window_parked) {
        // Anchor the new grid at the feedback time.
        row[G_RATE_FIRST] = now;
        time = now;
    } else if (now >= first) {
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
        emit_tick = true;
    } else {
        row[G_STATUS] = 3;
    }
    return true;
}

// Emit only timers installed by this transition, in Scalar order. The row stores
// their deadlines separately, so every timestamp including ULONG_MAX is valid.
inline bool roce_emit_timers(
    ulong node,
    const thread ulong *event,
    const device ulong *row,
    ulong flow,
    bool emit_tick,
    bool emit_timeout,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong token[EVENT_WORDS];
    roce_token_packet(row, flow, token);
    if (emit_tick && !emit_child(
            node, event, node, PACING_TIMER, row[G_DEPARTURE], token, error, params, node_state,
            fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state)) {
        return false;
    }
    return !emit_timeout || emit_child(
        node, event, node, RETRANSMISSION_TIMEOUT, row[G_ROCE_RTO_DEADLINE], token, error, params,
        node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
        tcp_state);
}

#if DAYS_SELECTIVE
// Selective-recovery RoCE helpers and transitions (R25, UE 1.0.2 RUD).
inline ulong sel_total_packets(ulong mtu, ulong total) {
    return (total - 1ul) / mtu + 1ul;
}

inline ulong sel_size_of_ord(ulong mtu, ulong total, ulong ord) {
    ulong rem = total - ord * mtu;
    return mtu < rem ? mtu : rem;
}

inline ulong sel_frontier_bytes(ulong mtu, ulong total, ulong ord) {
    ulong total_pkts = sel_total_packets(mtu, total);
    return ord >= total_pkts ? total : ord * mtu;
}

inline ulong sel_ord_of_frontier(ulong mtu, ulong total, ulong psn) {
    return psn == total ? sel_total_packets(mtu, total) : psn / mtu;
}

inline ulong sel_sack_anchor(ulong cack_ord, ulong trigger_ord) {
    ulong floor_ord = trigger_ord > 63ul ? trigger_ord - 63ul : 0ul;
    return cack_ord > floor_ord ? cack_ord : floor_ord;
}

inline ulong sel_ctz64(ulong x) {
    return x == 0ul ? 64ul : (ulong)ctz(x);
}

inline ulong sel_cto64(ulong x) {
    return sel_ctz64(~x);
}

inline ulong sel_popcount64(ulong x) {
    return (ulong)popcount(x);
}

inline bool sel_ring_test(const device ulong *words, ulong count, ulong ord) {
    ulong w = (ord >> 6) % count;
    ulong b = ord & 63ul;
    return ((words[w] >> b) & 1ul) != 0ul;
}

inline void sel_ring_set(device ulong *words, ulong count, ulong ord) {
    ulong w = (ord >> 6) % count;
    ulong b = ord & 63ul;
    words[w] |= (1ul << b);
}

inline bool sel_ring_clear(device ulong *words, ulong count, ulong ord) {
    ulong w = (ord >> 6) % count;
    ulong b = ord & 63ul;
    ulong mask = 1ul << b;
    bool was_set = (words[w] & mask) != 0ul;
    words[w] &= ~mask;
    return was_set;
}

inline ulong sel_ring_clear_range(device ulong *words, ulong count, ulong from_ord, ulong to_ord) {
    if (to_ord <= from_ord || count == 0ul) {
        return 0ul;
    }
    ulong ring_bits = count * 64ul;
    ulong span = to_ord - from_ord;
    if (span >= ring_bits) {
        ulong cleared = 0ul;
        for (ulong i = 0ul; i < count; ++i) {
            cleared += sel_popcount64(words[i]);
            words[i] = 0ul;
        }
        return cleared;
    }
    ulong cleared = 0ul;
    ulong cur = from_ord;
    while (cur < to_ord) {
        ulong bit = cur & 63ul;
        ulong rem = to_ord - cur;
        ulong in_word = 64ul - bit;
        ulong take = in_word < rem ? in_word : rem;
        ulong mask = take == 64ul ? ~0ul : (((1ul << take) - 1ul) << bit);
        ulong w = (cur >> 6) % count;
        cleared += sel_popcount64(words[w] & mask);
        words[w] &= ~mask;
        cur += take;
    }
    return cleared;
}

inline ulong sel_ring_close_prefix(device ulong *words, ulong count, ulong base_ord, ulong limit_ord) {
    if (count == 0ul) {
        return base_ord;
    }
    ulong cur = base_ord;
    while (cur < limit_ord) {
        ulong bit = cur & 63ul;
        ulong w = (cur >> 6) % count;
        ulong shifted = words[w] >> bit;
        ulong avail = limit_ord - cur;
        ulong in_word = 64ul - bit;
        ulong cap = avail < in_word ? avail : in_word;
        ulong run = sel_cto64(shifted);
        ulong adv = run < cap ? run : cap;
        if (adv == 0ul) {
            break;
        }
        ulong mask = adv == 64ul ? ~0ul : (((1ul << adv) - 1ul) << bit);
        words[w] &= ~mask;
        cur += adv;
        if (adv < in_word) {
            break;
        }
    }
    return cur;
}

inline ulong sel_ring_extract_sack(
    const device ulong *words, ulong count, ulong sack_base_ord, ulong limit_ord
) {
    if (count == 0ul || sack_base_ord >= limit_ord) {
        return 0ul;
    }
    ulong avail = limit_ord - sack_base_ord;
    ulong take = avail < 64ul ? avail : 64ul;
    ulong bit = sack_base_ord & 63ul;
    ulong w0 = (sack_base_ord >> 6) % count;
    ulong lo = words[w0] >> bit;
    ulong in_first = 64ul - bit;
    ulong hi = 0ul;
    if (bit != 0ul && take > in_first) {
        ulong w1 = (w0 + 1ul == count) ? 0ul : w0 + 1ul;
        hi = words[w1] << (64ul - bit);
    }
    ulong combined = lo | hi;
    return take == 64ul ? combined : (combined & ((1ul << take) - 1ul));
}

inline void sel_ring_or_sack(
    device ulong *acked,
    device ulong *repairs,
    ulong count,
    thread ulong &repair_count,
    ulong sack_base_ord,
    ulong sack_bitmap,
    ulong una_ord,
    ulong high_ord
) {
    if (count == 0ul || sack_bitmap == 0ul || high_ord <= una_ord || sack_base_ord >= high_ord) {
        return;
    }
    ulong skip_lo = sack_base_ord < una_ord ? una_ord - sack_base_ord : 0ul;
    if (skip_lo >= 64ul) {
        return;
    }
    ulong start = sack_base_ord + skip_lo;
    ulong shifted = sack_bitmap >> skip_lo;
    ulong avail = high_ord - start;
    ulong clipped = avail >= 64ul ? shifted : (shifted & ((1ul << avail) - 1ul));
    if (clipped == 0ul) {
        return;
    }
    ulong bit = start & 63ul;
    ulong w0 = (start >> 6) % count;
    ulong lo_mask = clipped << bit;
    acked[w0] |= lo_mask;
    ulong c0 = sel_popcount64(repairs[w0] & lo_mask);
    repairs[w0] &= ~lo_mask;
    repair_count -= c0;
    if (bit > 0ul) {
        ulong hi_mask = clipped >> (64ul - bit);
        if (hi_mask != 0ul) {
            ulong w1 = (w0 + 1ul == count) ? 0ul : w0 + 1ul;
            acked[w1] |= hi_mask;
            ulong c1 = sel_popcount64(repairs[w1] & hi_mask);
            repairs[w1] &= ~hi_mask;
            repair_count -= c1;
        }
    }
}

inline ulong sel_ring_find_first_set(
    const device ulong *words, ulong count, ulong start_ord, ulong limit_ord
) {
    if (count == 0ul || start_ord >= limit_ord) {
        return NONE;
    }
    ulong cur = start_ord;
    while (cur < limit_ord) {
        ulong bit = cur & 63ul;
        ulong rem = limit_ord - cur;
        ulong in_word = 64ul - bit;
        ulong take = in_word < rem ? in_word : rem;
        ulong w = (cur >> 6) % count;
        ulong shifted = words[w] >> bit;
        ulong masked = take == 64ul ? shifted : (shifted & ((1ul << take) - 1ul));
        if (masked != 0ul) {
            return cur + sel_ctz64(masked);
        }
        cur += take;
    }
    return NONE;
}

inline ulong sel_ring_fill_unacked(
    const device ulong *acked, device ulong *repairs, ulong count, ulong una_ord, ulong high_ord
) {
    for (ulong i = 0ul; i < count; ++i) {
        repairs[i] = 0ul;
    }
    if (count == 0ul || high_ord <= una_ord) {
        return 0ul;
    }
    ulong total = 0ul;
    ulong cur = una_ord;
    while (cur < high_ord) {
        ulong bit = cur & 63ul;
        ulong rem = high_ord - cur;
        ulong in_word = 64ul - bit;
        ulong take = in_word < rem ? in_word : rem;
        ulong mask = take == 64ul ? ~0ul : (((1ul << take) - 1ul) << bit);
        ulong w = (cur >> 6) % count;
        ulong bits = mask & ~acked[w];
        repairs[w] |= bits;
        total += sel_popcount64(bits);
        cur += take;
    }
    return total;
}

inline ulong roce_selective_tx_offset(
    ulong flow, const device ulong *params, const device ulong *tcp_state
) {
    if (params[P_TCP_RECEIVER_OFFSET] == NONE || flow >= params[P_FLOW_COUNT]) {
        return NONE;
    }
    const device ulong *r = tcp_state + params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
    return r[0] == ROCE_SELECTIVE_RECEIVER_MARKER ? r[2] : NONE;
}

inline bool roce_selective_is_complete(const device ulong *row, const device ulong *tx) {
    return tx[STX_UNA_ORD] >= sel_total_packets(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL]);
}

inline bool roce_selective_has_work(const device ulong *row, const device ulong *tx) {
    return (tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) == 0ul &&
        !roce_selective_is_complete(row, tx) &&
        (tx[STX_REPAIR_COUNT] > 0ul ||
            tx[STX_HIGH_ORD] < sel_total_packets(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL]));
}

inline ulong roce_selective_next_ordinal(const device ulong *row, const device ulong *tx) {
    if ((tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) != 0ul || roce_selective_is_complete(row, tx)) {
        return NONE;
    }
    if (tx[STX_REPAIR_COUNT] > 0ul) {
        ulong words = tx[STX_WORDS];
        const device ulong *repairs = tx + STX_ACKED + words;
        ulong start = tx[STX_REPAIR_CURSOR] < tx[STX_UNA_ORD]
            ? tx[STX_UNA_ORD] : tx[STX_REPAIR_CURSOR];
        ulong found = sel_ring_find_first_set(repairs, words, start, tx[STX_HIGH_ORD]);
        if (found != NONE) {
            return found;
        }
        return sel_ring_find_first_set(repairs, words, tx[STX_UNA_ORD], tx[STX_HIGH_ORD]);
    }
    ulong total_pkts = sel_total_packets(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL]);
    return tx[STX_HIGH_ORD] < total_pkts ? tx[STX_HIGH_ORD] : NONE;
}

inline bool roce_selective_window_bound(const device ulong *row, const device ulong *tx) {
    ulong total_pkts = sel_total_packets(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL]);
    if (tx[STX_REPAIR_COUNT] != 0ul || tx[STX_HIGH_ORD] >= total_pkts) {
        return false;
    }
    if (tx[STX_HIGH_ORD] - tx[STX_UNA_ORD] >= tx[STX_REORDER]) {
        return true;
    }
    return row[G_ROCE_WINDOW] != 0ul && roce_window_bound(row);
}

inline void roce_selective_settle(device ulong *row, const device ulong *tx, ulong parked_status) {
    ulong status = parked_status;
    if (roce_selective_is_complete(row, tx)) {
        status = 2ul;
    } else if (row[G_ROCE_PACER_ARMED] != 0ul) {
        status = 1ul;
        ulong ord = roce_selective_next_ordinal(row, tx);
        if (ord != NONE && !roce_selective_window_bound(row, tx)) {
            ulong tick_low;
            ulong tick_high;
            u128_from_mul_u64(
                row[G_DCQCN_CURRENT_RATE], row[G_RATE_INTERVAL], tick_low, tick_high);
            ulong credit_low;
            ulong credit_high;
            ulong size = sel_size_of_ord(row[G_RATE_PACKET_SIZE], row[G_RATE_TOTAL], ord);
            ulong cost_low;
            ulong cost_high;
            u128_mul(size << 3, size >> 61, DCQCN_SCALE, 0ul, cost_low, cost_high);
            if (u128_add(row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
                    credit_low, credit_high) &&
                u128_at_least(credit_low, credit_high, cost_low, cost_high)) {
                status = 0ul;
            }
        }
    } else if ((tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) != 0ul) {
        status = 3ul;
    }
    row[G_STATUS] = status;
    ulong outstanding = row[G_BYTES] - row[G_ROCE_SND_UNA];
    row[G_OUTSTANDING] = outstanding;
    row[G_UNACKNOWLEDGED] = outstanding;
}

inline bool roce_selective_restart(
    device ulong *row,
    const device ulong *tx,
    ulong now,
    ulong stop,
    bool feedback,
    thread bool &emit_tick
) {
    emit_tick = false;
    bool window_parked = row[G_ROCE_WINDOW_PARKED] != 0ul;
    row[G_ROCE_WINDOW_PARKED] = 0ul;
    if (row[G_ROCE_PACER_ARMED] != 0ul || !roce_selective_has_work(row, tx)) {
        return true;
    }
    if (feedback && window_parked) {
        ulong park_floor = row[G_DEPARTURE];
        if (now <= park_floor) {
            if (roce_selective_window_bound(row, tx) &&
                !(row[G_ROCE_VARIABLE_WINDOW] != 0ul && dcqcn_due(row) <= park_floor)) {
                row[G_ROCE_WINDOW_PARKED] = 1ul;
                return true;
            }
            if (park_floor <= stop) {
                row[G_ROCE_PACER_ARMED] = 1ul;
                emit_tick = true;
            } else {
                row[G_STATUS] = 3ul;
            }
            return true;
        }
    }
    ulong first = row[G_RATE_FIRST];
    ulong interval = row[G_RATE_INTERVAL];
    ulong time = first;
    if (feedback && window_parked) {
        row[G_RATE_FIRST] = now;
        time = now;
    } else if (now >= first) {
        ulong ticks = (now - first) / interval;
        ulong product_low;
        ulong product_high;
        u128_from_mul_u64(ticks + 1ul, interval, product_low, product_high);
        if (ticks == NONE || product_high != 0ul || !checked_add(product_low, first, time)) {
            return false;
        }
    }
    row[G_DEPARTURE] = time;
    if (time <= stop) {
        row[G_ROCE_PACER_ARMED] = 1ul;
        emit_tick = true;
    } else {
        row[G_STATUS] = 3ul;
    }
    return true;
}

#endif

// `host_roce_pacing_timer`: one tick of credit at the controller's current rate, the packet at the
// next PSN when the credit covers it, and the next tick on the grid. A tick that finds its data
// class paused at its host (host-link PFC, tested first) sends nothing, adds no credit and parks.
[[gnu::noinline]]
inline bool roce_pacing_tick(
    ulong node,
    const thread ulong *event,
#if DAYS_HPCC
    bool is_hpcc,
#endif
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *scheduler_state,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
#if DAYS_HPCC
    ulong expected_kind = is_hpcc ? GENERATOR_KIND_HPCC : GENERATOR_KIND_ROCE;
#else
    ulong expected_kind = GENERATOR_KIND_ROCE;
#endif
    if (flow >= params[P_FLOW_COUNT] || row[G_VALID] == 0 || row[G_OWNER] != node ||
        row[G_KIND] != expected_kind || row[G_ROCE_PACER_ARMED] == 0 ||
        row[G_PAYLOAD] != event[E_PAYLOAD] || row[G_DEPARTURE] != event[E_TIME]) {
        set_semantic_error(error, 80, node);
        return false;
    }
    ulong now = event[E_TIME];
    ulong total = row[G_RATE_TOTAL];
    row[G_ROCE_PACER_ARMED] = 0;
#if DAYS_SELECTIVE
    ulong sel_tx_off = roce_selective_tx_offset(flow, params, tcp_state);
    bool is_sel = sel_tx_off != NONE;
    device ulong *sel_tx = is_sel ? (tcp_state + sel_tx_off) : tcp_state;
    bool sel_exhausted = is_sel && (sel_tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) != 0ul;
    bool frozen_now = is_sel
        ? (roce_selective_is_complete(row, sel_tx) || sel_exhausted)
        : (row[G_ROCE_SND_UNA] >= total);
    dcqcn_materialize_if_due(row, frozen_now, saturating_add_u64(now, 1));
    bool has_work_now = is_sel
        ? roce_selective_has_work(row, sel_tx)
        : (row[G_ROCE_NEXT_PSN] < total && row[G_ROCE_SND_UNA] < total);
    ulong sel_ord = is_sel ? roce_selective_next_ordinal(row, sel_tx) : NONE;
#else
#if DAYS_HPCC
    if (!is_hpcc) {
        dcqcn_materialize_if_due(row, row[G_ROCE_SND_UNA] >= total, saturating_add_u64(now, 1));
    }
#else
    dcqcn_materialize_if_due(row, row[G_ROCE_SND_UNA] >= total, saturating_add_u64(now, 1));
#endif
#endif
    ulong pfc_row = pfc_queue_row(node, params, scheduler_state);
    if (pfc_row != NONE &&
        pfc_priority_paused(
            pfc_row, pfc_flow_data_class(flow, params, scheduler_state), scheduler_state)) {
        // Mark pairs with data left for RESUME. Readback reconstructs the parked set.
#if DAYS_SELECTIVE
        if (has_work_now) {
            pfc_mark_parked(pfc_row, flow, params, scheduler_state);
        }
        if (is_sel) {
            roce_selective_settle(row, sel_tx, sel_exhausted ? 3ul : 1ul);
        } else {
            roce_settle(row, 1);
        }
#else
        if (row[G_ROCE_NEXT_PSN] < total && row[G_ROCE_SND_UNA] < total) {
            pfc_mark_parked(pfc_row, flow, params, scheduler_state);
        }
        roce_settle(row, 1);
#endif
        return true;
    }
#if DAYS_CREDIT
    ulong credit_row = credit_queue_row(node, params, scheduler_state);
#if DAYS_SELECTIVE
    bool credit_check = is_sel ? (sel_ord != NONE) : (row[G_ROCE_NEXT_PSN] < total);
    if (credit_row != NONE && credit_check) {
        ulong cand_size = is_sel
            ? sel_size_of_ord(row[G_RATE_PACKET_SIZE], total, sel_ord)
            : roce_packet_size(row, row[G_ROCE_NEXT_PSN]);
        ulong needed = credit_packet_units(cand_size, scheduler_state[credit_row + CR_UNIT_BYTES]);
        if (scheduler_state[credit_row + CR_AVAILABLE_CREDITS] < needed) {
            if (has_work_now) {
                credit_mark_parked(credit_row, flow, params, scheduler_state);
            }
            if (is_sel) {
                roce_selective_settle(row, sel_tx, sel_exhausted ? 3ul : 1ul);
            } else {
                roce_settle(row, 1);
            }
            return true;
        }
    }
#else
    if (credit_row != NONE && row[G_ROCE_NEXT_PSN] < total) {
        ulong next_wire = roce_packet_size(row, row[G_ROCE_NEXT_PSN]);
#if DAYS_HPCC
        if (is_hpcc && !checked_add(next_wire, row[G_HPCC_INT_WIRE], next_wire)) {
            next_wire = NONE;
        }
#endif
        ulong needed = credit_packet_units(
            next_wire, scheduler_state[credit_row + CR_UNIT_BYTES]);
        if (scheduler_state[credit_row + CR_AVAILABLE_CREDITS] < needed) {
            if (row[G_ROCE_SND_UNA] < total) {
                credit_mark_parked(credit_row, flow, params, scheduler_state);
            }
            roce_settle(row, 1);
            return true;
        }
    }
#endif
#endif
#if DAYS_SELECTIVE
    if (is_sel && frozen_now) {
        row[G_ROCE_WINDOW_PARKED] = 0ul;
        roce_selective_settle(row, sel_tx, sel_exhausted ? 3ul : 1ul);
        return true;
    }
    bool win_bound_now = is_sel
        ? roce_selective_window_bound(row, sel_tx)
        : (row[G_ROCE_WINDOW] != 0 && row[G_ROCE_NEXT_PSN] < total && roce_window_bound(row));
    if (win_bound_now) {
        row[G_ROCE_WINDOW_PARKED] = 1;
        if (is_sel) {
            roce_selective_settle(row, sel_tx, 1ul);
        } else {
            roce_settle(row, 1);
        }
        return true;
    }
#else
    // A closed window parks the pacer without adding pacing credit. Feedback or a
    // timeout can restart it. HPCC needs no credit: `hpcc_ready` also looks at the window.
#if DAYS_HPCC
    bool has_window = !is_hpcc && row[G_ROCE_WINDOW] != 0;
#else
    bool has_window = row[G_ROCE_WINDOW] != 0;
#endif
    if (has_window && row[G_ROCE_NEXT_PSN] < total && roce_window_bound(row)) {
        row[G_ROCE_WINDOW_PARKED] = 1;
        roce_settle(row, 1);
        return true;
    }
#endif
    bool emitted = false;
    ulong psn = row[G_ROCE_NEXT_PSN];
    ulong size = 0;
#if DAYS_HPCC
    ulong wire_bytes = 0;
#endif
    ulong payload = 0;
    bool retransmission = false;
    bool emit_timeout = false;
#if DAYS_SELECTIVE
    // The last queued repair can be acknowledged after this tick was armed. A tick that finds
    // no packet earns no credit.
    if (is_sel ? sel_ord != NONE : psn < total) {
#else
    if (psn < total) {
#endif
        ulong tick_low;
        ulong tick_high;
#if DAYS_HPCC
        ulong rate = is_hpcc ? 0 : row[G_DCQCN_CURRENT_RATE];
#else
        ulong rate = row[G_DCQCN_CURRENT_RATE];
#endif
        u128_from_mul_u64(rate, row[G_RATE_INTERVAL], tick_low, tick_high);
        ulong credit_low;
        ulong credit_high;
        if (!u128_add(row[G_RATE_CREDIT_LOW], row[G_RATE_CREDIT_HIGH], tick_low, tick_high,
                credit_low, credit_high)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        {
#if DAYS_SELECTIVE
            size = is_sel
                ? sel_size_of_ord(row[G_RATE_PACKET_SIZE], total, sel_ord)
                : roce_packet_size(row, psn);
#else
            size = roce_packet_size(row, psn);
#endif
            ulong cost_low;
            ulong cost_high;
#if DAYS_HPCC
            wire_bytes = size;
            if (is_hpcc && !checked_add(size, row[G_HPCC_INT_WIRE], wire_bytes)) {
                set_semantic_error(error, 81, node);
                return false;
            }
            if (is_hpcc) {
                cost_low = hpcc_ready(row, now) ? 0 : 1;
                cost_high = 0;
            } else {
                u128_mul(size << 3, size >> 61, DCQCN_SCALE, 0, cost_low, cost_high);
            }
#else
            u128_mul(size << 3, size >> 61, DCQCN_SCALE, 0, cost_low, cost_high);
#endif
            if (u128_at_least(credit_low, credit_high, cost_low, cost_high)) {
                u128_sub(credit_low, credit_high, cost_low, cost_high, credit_low, credit_high);
                if (!allocate_tcp_payload(node, node_state, params, payload) ||
                    node_state[node_base + N_COUNTER_0] == NONE
#if DAYS_HPCC
                    || (is_hpcc && size > 0xfffffffful)
#endif
                ) {
                    set_semantic_error(error, 81, node);
                    return false;
                }
                node_state[node_base + N_COUNTER_0] += 1;
#if DAYS_SELECTIVE
                if (is_sel) {
                    ulong mtu = row[G_RATE_PACKET_SIZE];
                    psn = sel_ord * mtu;
                    retransmission = sel_tx[STX_REPAIR_COUNT] > 0ul;
                    if (retransmission) {
                        ulong words = sel_tx[STX_WORDS];
                        device ulong *repairs = sel_tx + STX_ACKED + words;
                        sel_ring_clear(repairs, words, sel_ord);
                        sel_tx[STX_REPAIR_COUNT] -= 1ul;
                        sel_tx[STX_REPAIR_CURSOR] = sel_tx[STX_REPAIR_COUNT] == 0ul
                            ? sel_tx[STX_UNA_ORD] : sel_ord + 1ul;
                    } else {
                        bool had_outstanding = sel_tx[STX_UNA_ORD] < sel_tx[STX_HIGH_ORD];
                        sel_tx[STX_HIGH_ORD] += 1ul;
                        ulong new_bytes = sel_frontier_bytes(mtu, total, sel_tx[STX_HIGH_ORD]);
                        if (row[G_PACKETS] == NONE) {
                            set_semantic_error(error, 81, node);
                            return false;
                        }
                        row[G_ROCE_NEXT_PSN] = new_bytes;
                        row[G_BYTES] = new_bytes;
                        row[G_PACKETS] += 1ul;
                        if ((sel_tx[STX_FLAGS] & STX_FLAG_FIRST_SEND) == 0ul) {
                            sel_tx[STX_FLAGS] |= STX_FLAG_FIRST_SEND;
                            sel_tx[STX_FIRST_SEND_NS] = now;
                        }
                        if (!had_outstanding) {
                            ulong next_gen;
                            ulong timeout;
                            if (!checked_add(sel_tx[STX_TIMER_GEN], 1ul, next_gen) ||
                                !checked_add(now, row[G_ROCE_RTO], timeout)) {
                                set_semantic_error(error, 81, node);
                                return false;
                            }
                            sel_tx[STX_TIMER_GEN] = next_gen;
                            sel_tx[STX_ACTIVE_GEN] = next_gen;
                            row[G_ROCE_RTO_DEADLINE] = timeout;
                            emit_timeout = true;
                        }
                    }
                } else
#endif
                {
                    retransmission = psn < row[G_BYTES];
                    bool outstanding_before = row[G_ROCE_SND_UNA] < row[G_BYTES];
#if DAYS_HPCC
                    if (is_hpcc) {
                        row[G_RATE_FIRST] = now;
                    }
#endif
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
                        ulong timeout;
                        if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                            set_semantic_error(error, 81, node);
                            return false;
                        }
                        row[G_ROCE_RTO_DEADLINE] = timeout;
                        emit_timeout = true;
                    }
                }
                emitted = true;
            }
        }
        row[G_RATE_CREDIT_LOW] = credit_low;
        row[G_RATE_CREDIT_HIGH] = credit_high;
    }
    ulong parked = 1;
    bool emit_tick = false;
#if DAYS_SELECTIVE
    bool work_after = is_sel ? roce_selective_has_work(row, sel_tx) : (row[G_ROCE_NEXT_PSN] < total);
    if (!work_after) {
        if (is_sel) {
            row[G_ROCE_WINDOW_PARKED] = 0ul;
        }
    } else {
        ulong next;
        if (!checked_add(now, row[G_RATE_INTERVAL], next)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        row[G_DEPARTURE] = next;
        if (next <= params[P_STOP_TIME]) {
            bool close_park = is_sel
                ? (emitted && roce_selective_window_bound(row, sel_tx) &&
                    !(row[G_ROCE_VARIABLE_WINDOW] != 0ul && dcqcn_due(row) <= next) &&
                    !(sel_tx[STX_ACTIVE_GEN] != 0ul && row[G_ROCE_RTO_DEADLINE] == next))
                : (emitted && row[G_ROCE_WINDOW] != 0 && roce_window_bound(row) &&
                    !(row[G_ROCE_VARIABLE_WINDOW] != 0 && dcqcn_due(row) <= next) &&
                    !(row[G_ROCE_RTO] != 0 && row[G_ROCE_RTO_DEADLINE] == next));
            if (close_park) {
                row[G_ROCE_WINDOW_PARKED] = 1;
            } else {
                row[G_ROCE_WINDOW_PARKED] = 0;
                row[G_ROCE_PACER_ARMED] = 1;
                emit_tick = true;
            }
        } else {
            if (is_sel) {
                row[G_ROCE_WINDOW_PARKED] = 0ul;
            }
            parked = 3;
        }
    }
    if (is_sel) {
        roce_selective_settle(row, sel_tx, parked);
    } else {
        roce_settle(row, parked);
    }
#else
#if DAYS_HPCC
    if (is_hpcc) {
        if (!hpcc_restart(row, now, params[P_STOP_TIME], emit_tick)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        parked = row[G_STATUS];
    } else
#endif
    if (row[G_ROCE_NEXT_PSN] < total) {
        ulong next;
        if (!checked_add(now, row[G_RATE_INTERVAL], next)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        row[G_DEPARTURE] = next;
        if (next <= params[P_STOP_TIME]) {
            // A send that closes the window can park with `next` as the floor. Keep the tick
            // if a variable-window rate change is due by then or a timeout falls exactly there.
            bool keep_var_win = row[G_ROCE_VARIABLE_WINDOW] != 0 && dcqcn_due(row) <= next;
            if (emitted && has_window && roce_window_bound(row) &&
                !keep_var_win &&
                !(row[G_ROCE_RTO] != 0 && row[G_ROCE_RTO_DEADLINE] == next)) {
                row[G_ROCE_WINDOW_PARKED] = 1;
            } else {
                row[G_ROCE_PACER_ARMED] = 1;
                emit_tick = true;
            }
        } else {
            parked = 3;
        }
    }
    roce_settle(row, parked);
#endif
    if (!roce_emit_timers(
            node, event, row, flow, emit_tick, emit_timeout, error, params, node_state, fel_meta,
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
#if DAYS_HPCC
    data[PK_SIZE] = wire_bytes;
    data[PK_KIND] = is_hpcc ? HPCC_DATA_PACKET : ROCE_DATA_PACKET;
    data[PK_META_0] = psn;
    data[PK_META_1] = now;
    data[PK_META_2] = is_hpcc
        ? (size | (retransmission ? (1ul << 32) : 0ul))
        : (retransmission ? 1 : 0);
#else
    data[PK_SIZE] = size;
    data[PK_KIND] = ROCE_DATA_PACKET;
    data[PK_META_0] = psn;
    data[PK_META_1] = now;
    data[PK_META_2] = retransmission ? 1 : 0;
#if DAYS_SPRAY
    if (DAYS_MECHANISMS) {
        ulong sk = spray_commit_kind(data[PK_FLOW], data[PK_KIND], now, params, tcp_state);
        if (sk == NONE) {
            set_semantic_error(error, 81, node);
            return false;
        }
        data[PK_KIND] = sk;
    }
#endif
#endif
    if (!source_queue_insert(node, data, error, params, queue_meta, queue_records) ||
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

// An ACK above `snd_una` advances it. A NACK at or above it also rewinds the next PSN.
// Remove the superseded timeout in this transition and rearm it only if enabled and
// data remains outstanding. A parked pacer may restart even on an equal-PSN NACK.
// Apply DCQCN updates strictly before the arrival, then freeze on completion.
[[gnu::noinline]]
inline bool roce_feedback_arrival(
    ulong node,
    const thread ulong *event,
#if DAYS_SELECTIVE
    ulong packet_kind,
#else
    bool nack,
#endif
#if DAYS_HPCC
    bool is_hpcc,
    const device ulong *routes,
    const device ulong *links,
#endif
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
#if DAYS_SELECTIVE
    ulong sel_tx_off = roce_selective_tx_offset(flow, params, tcp_state);
    bool is_sel_pkt =
        packet_kind == ROCE_SELECTIVE_ACK_PACKET || packet_kind == ROCE_SELECTIVE_NACK_PACKET;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        is_sel_pkt != (sel_tx_off != NONE) ||
        row[G_VALID] == 0 || row[G_OWNER] != node || row[G_KIND] != GENERATOR_KIND_ROCE ||
        row[G_FEEDBACK] == NONE) {
#else
#if DAYS_HPCC
    ulong expected_kind = is_hpcc ? GENERATOR_KIND_HPCC : GENERATOR_KIND_ROCE;
#else
    ulong expected_kind = GENERATOR_KIND_ROCE;
#endif
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        row[G_VALID] == 0 || row[G_OWNER] != node || row[G_KIND] != expected_kind ||
        row[G_FEEDBACK] == NONE) {
#endif
        set_semantic_error(error, 83, node);
        return false;
    }
    if (!record_arrival(
            node, event, 3, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    row[G_FEEDBACK] += 1;
#if DAYS_HPCC
    ulong int_slot = NONE;
    if (is_hpcc) {
        int_slot = hpcc_live_int_find(node, event[PK_ID], params, tcp_state);
        if (int_slot == NONE) {
            set_semantic_error(error, 84, node);
            return false;
        }
    }
#endif
    ulong now = event[E_TIME];
    ulong total = row[G_RATE_TOTAL];
    ulong snd_una_before = row[G_ROCE_SND_UNA];
    ulong old_deadline = row[G_ROCE_RTO_DEADLINE];
    bool emit_tick = false;
    bool emit_timeout = false;
    bool remove_timer = false;
#if DAYS_SELECTIVE
    device ulong *sel_tx = is_sel_pkt ? (tcp_state + sel_tx_off) : tcp_state;
    bool exhausted = is_sel_pkt && (sel_tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) != 0ul;
    bool exhausted_now = false;
    bool ce_echo = packet_kind == ROCE_SELECTIVE_ACK_PACKET
        ? (((event[PK_META_2] >> 48) & 1ul) != 0ul)
        : ((event[PK_META_2] >> 32) != 0ul);
#if DAYS_SPRAY
    if (DAYS_MECHANISMS && is_sel_pkt && ce_echo && pk_has_spray(event[PK_KIND])) {
        if (!spray_record_marked_feedback(
                flow, now, pk_spray_val(event[PK_KIND]), params, tcp_state)) {
            set_semantic_error(error, 84, node);
            return false;
        }
    }
#endif
    dcqcn_materialize_if_due(
        row,
        is_sel_pkt ? (roce_selective_is_complete(row, sel_tx) || exhausted) : (snd_una_before >= total),
        now);
    if (!is_sel_pkt) {
        bool nack = packet_kind == ROCE_NACK_PACKET;
        ulong acknowledgment = event[PK_META_0];
        if (acknowledgment > row[G_BYTES]) {
            set_semantic_error(error, 84, node);
            return false;
        }
        ulong snd_una = snd_una_before;
        bool stale = nack ? acknowledgment < snd_una : acknowledgment <= snd_una;
        if (!stale) {
            bool outstanding_before = snd_una < row[G_BYTES];
            snd_una = max(snd_una, acknowledgment);
            row[G_ROCE_SND_UNA] = snd_una;
            row[G_ROCE_NEXT_PSN] = nack ? snd_una : max(row[G_ROCE_NEXT_PSN], snd_una);
            if (row[G_ROCE_RTO] != 0) {
                remove_timer = outstanding_before;
                if (snd_una < row[G_BYTES]) {
                    ulong timeout;
                    if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                        set_semantic_error(error, 84, node);
                        return false;
                    }
                    row[G_ROCE_RTO_DEADLINE] = timeout;
                    emit_timeout = true;
                } else {
                    row[G_ROCE_RTO_DEADLINE] = 0;
                }
            }
            if (!roce_restart(row, now, params[P_STOP_TIME], true, emit_tick)) {
                set_semantic_error(error, 84, node);
                return false;
            }
        }
    } else if (packet_kind == ROCE_SELECTIVE_ACK_PACKET) {
        ulong mtu = row[G_RATE_PACKET_SIZE];
        ulong cack_psn = event[PK_META_0];
        ulong sack_bitmap = event[PK_META_1];
        ulong meta2 = event[PK_META_2];
        if ((meta2 >> 49) != 0ul || cack_psn > total ||
            (cack_psn != total && (cack_psn % mtu) != 0ul)) {
            set_semantic_error(error, 84, node);
            return false;
        }
        ulong cack_ord = sel_ord_of_frontier(mtu, total, cack_psn);
        ulong w = sel_tx[STX_REORDER];
        int trigger_offset = (int)(uint)(meta2 & 0xfffffffful);
        ulong trigger_ord = 0ul;
        if (trigger_offset >= 0) {
            ulong delta = (ulong)trigger_offset;
            if (delta >= w || !checked_add(cack_ord, delta, trigger_ord)) {
                set_semantic_error(error, 84, node);
                return false;
            }
        } else {
            ulong neg = (ulong)(-(long)trigger_offset);
            if (neg > w || neg > cack_ord) {
                set_semantic_error(error, 84, node);
                return false;
            }
            trigger_ord = cack_ord - neg;
        }
        ulong sack_offset = (meta2 >> 32) & 0xfffful;
        ulong sack_base_ord = 0ul;
        if (!checked_add(cack_ord, sack_offset, sack_base_ord)) {
            set_semantic_error(error, 84, node);
            return false;
        }
        ulong high_ord = sel_tx[STX_HIGH_ORD];
        if (cack_ord > high_ord || trigger_ord >= high_ord || sack_base_ord < cack_ord ||
            sack_base_ord - cack_ord >= w ||
            (trigger_ord >= cack_ord ? (trigger_ord - cack_ord >= w) : (cack_ord - trigger_ord > w))) {
            set_semantic_error(error, 84, node);
            return false;
        }
        if (!exhausted) {
            ulong old_una_ord = sel_tx[STX_UNA_ORD];
            bool outstanding_before = old_una_ord < high_ord;
            ulong words = sel_tx[STX_WORDS];
            device ulong *acked = sel_tx + STX_ACKED;
            device ulong *repairs = acked + words;
            ulong repair_count = sel_tx[STX_REPAIR_COUNT];
            ulong una_ord = old_una_ord;
            if (cack_ord > una_ord) {
                sel_ring_clear_range(acked, words, una_ord, cack_ord);
                repair_count -= sel_ring_clear_range(repairs, words, una_ord, cack_ord);
                una_ord = cack_ord;
            }
            if (trigger_ord >= una_ord && trigger_ord < high_ord) {
                sel_ring_set(acked, words, trigger_ord);
                if (sel_ring_clear(repairs, words, trigger_ord)) {
                    repair_count -= 1ul;
                }
            }
            sel_ring_or_sack(
                acked, repairs, words, repair_count, sack_base_ord, sack_bitmap, una_ord, high_ord);
            ulong new_una_ord = sel_ring_close_prefix(acked, words, una_ord, high_ord);
            if (new_una_ord > una_ord) {
                repair_count -= sel_ring_clear_range(repairs, words, una_ord, new_una_ord);
                una_ord = new_una_ord;
            }
            sel_tx[STX_UNA_ORD] = una_ord;
            sel_tx[STX_REPAIR_COUNT] = repair_count;
            if (repair_count == 0ul || sel_tx[STX_REPAIR_CURSOR] < una_ord) {
                sel_tx[STX_REPAIR_CURSOR] = una_ord;
            }
            row[G_ROCE_SND_UNA] = sel_frontier_bytes(mtu, total, una_ord);
            if (una_ord > old_una_ord) {
                sel_tx[STX_RETRY_COUNT] = 0ul;
                remove_timer = outstanding_before;
                ulong next_gen;
                if (!checked_add(sel_tx[STX_TIMER_GEN], 1ul, next_gen)) {
                    set_semantic_error(error, 84, node);
                    return false;
                }
                sel_tx[STX_TIMER_GEN] = next_gen;
                if (una_ord < high_ord) {
                    ulong timeout;
                    if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                        set_semantic_error(error, 84, node);
                        return false;
                    }
                    row[G_ROCE_RTO_DEADLINE] = timeout;
                    sel_tx[STX_ACTIVE_GEN] = next_gen;
                    emit_timeout = true;
                } else {
                    row[G_ROCE_RTO_DEADLINE] = 0ul;
                    sel_tx[STX_ACTIVE_GEN] = 0ul;
                }
                if (row[G_ROCE_PACER_ARMED] == 0ul) {
                    if (roce_selective_has_work(row, sel_tx)) {
                        if (!roce_selective_restart(
                                row, sel_tx, now, params[P_STOP_TIME], true, emit_tick)) {
                            set_semantic_error(error, 84, node);
                            return false;
                        }
                    } else {
                        row[G_ROCE_WINDOW_PARKED] = 0ul;
                    }
                }
            }
        }
    } else {
        ulong mtu = row[G_RATE_PACKET_SIZE];
        ulong target_psn = event[PK_META_0];
        if (target_psn >= total || (target_psn % mtu) != 0ul) {
            set_semantic_error(error, 84, node);
            return false;
        }
        ulong target_ord = target_psn / mtu;
        if (target_ord >= sel_tx[STX_HIGH_ORD]) {
            set_semantic_error(error, 84, node);
            return false;
        }
        if (!exhausted && !roce_selective_is_complete(row, sel_tx)) {
            ulong words = sel_tx[STX_WORDS];
            device ulong *acked = sel_tx + STX_ACKED;
            device ulong *repairs = acked + words;
            if (target_ord >= sel_tx[STX_UNA_ORD] &&
                !sel_ring_test(acked, words, target_ord) &&
                !sel_ring_test(repairs, words, target_ord)) {
                remove_timer = sel_tx[STX_ACTIVE_GEN] != 0ul;
                ulong next_gen;
                if (!checked_add(sel_tx[STX_TIMER_GEN], 1ul, next_gen)) {
                    set_semantic_error(error, 84, node);
                    return false;
                }
                sel_tx[STX_TIMER_GEN] = next_gen;
                if (target_ord == sel_tx[STX_UNA_ORD] &&
                    sel_tx[STX_RETRY_COUNT] >= sel_tx[STX_RETRY_LIMIT]) {
                    for (ulong i = 0ul; i < words; ++i) {
                        repairs[i] = 0ul;
                    }
                    sel_tx[STX_REPAIR_COUNT] = 0ul;
                    sel_tx[STX_REPAIR_CURSOR] = sel_tx[STX_UNA_ORD];
                    sel_tx[STX_ACTIVE_GEN] = 0ul;
                    row[G_ROCE_RTO_DEADLINE] = 0ul;
                    row[G_ROCE_WINDOW_PARKED] = 0ul;
                    sel_tx[STX_FLAGS] |= STX_FLAG_EXHAUSTED;
                    exhausted = true;
                    exhausted_now = true;
                } else {
                    if (target_ord == sel_tx[STX_UNA_ORD]) {
                        sel_tx[STX_RETRY_COUNT] += 1ul;
                    }
                    sel_ring_set(repairs, words, target_ord);
                    sel_tx[STX_REPAIR_COUNT] += 1ul;
                    if (sel_tx[STX_REPAIR_COUNT] == 1ul ||
                        target_ord < sel_tx[STX_REPAIR_CURSOR]) {
                        sel_tx[STX_REPAIR_CURSOR] = target_ord;
                    }
                    ulong timeout;
                    if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                        set_semantic_error(error, 84, node);
                        return false;
                    }
                    sel_tx[STX_ACTIVE_GEN] = next_gen;
                    row[G_ROCE_RTO_DEADLINE] = timeout;
                    emit_timeout = true;
                    if (row[G_ROCE_PACER_ARMED] == 0ul &&
                        !roce_selective_restart(
                            row, sel_tx, now, params[P_STOP_TIME], true, emit_tick)) {
                        set_semantic_error(error, 84, node);
                        return false;
                    }
                }
            }
        }
    }
    if (remove_timer && !heap_remove_timer(
            node, flow, row[G_PAYLOAD], old_deadline, error, params,
            fel_meta, fel_records, stream_state, tcp_state)) {
        return false;
    }
    if ((snd_una_before < total && row[G_ROCE_SND_UNA] >= total &&
            (!is_sel_pkt || row[G_ROCE_CONGESTION_CONTROL] == 0ul)) ||
        (exhausted_now && row[G_ROCE_CONGESTION_CONTROL] == 0ul)) {
        dcqcn_settle(row, now);
    }
    if (ce_echo && row[G_ROCE_SND_UNA] < total && !exhausted &&
        row[G_ROCE_CONGESTION_CONTROL] == 0) {
        dcqcn_on_feedback(row, now);
        ulong park_floor = row[G_DEPARTURE];
        if (!emit_tick && row[G_ROCE_WINDOW_PARKED] != 0 && row[G_ROCE_VARIABLE_WINDOW] != 0 &&
            now <= park_floor && dcqcn_due(row) <= park_floor) {
            row[G_ROCE_WINDOW_PARKED] = 0;
            if (park_floor <= params[P_STOP_TIME]) {
                row[G_ROCE_PACER_ARMED] = 1;
                emit_tick = true;
            } else {
                row[G_STATUS] = 3;
            }
        }
    }
    if (is_sel_pkt) {
        roce_selective_settle(row, sel_tx, exhausted ? 3ul : row[G_STATUS]);
    } else {
        roce_settle(row, row[G_STATUS]);
    }
#else
#if DAYS_HPCC
    if (!is_hpcc) {
        dcqcn_materialize_if_due(row, snd_una_before >= total, now);
    }
#else
    dcqcn_materialize_if_due(row, snd_una_before >= total, now);
#endif
    ulong acknowledgment = event[PK_META_0];
    if (acknowledgment > row[G_BYTES]) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong snd_una = snd_una_before;
    bool stale = nack ? acknowledgment < snd_una : acknowledgment <= snd_una;
    if (!stale) {
        bool outstanding_before = snd_una < row[G_BYTES];
        snd_una = max(snd_una, acknowledgment);
        row[G_ROCE_SND_UNA] = snd_una;
        row[G_ROCE_NEXT_PSN] = nack ? snd_una : max(row[G_ROCE_NEXT_PSN], snd_una);
        if (row[G_ROCE_RTO] != 0) {
            remove_timer = outstanding_before;
            if (snd_una < row[G_BYTES]) {
                ulong timeout;
                if (!checked_add(now, row[G_ROCE_RTO], timeout)) {
                    set_semantic_error(error, 84, node);
                    return false;
                }
                row[G_ROCE_RTO_DEADLINE] = timeout;
                emit_timeout = true;
            } else {
                row[G_ROCE_RTO_DEADLINE] = 0;
            }
        }
    }
#if DAYS_HPCC
    bool want_restart = !stale;
    if (is_hpcc) {
        if (snd_una_before < total && row[G_ROCE_SND_UNA] < total) {
            if (!hpcc_on_ack(
                    node, flow, row, int_slot, acknowledgment, row[G_ROCE_NEXT_PSN], params, flows,
                    routes, links, tcp_state)) {
                set_semantic_error(error, 84, node);
                return false;
            }
        }
        hpcc_live_int_delete_at(node, int_slot, params, tcp_state);
        // A sender that waits for its window looks at it again after every reply.
        want_restart = !stale || row[G_ROCE_WINDOW_PARKED] != 0;
    }
    if (want_restart && !roce_restart(row, now, params[P_STOP_TIME], true, emit_tick)) {
        set_semantic_error(error, 84, node);
        return false;
    }
    if (remove_timer && !heap_remove_timer(
            node, flow, row[G_PAYLOAD], old_deadline, error, params,
            fel_meta, fel_records, stream_state, tcp_state)) {
        return false;
    }
    if (!is_hpcc) {
        if (snd_una_before < total && row[G_ROCE_SND_UNA] >= total) {
            dcqcn_settle(row, now);
        }
        if ((event[PK_META_2] >> 32) != 0 && row[G_ROCE_SND_UNA] < total &&
            row[G_ROCE_CONGESTION_CONTROL] == 0) {
            dcqcn_on_feedback(row, now);
            ulong park_floor = row[G_DEPARTURE];
            if (row[G_ROCE_WINDOW_PARKED] != 0 && row[G_ROCE_VARIABLE_WINDOW] != 0 &&
                now <= park_floor && dcqcn_due(row) <= park_floor) {
                row[G_ROCE_WINDOW_PARKED] = 0;
                if (park_floor <= params[P_STOP_TIME]) {
                    row[G_ROCE_PACER_ARMED] = 1;
                    emit_tick = true;
                } else {
                    row[G_STATUS] = 3;
                }
            }
        }
    }
#else
    if (!stale && !roce_restart(row, now, params[P_STOP_TIME], true, emit_tick)) {
        set_semantic_error(error, 84, node);
        return false;
    }
    if (remove_timer && !heap_remove_timer(
            node, flow, row[G_PAYLOAD], old_deadline, error, params,
            fel_meta, fel_records, stream_state, tcp_state)) {
        return false;
    }
    if (snd_una_before < total && row[G_ROCE_SND_UNA] >= total) {
        dcqcn_settle(row, now);
    }
    // Feedback word 2 holds the packet size in the low 32 bits and the ECN echo in bit 32.
    // Only an incomplete pair using DCQCN acts on the echo.
    if ((event[PK_META_2] >> 32) != 0 && row[G_ROCE_SND_UNA] < total &&
        row[G_ROCE_CONGESTION_CONTROL] == 0) {
        dcqcn_on_feedback(row, now);
        // Feedback can schedule a rate decrease by the floor. Rearm there to apply it
        // and recheck the variable window.
        ulong park_floor = row[G_DEPARTURE];
        if (row[G_ROCE_WINDOW_PARKED] != 0 && row[G_ROCE_VARIABLE_WINDOW] != 0 &&
            now <= park_floor && dcqcn_due(row) <= park_floor) {
            row[G_ROCE_WINDOW_PARKED] = 0;
            if (park_floor <= params[P_STOP_TIME]) {
                row[G_ROCE_PACER_ARMED] = 1;
                emit_tick = true;
            } else {
                row[G_STATUS] = 3;
            }
        }
    }
#endif
    roce_settle(row, row[G_STATUS]);
#endif
    return roce_emit_timers(
        node, event, row, flow, emit_tick, emit_timeout, error, params, node_state, fel_meta, fel_records,
        remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// `host_roce_timeout`: Go-back-N rewinds to the cumulative acknowledgment, the fixed timeout
// re-arms, and a parked pacer restarts. The popped record's slot was cleared by the pop; a record
// owned by the flow must be the armed timeout, exactly as for TCP (the live-state contract).
[[gnu::noinline]]
inline bool roce_timeout(
    ulong node,
    const thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
    ulong now = event[E_TIME];
#if DAYS_SELECTIVE
    ulong sel_tx_off = roce_selective_tx_offset(flow, params, tcp_state);
    bool is_sel = sel_tx_off != NONE;
    device ulong *sel_tx = is_sel ? (tcp_state + sel_tx_off) : tcp_state;
    bool armed = is_sel
        ? (row[G_OWNER] == node &&
            (sel_tx[STX_FLAGS] & STX_FLAG_EXHAUSTED) == 0ul &&
            sel_tx[STX_UNA_ORD] < sel_tx[STX_HIGH_ORD] &&
            sel_tx[STX_ACTIVE_GEN] != 0ul &&
            sel_tx[STX_ACTIVE_GEN] == sel_tx[STX_TIMER_GEN] &&
            row[G_ROCE_RTO_DEADLINE] == now &&
            row[G_PAYLOAD] == event[E_PAYLOAD])
        : (row[G_OWNER] == node && row[G_ROCE_RTO] != 0 &&
            row[G_ROCE_SND_UNA] < row[G_BYTES] && row[G_ROCE_RTO_DEADLINE] == now &&
            row[G_PAYLOAD] == event[E_PAYLOAD]);
#else
    bool armed = row[G_OWNER] == node && row[G_ROCE_RTO] != 0 &&
        row[G_ROCE_SND_UNA] < row[G_BYTES] && row[G_ROCE_RTO_DEADLINE] == now &&
        row[G_PAYLOAD] == event[E_PAYLOAD];
#endif
    bool owned = popped_timer_owner != NONE && popped_timer_owner == flow;
    if (armed != owned) {
        set_semantic_error(error, 61, node);
        return false;
    }
    if (!armed) {
        return true;
    }
    // Apply controller changes through the timeout before rewinding the incomplete pair.
#if DAYS_HPCC
    if (row[G_KIND] != GENERATOR_KIND_HPCC) {
        dcqcn_materialize_if_due(row, false, saturating_add_u64(now, 1));
    }
#else
    dcqcn_materialize_if_due(row, false, saturating_add_u64(now, 1));
#endif
    bool emit_tick = false;
    bool emit_timeout = true;
#if DAYS_SELECTIVE
    if (is_sel) {
        ulong words = sel_tx[STX_WORDS];
        device ulong *acked = sel_tx + STX_ACKED;
        device ulong *repairs = acked + words;
        bool exhausted = false;
        emit_timeout = false;
        if (sel_tx[STX_RETRY_COUNT] >= sel_tx[STX_RETRY_LIMIT]) {
            for (ulong i = 0ul; i < words; ++i) {
                repairs[i] = 0ul;
            }
            sel_tx[STX_REPAIR_COUNT] = 0ul;
            sel_tx[STX_REPAIR_CURSOR] = sel_tx[STX_UNA_ORD];
            ulong next_gen;
            if (!checked_add(sel_tx[STX_TIMER_GEN], 1ul, next_gen)) {
                set_semantic_error(error, 85, node);
                return false;
            }
            sel_tx[STX_TIMER_GEN] = next_gen;
            sel_tx[STX_ACTIVE_GEN] = 0ul;
            row[G_ROCE_RTO_DEADLINE] = 0ul;
            row[G_ROCE_WINDOW_PARKED] = 0ul;
            sel_tx[STX_FLAGS] |= STX_FLAG_EXHAUSTED;
            exhausted = true;
            if (row[G_ROCE_CONGESTION_CONTROL] == 0ul) {
                dcqcn_settle(row, now);
            }
        } else {
            sel_tx[STX_RETRY_COUNT] += 1ul;
            sel_tx[STX_REPAIR_COUNT] = sel_ring_fill_unacked(
                acked, repairs, words, sel_tx[STX_UNA_ORD], sel_tx[STX_HIGH_ORD]);
            sel_tx[STX_REPAIR_CURSOR] = sel_tx[STX_UNA_ORD];
            ulong next_gen;
            ulong timeout;
            if (!checked_add(sel_tx[STX_TIMER_GEN], 1ul, next_gen) ||
                !checked_add(now, row[G_ROCE_RTO], timeout) ||
                !roce_selective_restart(row, sel_tx, now, params[P_STOP_TIME], false, emit_tick)) {
                set_semantic_error(error, 85, node);
                return false;
            }
            sel_tx[STX_TIMER_GEN] = next_gen;
            sel_tx[STX_ACTIVE_GEN] = next_gen;
            row[G_ROCE_RTO_DEADLINE] = timeout;
            emit_timeout = true;
        }
        roce_selective_settle(row, sel_tx, exhausted ? 3ul : row[G_STATUS]);
    } else
#endif
    {
        row[G_ROCE_NEXT_PSN] = row[G_ROCE_SND_UNA];
        ulong timeout;
        if (!checked_add(now, row[G_ROCE_RTO], timeout) ||
            !roce_restart(row, now, params[P_STOP_TIME], false, emit_tick)) {
            set_semantic_error(error, 85, node);
            return false;
        }
        row[G_ROCE_RTO_DEADLINE] = timeout;
        roce_settle(row, row[G_STATUS]);
    }
    return roce_emit_timers(
        node, event, row, flow, emit_tick, emit_timeout, error, params, node_state, fel_meta, fel_records,
        remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// Apply the Go-back-N receive rule to one packet. The receiver echoes ECN in
// feedback and needs no separate notification point.
inline ulong roce_receive(
    device ulong *record,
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

// Send the receive frontier, echoed send time and data size with the ECN echo in bit 32.
inline void roce_receiver_packet(
    thread ulong *packet,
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

// Accept in-order data and drop out-of-order data. Reply with an ACK or NACK that
// echoes the CE mark. One TX_READY claims an idle egress for the reply.
[[gnu::noinline]]
inline bool roce_data_arrival(
    ulong node,
    const thread ulong *event,
#if DAYS_HPCC
    bool is_hpcc,
#endif
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    const device ulong *receiver_row =
        tcp_state + params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
    ulong now = event[E_TIME];
    bool feedback = false;
    ulong reply_size = 0;
    ulong reply_kind = ROCE_ACK_PACKET;
    ulong reply_m0 = 0;
    ulong reply_m1 = 0;
    ulong reply_m2 = 0;
#if DAYS_HPCC
    ulong int_slot = NONE;
#endif
#if DAYS_SELECTIVE
    bool is_sel = flow < params[P_FLOW_COUNT] && flows[flow * FLOW_WORDS + 1] == node &&
        receiver_row[0] == ROCE_SELECTIVE_RECEIVER_MARKER;
    if (is_sel) {
        if (node_state[node_base + N_COUNTER_2] == NONE) {
            set_semantic_error(error, 86, node);
            return false;
        }
        device ulong *rx = tcp_state + receiver_row[1];
        ulong total = rx[SRX_TOTAL];
        ulong mtu = rx[SRX_MTU];
        ulong psn = event[PK_META_0];
        ulong size = event[PK_SIZE];
        if (mtu == 0ul || psn >= total || (psn % mtu) != 0ul ||
            size != sel_size_of_ord(mtu, total, psn / mtu)) {
            set_semantic_error(error, 86, node);
            return false;
        }
        ulong ord = psn / mtu;
        ulong w = rx[SRX_REORDER];
        ulong words = rx[SRX_WORDS];
        device ulong *bitmap = rx + SRX_BITMAP;
        ulong total_pkts = sel_total_packets(mtu, total);
        ulong expected = rx[SRX_EXPECTED_ORD];
        feedback = true;
        if ((ord >= expected && ord - expected >= w) ||
            (ord < expected && expected - ord > w)) {
            feedback = false;
        } else if (ord >= expected && !sel_ring_test(bitmap, words, ord)) {
            sel_ring_set(bitmap, words, ord);
            ulong next_ord = ord + 1ul;
            if (next_ord > rx[SRX_HIGH_ORD]) {
                rx[SRX_HIGH_ORD] = next_ord;
            }
            if (ord == expected) {
                ulong new_expected =
                    sel_ring_close_prefix(bitmap, words, expected, rx[SRX_HIGH_ORD]);
                rx[SRX_EXPECTED_ORD] = new_expected;
                rx[SRX_EXPECTED_PSN] = sel_frontier_bytes(mtu, total, new_expected);
            }
        }
        if (feedback) {
            ulong new_expected = rx[SRX_EXPECTED_ORD];
            ulong win_end = min(saturating_add_u64(new_expected, w), total_pkts);
            ulong sack_base = sel_sack_anchor(new_expected, ord);
            ulong sack_bitmap = sel_ring_extract_sack(bitmap, words, sack_base, win_end);
            int trig_off =
                ord >= new_expected ? (int)(ord - new_expected) : -(int)(new_expected - ord);
            ulong ce = (event[PK_KIND] & PK_ECN_FLAG) != 0ul ? (1ul << 48) : 0ul;
            reply_size = rx[SRX_ACK_SIZE];
            reply_kind = ROCE_SELECTIVE_ACK_PACKET;
            reply_m0 = rx[SRX_EXPECTED_PSN];
            reply_m1 = sack_bitmap;
            reply_m2 = ((ulong)(uint)trig_off) | ((sack_base - new_expected) << 32) | ce;
        }
    } else
#endif
    {
        if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS + 1] != node ||
            receiver_row[0] != ROCE_RECEIVER_MARKER ||
            node_state[node_base + N_COUNTER_2] == NONE) {
            set_semantic_error(error, 86, node);
            return false;
        }
#if DAYS_HPCC
        if (is_hpcc) {
            int_slot = hpcc_live_int_find(node, event[PK_ID], params, tcp_state);
            if (int_slot == NONE) {
                set_semantic_error(error, 86, node);
                return false;
            }
        }
#endif
        device ulong *record = tcp_state + receiver_row[1];
        ulong end;
#if DAYS_HPCC
        ulong payload_bytes = is_hpcc ? (event[PK_META_2] & 0xfffffffful) : event[PK_SIZE];
        if ((is_hpcc && (payload_bytes == 0 || event[PK_SIZE] < payload_bytes)) ||
            (!is_hpcc && event[PK_SIZE] > 0xfffffffful) ||
            !checked_add(event[PK_META_0], payload_bytes, end) || end > record[RR_TOTAL]) {
            set_semantic_error(error, 86, node);
            return false;
        }
#else
        ulong payload_bytes = event[PK_SIZE];
        if (!checked_add(event[PK_META_0], payload_bytes, end) || end > record[RR_TOTAL] ||
            payload_bytes > 0xfffffffful) {
            set_semantic_error(error, 86, node);
            return false;
        }
#endif
        ulong action = roce_receive(record, event[PK_META_0], payload_bytes, now);
        feedback = action <= ROCE_ACTION_NACK;
        if (feedback) {
            ulong echo = (event[PK_KIND] & PK_ECN_FLAG) != 0 ? 1ul << 32 : 0ul;
            reply_size = record[RR_ACK_SIZE];
            reply_kind = action == ROCE_ACTION_NACK ? ROCE_NACK_PACKET : ROCE_ACK_PACKET;
#if DAYS_HPCC
            if (is_hpcc) {
                reply_kind = action == ROCE_ACTION_NACK ? HPCC_NACK_PACKET : HPCC_ACK_PACKET;
            }
#endif
            reply_m0 = record[RR_EXPECTED];
            reply_m1 = event[PK_META_1];
            reply_m2 = payload_bytes | echo;
        }
    }
    node_state[node_base + N_COUNTER_2] += 1;
    ulong feedback_payload = 0;
    if (feedback && (!allocate_tcp_payload(node, node_state, params, feedback_payload) ||
            node_state[node_base + N_COUNTER_0] == NONE)) {
        set_semantic_error(error, 87, node);
        return false;
    }
    if (feedback) {
        node_state[node_base + N_COUNTER_0] += 1;
#if DAYS_HPCC
        if (is_hpcc) {
            ulong base = params[P_HPCC_OFFSET];
            ulong entry_words = tcp_state[base + HPCC_HDR_ENTRY_WORDS];
            ulong lp_row = base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS;
            ulong src_off = tcp_state[lp_row + HPCC_LP_LIVE_OFFSET] + int_slot * entry_words;
            ulong hops = tcp_state[src_off + 1];
            if (!hpcc_live_int_insert_words(
                    node, feedback_payload, hops, src_off + 2, params, tcp_state)) {
                set_semantic_error(error, 87, node);
                return false;
            }
        }
#endif
    }
#if DAYS_HPCC
    if (is_hpcc) {
        hpcc_live_int_delete_at(node, int_slot, params, tcp_state);
    }
#endif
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
    ulong packet[EVENT_WORDS];
    roce_receiver_packet(
        packet, now, feedback_payload, flow, reply_size, reply_kind, reply_m0, reply_m1, reply_m2);
#if DAYS_SPRAY
    packet[PK_KIND] |= event[PK_KIND] & (PK_SPRAY_VALID | PK_SPRAY_MASK);
#endif
    if (!source_queue_insert(node, packet, error, params, queue_meta, queue_records) ||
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

#if DAYS_SWIFT
// Exact 128-bit by 64-bit unsigned floor division: returns NONE iff quotient >= 2^64 or divisor == 0.
// Scalar-only signature so Apple's Metal backend keeps a single outlined copy without thread-pointer spills.
[[gnu::noinline]] ulong swift_u128_div_u64(ulong hi, ulong lo, ulong divisor) {
    if (divisor == 0 || hi >= divisor) {
        return NONE;
    }
    if (hi == 0) {
        return lo / divisor;
    }
    ulong q = 0;
    ulong r = hi;
    for (int bit = 63; bit >= 0; --bit) {
        bool carry = (r >> 63) != 0;
        ulong shifted = (r << 1) | ((lo >> uint(bit)) & 1ul);
        if (carry || shifted >= divisor) {
            shifted -= divisor;
            q |= 1ul << uint(bit);
        }
        r = shifted;
    }
    return q;
}

inline ulong swift_div_ceil_u64(ulong a, ulong b) {
    if (a == 0 || b == 0) {
        return 0;
    }
    return (a - 1) / b + 1;
}

inline ulong swift_clamp_u64(ulong x, ulong lo, ulong hi) {
    if (x < lo) {
        return lo;
    }
    return x > hi ? hi : x;
}

inline ulong swift_packet_size(ulong mtu, ulong total, ulong psn) {
    ulong remaining = total - psn;
    return mtu < remaining ? mtu : remaining;
}

inline bool swift_aligned(ulong mtu, ulong total, ulong pos) {
    return mtu > 0 && pos <= total && (pos == total || (pos % mtu) == 0);
}

inline ulong swift_ema_u64(ulong old_val, ulong sample, ulong alpha) {
    ulong one_minus = SWIFT_Q16 - alpha;
    ulong a_lo = one_minus * old_val;
    ulong a_hi = mulhi(one_minus, old_val);
    ulong b_lo = alpha * sample;
    ulong b_hi = mulhi(alpha, sample);
    ulong s_lo = a_lo + b_lo;
    ulong s_hi = a_hi + b_hi + (s_lo < a_lo ? 1ul : 0ul);
    return (s_lo >> 16) | (s_hi << 48);
}

inline void swift_ema_u128(
    ulong old_lo,
    ulong old_hi,
    ulong sample_lo,
    ulong sample_hi,
    ulong alpha,
    thread ulong &out_lo,
    thread ulong &out_hi
) {
    ulong one_minus = SWIFT_Q16 - alpha;
    ulong a_lo, a_hi, b_lo, b_hi, s_lo, s_hi;
    u128_mul_u64(old_lo, old_hi, one_minus, a_lo, a_hi);
    u128_mul_u64(sample_lo, sample_hi, alpha, b_lo, b_hi);
    u128_add(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi);
    out_lo = (s_lo >> 16) | (s_hi << 48);
    out_hi = s_hi >> 16;
}

inline ulong swift_pack_ack_meta(ulong time_or_turn, ulong level, bool departed) {
    return (time_or_turn & SWIFT_TIME_MASK) |
        ((level & SWIFT_LEVEL_MASK) << SWIFT_LEVEL_SHIFT) |
        (departed ? SWIFT_DEPARTED_BIT : 0ul);
}

[[gnu::noinline]] ulong swift_quantize_pool_u128(ulong ema_lo, ulong ema_hi, ulong cap) {
    if (cap == 0) {
        return 0;
    }
    // den = cap * 2048 = cap << 11. Quotient is clamped to 0..=31 (5 bits).
    ulong rem_lo = ema_lo;
    ulong rem_hi = ema_hi;
    ulong q = 0;
    for (int bit = 4; bit >= 0; --bit) {
        uint sh = uint(bit) + 11u;
        ulong sub_lo = cap << sh;
        ulong sub_hi = cap >> (64u - sh);
        if (u128_at_least(rem_lo, rem_hi, sub_lo, sub_hi)) {
            u128_sub(rem_lo, rem_hi, sub_lo, sub_hi, rem_lo, rem_hi);
            q |= 1ul << uint(bit);
        }
    }
    return q;
}

inline ulong swift_rx_buffer_level(const device ulong *record) {
    ulong pkts = swift_quantize_pool_u128(record[SW_EMA_PACKETS], 0, record[SW_RX_PACKETS]);
    ulong bytes = swift_quantize_pool_u128(
        record[SW_EMA_BYTES_LO], record[SW_EMA_BYTES_HI], record[SW_RX_BYTES]);
    return pkts >= bytes ? pkts : bytes;
}

inline ulong swift_octave_of(ulong w) {
    ulong x = w;
    ulong e = 0;
    if (x >= (1ul << 16)) { x >>= 16; e += 16; }
    if (x >= (1ul << 8)) { x >>= 8; e += 8; }
    if (x >= (1ul << 4)) { x >>= 4; e += 4; }
    if (x >= (1ul << 2)) { x >>= 2; e += 2; }
    if (x >= (1ul << 1)) { e += 1; }
    return e > 31 ? 31 : e;
}

inline ulong swift_mantissa_of(ulong w, ulong e) {
    if (e < 2) {
        if (e == 0) {
            return 0;
        }
        return w >= 2 ? (w - 2) : 0;
    }
    return (w >> (e - 2)) & 3ul;
}

inline ulong swift_scale_bin(ulong w, ulong w_min, ulong w_max) {
    if (w <= w_min) {
        return 0;
    }
    if (w >= w_max) {
        return 129;
    }
    ulong e = swift_octave_of(w);
    ulong q = swift_mantissa_of(w, e);
    return 1 + 4 * e + q;
}

inline ulong swift_fabric_delay_target(
    const device ulong *row,
    const device ulong *tcp_state
) {
    ulong w_max = row[G_SWIFT_MAX_CWND] * SWIFT_Q16;
    ulong scale_offset = row[G_SWIFT_SCALE_OFFSET];
    ulong flow_adder = scale_offset == NONE
        ? 0
        : tcp_state[scale_offset + swift_scale_bin(row[G_SWIFT_FCWND], row[G_SWIFT_MIN_CWND], w_max)];
    ulong hops = row[G_SWIFT_HOPS_TARGET] & 0xfffffffful;
    return row[G_SWIFT_BASE_TARGET] + row[G_SWIFT_HOP_NS] * hops + flow_adder;
}

inline bool swift_has_rtt_elapsed(ulong marker_ns, ulong now_ns, ulong rtt_ns) {
    return now_ns >= marker_ns && (now_ns - marker_ns) >= rtt_ns;
}

inline ulong swift_update_time_marker(ulong marker_ns, ulong now_ns, ulong rtt_ns) {
    if (now_ns >= marker_ns && (now_ns - marker_ns) > rtt_ns) {
        return now_ns - rtt_ns;
    }
    return marker_ns;
}

inline ulong swift_effective_cwnd(const device ulong *row) {
    ulong f = row[G_SWIFT_FCWND];
    ulong n = row[G_SWIFT_NCWND];
    return f <= n ? f : n;
}

inline bool swift_window_open(const device ulong *row) {
    ulong eff = swift_effective_cwnd(row);
    ulong allowed = eff / SWIFT_Q16;
    if (allowed < 1) {
        allowed = 1;
    }
    ulong next_psn = row[G_SWIFT_NEXT_PSN];
    ulong snd_una = row[G_SWIFT_SND_UNA];
    ulong in_flight_bytes = next_psn >= snd_una ? (next_psn - snd_una) : 0;
    ulong in_flight = swift_div_ceil_u64(in_flight_bytes, row[G_SWIFT_MTU]);
    return in_flight < allowed;
}

inline bool swift_first_permitted_send(
    const device ulong *row,
    ulong now_ns,
    thread ulong &permitted
) {
    if ((row[G_SWIFT_STATE] & SWIFT_STATE_HAS_SENT_BIT) != 0 && row[G_SWIFT_IPG] > 0) {
        ulong due;
        if (!checked_add(row[G_SWIFT_LAST_SEND], row[G_SWIFT_IPG], due)) {
            return false;
        }
        permitted = now_ns >= due ? now_ns : due;
        return true;
    }
    permitted = now_ns;
    return true;
}

inline bool swift_compute_ipg(ulong cwnd_q16, ulong rtt_ns, thread ulong &ipg) {
    if (cwnd_q16 >= SWIFT_Q16 || rtt_ns == 0) {
        ipg = 0;
        return true;
    }
    ulong num_lo = rtt_ns << 16;
    ulong num_hi = rtt_ns >> 48;
    ulong nm1_lo = num_lo - 1;
    ulong nm1_hi = num_hi - (num_lo == 0 ? 1ul : 0ul);
    ulong q = swift_u128_div_u64(nm1_hi, nm1_lo, cwnd_q16);
    if (q == NONE) {
        return false;
    }
    ipg = q + 1;
    return true;
}

inline void swift_token_packet(ulong payload, ulong flow, ulong kind, thread ulong *packet) {
    packet_clear(packet);
    packet[PK_ID] = payload;
    packet[PK_FLOW] = flow;
    packet[PK_KIND] = kind;
}

[[gnu::noinline]] bool swift_emit_timers(
    ulong node,
    const thread ulong *event,
    const device ulong *row,
    ulong flow,
    bool emit_tick,
    bool emit_timeout,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong token[EVENT_WORDS];
    swift_token_packet(row[G_PAYLOAD], flow, SWIFT_PACING_TIMER_PACKET, token);
    if (emit_tick && !emit_child(
            node, event, node, PACING_TIMER, row[G_DEPARTURE], token, error, params, node_state,
            fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
            tcp_state)) {
        return false;
    }
    return !emit_timeout || emit_child(
        node, event, node, RETRANSMISSION_TIMEOUT, row[G_SWIFT_RTO_DEADLINE], token, error,
        params, node_state, fel_meta, fel_records, remote_meta, remote_staging, stream_state,
        stream_records, tcp_state);
}

inline bool swift_maybe_schedule_pace(
    device ulong *row,
    ulong now_ns,
    ulong stop_time_ns,
    thread bool &emit_tick
) {
    emit_tick = false;
    ulong state = row[G_SWIFT_STATE];
    if ((state & SWIFT_STATE_PACER_ARMED_BIT) != 0) {
        row[G_STATUS] = row[G_SWIFT_SND_UNA] >= row[G_SWIFT_TOTAL] ? 2 : 0;
        return true;
    }
    if (row[G_SWIFT_SND_UNA] >= row[G_SWIFT_TOTAL]) {
        row[G_SWIFT_STATE] = state & ~SWIFT_STATE_PAUSE_PARKED_BIT;
        row[G_STATUS] = 2;
        return true;
    }
    if ((state & SWIFT_STATE_PAUSE_PARKED_BIT) != 0 ||
        row[G_SWIFT_NEXT_PSN] >= row[G_SWIFT_TOTAL] ||
        !swift_window_open(row)) {
        row[G_STATUS] = 1;
        return true;
    }
    ulong target;
    if (!swift_first_permitted_send(row, now_ns, target)) {
        return false;
    }
    row[G_DEPARTURE] = target;
    if (target > stop_time_ns) {
        row[G_STATUS] = 3;
        return true;
    }
    row[G_SWIFT_STATE] = state | SWIFT_STATE_PACER_ARMED_BIT;
    row[G_STATUS] = 0;
    emit_tick = true;
    return true;
}

inline bool swift_stamp_tx_ready(
    thread ulong *selected,
    ulong now_ns,
    thread bool &stamped
) {
    stamped = false;
    ulong kind = selected[PK_KIND] & PK_KIND_MASK;
    if (kind == SWIFT_DATA_PACKET) {
        if ((selected[PK_META_2] & 2ul) != 0 || now_ns > SWIFT_MAX_TIME_NS) {
            return false;
        }
        selected[PK_META_1] = now_ns;
        selected[PK_META_2] |= 2ul;
        stamped = true;
        return true;
    }
    if (kind == SWIFT_ACK_PACKET || kind == SWIFT_NACK_PACKET ||
        kind == SWIFT_RESOURCE_NACK_PACKET) {
        ulong meta = selected[PK_META_2];
        if ((meta & SWIFT_META_RESERVED_MASK) != 0 || (meta & SWIFT_DEPARTED_BIT) != 0) {
            return false;
        }
        ulong t2 = meta & SWIFT_TIME_MASK;
        if (now_ns < t2 || now_ns > SWIFT_MAX_TIME_NS) {
            return false;
        }
        ulong turnaround = now_ns - t2;
        if (turnaround > SWIFT_MAX_TIME_NS) {
            return false;
        }
        ulong level = (meta >> SWIFT_LEVEL_SHIFT) & SWIFT_LEVEL_MASK;
        selected[PK_META_2] = swift_pack_ack_meta(turnaround, level, true);
        stamped = true;
        return true;
    }
    return true;
}

[[gnu::noinline]] bool swift_pacing_tick(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *scheduler_state,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || row[G_VALID] == 0 || row[G_OWNER] != node ||
        row[G_KIND] != GENERATOR_KIND_SWIFT ||
        (row[G_SWIFT_STATE] & SWIFT_STATE_PACER_ARMED_BIT) == 0 ||
        row[G_PAYLOAD] != event[E_PAYLOAD] || row[G_DEPARTURE] != event[E_TIME] ||
        event[E_TIME] > SWIFT_MAX_TIME_NS) {
        set_semantic_error(error, 80, node);
        return false;
    }
    ulong now = event[E_TIME];
    ulong total = row[G_SWIFT_TOTAL];
    row[G_SWIFT_STATE] &= ~SWIFT_STATE_PACER_ARMED_BIT;
    if (row[G_SWIFT_SND_UNA] >= total) {
        row[G_SWIFT_STATE] &= ~SWIFT_STATE_PAUSE_PARKED_BIT;
        row[G_STATUS] = 2;
        ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        return true;
    }
    if (row[G_SWIFT_NEXT_PSN] >= total) {
        row[G_STATUS] = 1;
        ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        return true;
    }
    ulong pfc_row = pfc_queue_row(node, params, scheduler_state);
    if (pfc_row != NONE &&
        pfc_priority_paused(
            pfc_row, pfc_flow_data_class(flow, params, scheduler_state), scheduler_state)) {
        row[G_SWIFT_STATE] |= SWIFT_STATE_PAUSE_PARKED_BIT;
        row[G_STATUS] = 1;
        pfc_mark_parked(pfc_row, flow, params, scheduler_state);
        ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        return true;
    }
#if DAYS_CREDIT
    ulong credit_row = credit_queue_row(node, params, scheduler_state);
    if (credit_row != NONE) {
        ulong needed = credit_packet_units(
            swift_packet_size(row[G_SWIFT_MTU], total, row[G_SWIFT_NEXT_PSN]),
            scheduler_state[credit_row + CR_UNIT_BYTES]);
        if (scheduler_state[credit_row + CR_AVAILABLE_CREDITS] < needed) {
            row[G_SWIFT_STATE] |= SWIFT_STATE_PAUSE_PARKED_BIT;
            row[G_STATUS] = 1;
            credit_mark_parked(credit_row, flow, params, scheduler_state);
            ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
            row[G_OUTSTANDING] = outstanding;
            row[G_UNACKNOWLEDGED] = outstanding;
            return true;
        }
    }
#endif
    if (!swift_window_open(row)) {
        row[G_STATUS] = 1;
        ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        return true;
    }
    ulong permitted;
    if (!swift_first_permitted_send(row, now, permitted)) {
        set_semantic_error(error, 81, node);
        return false;
    }
    if (now < permitted) {
        row[G_DEPARTURE] = permitted;
        ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        if (permitted > params[P_STOP_TIME]) {
            row[G_STATUS] = 3;
            return true;
        }
        row[G_SWIFT_STATE] |= SWIFT_STATE_PACER_ARMED_BIT;
        row[G_STATUS] = 0;
        return swift_emit_timers(
            node, event, row, flow, true, false, error, params, node_state, fel_meta, fel_records,
            remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }

    ulong psn = row[G_SWIFT_NEXT_PSN];
    ulong size = swift_packet_size(row[G_SWIFT_MTU], total, psn);
    bool retransmission = psn < row[G_BYTES];
    bool outstanding_before = row[G_SWIFT_SND_UNA] < row[G_BYTES];
    ulong next_psn = psn + size;
    if (!retransmission) {
        if (row[G_PACKETS] == NONE) {
            set_semantic_error(error, 81, node);
            return false;
        }
        row[G_BYTES] = next_psn;
        row[G_PACKETS] += 1;
    }
    bool emit_timeout = false;
    if (row[G_SWIFT_RTO] > 0 && !outstanding_before) {
        ulong deadline;
        if (!checked_add(now, row[G_SWIFT_RTO], deadline)) {
            set_semantic_error(error, 81, node);
            return false;
        }
        row[G_SWIFT_RTO_DEADLINE] = deadline;
        emit_timeout = true;
    }
    row[G_SWIFT_NEXT_PSN] = next_psn;
    row[G_SWIFT_LAST_SEND] = now;
    row[G_SWIFT_STATE] |= SWIFT_STATE_HAS_SENT_BIT;
    bool emit_tick = false;
    if (!swift_maybe_schedule_pace(row, now, params[P_STOP_TIME], emit_tick)) {
        set_semantic_error(error, 81, node);
        return false;
    }
    ulong payload = 0;
    if (!allocate_tcp_payload(node, node_state, params, payload) ||
        node_state[node_base + N_COUNTER_0] == NONE) {
        set_semantic_error(error, 82, node);
        return false;
    }
    node_state[node_base + N_COUNTER_0] += 1;
    ulong outstanding = row[G_BYTES] - row[G_SWIFT_SND_UNA];
    row[G_OUTSTANDING] = outstanding;
    row[G_UNACKNOWLEDGED] = outstanding;

    if (!swift_emit_timers(
            node, event, row, flow, emit_tick, emit_timeout, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state)) {
        return false;
    }
    ulong data[EVENT_WORDS];
    packet_clear(data);
    data[E_TIME] = now;
    data[E_PHASE] = 1;
    data[PK_ID] = payload;
    data[PK_FLOW] = flow;
    data[PK_SIZE] = size;
    data[PK_KIND] = SWIFT_DATA_PACKET;
    data[PK_META_0] = psn;
    data[PK_META_1] = now;
    data[PK_META_2] = retransmission ? 1ul : 0ul;
    if (!source_queue_insert(node, data, error, params, queue_meta, queue_records) ||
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

[[gnu::noinline]] bool swift_feedback_arrival(
    ulong node,
    const thread ulong *event,
    ulong fb_kind,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS] != node ||
        row[G_VALID] == 0 || row[G_OWNER] != node || row[G_KIND] != GENERATOR_KIND_SWIFT ||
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
    ulong meta = event[PK_META_2];
    if ((meta & SWIFT_META_RESERVED_MASK) != 0 || (meta & SWIFT_DEPARTED_BIT) == 0) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong t1 = event[PK_META_1];
    if (t1 > now || now > SWIFT_MAX_TIME_NS) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong rtt = now - t1;
    ulong turnaround = meta & SWIFT_TIME_MASK;
    if (turnaround > rtt) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong rx_level = (meta >> SWIFT_LEVEL_SHIFT) & SWIFT_LEVEL_MASK;
    if (rx_level > 31) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong acknowledgment = event[PK_META_0];
    ulong total = row[G_SWIFT_TOTAL];
    ulong mtu = row[G_SWIFT_MTU];
    ulong bytes_emitted = row[G_BYTES];
    if (acknowledgment > bytes_emitted || !swift_aligned(mtu, total, acknowledgment)) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong old_una = row[G_SWIFT_SND_UNA];
    if (old_una >= total || acknowledgment < old_una) {
        return true;
    }
    ulong fabric_delay = rtt - turnaround;
    ulong maxcut_ema = row[G_SWIFT_MAXCUT_EMA];
    ulong max_cut = maxcut_ema & 0xfffffffful;
    ulong ema_q16 = maxcut_ema >> 32;
    ulong state = row[G_SWIFT_STATE];
    if ((state & SWIFT_STATE_HAS_SAMPLE_BIT) == 0) {
        row[G_SWIFT_SRTT] = rtt;
        row[G_SWIFT_SDELAY] = fabric_delay;
        state |= SWIFT_STATE_HAS_SAMPLE_BIT;
    } else {
        row[G_SWIFT_SRTT] = swift_ema_u64(row[G_SWIFT_SRTT], rtt, ema_q16);
        row[G_SWIFT_SDELAY] = swift_ema_u64(row[G_SWIFT_SDELAY], fabric_delay, ema_q16);
    }
    // Clear in_retransmit and retransmit_count (low 32 bits).
    state = (state & ~0xfffffffful) & ~SWIFT_STATE_IN_RETRANSMIT_BIT;
    row[G_SWIFT_STATE] = state;

    bool is_nack = fb_kind != SWIFT_ACK_PACKET;
    ulong new_una = acknowledgment >= old_una ? acknowledgment : old_una;
    ulong num_acked = new_una > old_una ? swift_div_ceil_u64(new_una - old_una, mtu) : 0;
    bool fresh = acknowledgment > old_una || (is_nack && acknowledgment == old_una);
    bool outstanding_before = old_una < bytes_emitted;
    if (fresh) {
        row[G_SWIFT_SND_UNA] = new_una;
        if (is_nack) {
            row[G_SWIFT_NEXT_PSN] = new_una;
        } else if (row[G_SWIFT_NEXT_PSN] < new_una) {
            row[G_SWIFT_NEXT_PSN] = new_una;
        }
    }
    bool emit_timeout = false;
    if (fresh && row[G_SWIFT_RTO] > 0) {
        if (outstanding_before && !heap_remove_timer(
                node, flow, row[G_PAYLOAD], row[G_SWIFT_RTO_DEADLINE], error, params,
                fel_meta, fel_records, stream_state, tcp_state)) {
            return false;
        }
        if (row[G_SWIFT_SND_UNA] < bytes_emitted) {
            ulong deadline;
            if (!checked_add(now, row[G_SWIFT_RTO], deadline)) {
                set_semantic_error(error, 84, node);
                return false;
            }
            row[G_SWIFT_RTO_DEADLINE] = deadline;
            emit_timeout = true;
        } else {
            row[G_SWIFT_RTO_DEADLINE] = 0;
        }
    }
    if (row[G_SWIFT_SND_UNA] >= total) {
        row[G_SWIFT_STATE] &= ~SWIFT_STATE_PAUSE_PARKED_BIT;
        row[G_STATUS] = 2;
        ulong outstanding = bytes_emitted - row[G_SWIFT_SND_UNA];
        row[G_OUTSTANDING] = outstanding;
        row[G_UNACKNOWLEDGED] = outstanding;
        return swift_emit_timers(
            node, event, row, flow, false, emit_timeout, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }

    // Fabric window update.
    ulong w_min = row[G_SWIFT_MIN_CWND];
    ulong w_max = row[G_SWIFT_MAX_CWND] * SWIFT_Q16;
    ulong ai_beta = row[G_SWIFT_AI_BETA];
    ulong ai_q16 = ai_beta & 0xfffffffful;
    ulong beta_q16 = ai_beta >> 32;
    ulong fprev = row[G_SWIFT_FCWND];
    ulong target = swift_fabric_delay_target(row, tcp_state);
    ulong sdelay = row[G_SWIFT_SDELAY];
    ulong fraw;
    if (sdelay <= target) {
        if (fprev >= SWIFT_Q16) {
            ulong p_lo = ai_q16 * num_acked;
            ulong p_hi = mulhi(ai_q16, num_acked);
            ulong num_lo = p_lo << 16;
            ulong num_hi = (p_hi << 16) | (p_lo >> 48);
            ulong inc = (p_hi >> 48) != 0 ? NONE : swift_u128_div_u64(num_hi, num_lo, fprev);
            fraw = inc == NONE ? w_max : saturating_add_u64(fprev, inc);
        } else {
            ulong p_hi = mulhi(ai_q16, num_acked);
            ulong p_lo = ai_q16 * num_acked;
            fraw = p_hi != 0 ? w_max : saturating_add_u64(fprev, p_lo);
        }
    } else if (swift_has_rtt_elapsed(row[G_SWIFT_FABRIC_MARKER], now, rtt)) {
        ulong excess = sdelay - target;
        ulong b_lo = beta_q16 * excess;
        ulong b_hi = mulhi(beta_q16, excess);
        ulong cut_q16 = swift_u128_div_u64(b_hi, b_lo, sdelay);
        ulong eff_cut = cut_q16 <= max_cut ? cut_q16 : max_cut;
        ulong factor = SWIFT_Q16 - eff_cut;
        fraw = (fprev * factor) >> 16;
    } else {
        fraw = fprev;
    }
    ulong fcwnd_next = swift_clamp_u64(fraw, w_min, w_max);
    ulong fmarker_next = (fcwnd_next < fprev || fcwnd_next == w_min)
        ? now
        : swift_update_time_marker(row[G_SWIFT_FABRIC_MARKER], now, rtt);
    // A loss cuts the window by max_cut, at most once per RTT, as the first timeout does.
    if (fb_kind == SWIFT_NACK_PACKET && swift_has_rtt_elapsed(fmarker_next, now, rtt)) {
        fcwnd_next = swift_clamp_u64((fcwnd_next * (SWIFT_Q16 - max_cut)) >> 16, w_min, w_max);
        fmarker_next = now;
    }

    // NIC window update.
    ulong nprev = row[G_SWIFT_NCWND];
    bool ndir_dec = (state & SWIFT_STATE_NIC_DECREASE_BIT) != 0;
    ulong ncwnd_next = nprev;
    bool ndir_next = ndir_dec;
    ulong nmarker_next = row[G_SWIFT_NIC_MARKER];
    if (fb_kind == SWIFT_RESOURCE_NACK_PACKET) {
        if (!ndir_dec || swift_has_rtt_elapsed(row[G_SWIFT_NIC_MARKER], now, rtt)) {
            ulong factor = SWIFT_Q16 - max_cut;
            ulong nraw = (nprev * factor) >> 16;
            ncwnd_next = swift_clamp_u64(nraw, w_min, w_max);
            ndir_next = true;
            nmarker_next = now;
        }
    } else {
        ulong rx_target = (row[G_SWIFT_HOPS_TARGET] >> 32) & 0xfful;
        ulong nraw;
        if (rx_level < rx_target) {
            if (ndir_dec || swift_has_rtt_elapsed(row[G_SWIFT_NIC_MARKER], now, rtt)) {
                ndir_next = false;
                nraw = nprev + ai_q16;
            } else {
                nraw = nprev;
            }
        } else if (swift_has_rtt_elapsed(row[G_SWIFT_NIC_MARKER], now, rtt)) {
            ulong rx_delta = rx_level - rx_target;
            ulong cut_q16 = (SWIFT_Q16 * rx_delta) / rx_level;
            ulong eff_cut = cut_q16 <= max_cut ? cut_q16 : max_cut;
            ulong factor = SWIFT_Q16 - eff_cut;
            ndir_next = true;
            nraw = (nprev * factor) >> 16;
        } else {
            nraw = nprev;
        }
        ncwnd_next = swift_clamp_u64(nraw, w_min, w_max);
        if (ncwnd_next < nprev || ncwnd_next == w_min ||
            ncwnd_next > nprev || ncwnd_next == w_max) {
            nmarker_next = now;
        } else {
            nmarker_next = swift_update_time_marker(row[G_SWIFT_NIC_MARKER], now, rtt);
        }
    }

    ulong eff = fcwnd_next <= ncwnd_next ? fcwnd_next : ncwnd_next;
    ulong ipg;
    if (!swift_compute_ipg(eff, rtt, ipg)) {
        set_semantic_error(error, 84, node);
        return false;
    }
    row[G_SWIFT_FCWND] = fcwnd_next;
    row[G_SWIFT_FABRIC_MARKER] = fmarker_next;
    row[G_SWIFT_NCWND] = ncwnd_next;
    row[G_SWIFT_NIC_MARKER] = nmarker_next;
    row[G_SWIFT_IPG] = ipg;
    if (ndir_next) {
        row[G_SWIFT_STATE] |= SWIFT_STATE_NIC_DECREASE_BIT;
    } else {
        row[G_SWIFT_STATE] &= ~SWIFT_STATE_NIC_DECREASE_BIT;
    }

    bool emit_tick = false;
    if (!swift_maybe_schedule_pace(row, now, params[P_STOP_TIME], emit_tick)) {
        set_semantic_error(error, 84, node);
        return false;
    }
    ulong outstanding = bytes_emitted - row[G_SWIFT_SND_UNA];
    row[G_OUTSTANDING] = outstanding;
    row[G_UNACKNOWLEDGED] = outstanding;
    return swift_emit_timers(
        node, event, row, flow, emit_tick, emit_timeout, error, params, node_state, fel_meta,
        fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

[[gnu::noinline]] bool swift_timeout(
    ulong node,
    const thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
    ulong now = event[E_TIME];
    bool armed = row[G_OWNER] == node && row[G_SWIFT_RTO] != 0 &&
        row[G_SWIFT_SND_UNA] < row[G_BYTES] && row[G_SWIFT_RTO_DEADLINE] == now &&
        row[G_PAYLOAD] == event[E_PAYLOAD];
    bool owned = popped_timer_owner != NONE && popped_timer_owner == flow;
    if (armed != owned) {
        set_semantic_error(error, 61, node);
        return false;
    }
    if (!armed) {
        return true;
    }
    if (now > SWIFT_MAX_TIME_NS) {
        set_semantic_error(error, 85, node);
        return false;
    }
    ulong state = row[G_SWIFT_STATE];
    ulong retx_count;
    if ((state & SWIFT_STATE_IN_RETRANSMIT_BIT) == 0) {
        retx_count = 1;
    } else {
        ulong prev_count = state & 0xfffffffful;
        retx_count = prev_count < 0xfffffffful ? prev_count + 1 : 0xfffffffful;
    }
    ulong srtt = row[G_SWIFT_SRTT];
    ulong w_min = row[G_SWIFT_MIN_CWND];
    ulong w_max = row[G_SWIFT_MAX_CWND] * SWIFT_Q16;
    ulong max_cut = row[G_SWIFT_MAXCUT_EMA] & 0xfffffffful;
    ulong fcwnd_next = row[G_SWIFT_FCWND];
    ulong fmarker_next = row[G_SWIFT_FABRIC_MARKER];
    if (retx_count == 1 && swift_has_rtt_elapsed(fmarker_next, now, srtt)) {
        ulong factor = SWIFT_Q16 - max_cut;
        ulong raw = (fcwnd_next * factor) >> 16;
        fcwnd_next = swift_clamp_u64(raw, w_min, w_max);
        fmarker_next = now;
    } else if (retx_count >= SWIFT_RETRANSMIT_LIMIT) {
        fcwnd_next = w_min;
        fmarker_next = now;
    }
    if ((srtt >> 63) != 0) {
        set_semantic_error(error, 85, node);
        return false;
    }
    ulong scaled_rtt = srtt * SWIFT_RETRANSMIT_TIMEOUT_SCALAR;
    ulong rto_next = scaled_rtt >= row[G_SWIFT_MIN_RTO] ? scaled_rtt : row[G_SWIFT_MIN_RTO];
    ulong deadline_next;
    if (!checked_add(now, rto_next, deadline_next)) {
        set_semantic_error(error, 85, node);
        return false;
    }
    ulong eff = fcwnd_next <= row[G_SWIFT_NCWND] ? fcwnd_next : row[G_SWIFT_NCWND];
    ulong ipg;
    if (!swift_compute_ipg(eff, srtt, ipg)) {
        set_semantic_error(error, 85, node);
        return false;
    }
    row[G_SWIFT_NEXT_PSN] = row[G_SWIFT_SND_UNA];
    row[G_SWIFT_RTO] = rto_next;
    row[G_SWIFT_RTO_DEADLINE] = deadline_next;
    row[G_SWIFT_FCWND] = fcwnd_next;
    row[G_SWIFT_FABRIC_MARKER] = fmarker_next;
    row[G_SWIFT_IPG] = ipg;
    row[G_SWIFT_STATE] = (state & ~0xfffffffful) | retx_count | SWIFT_STATE_IN_RETRANSMIT_BIT;
    bool emit_tick = false;
    if (!swift_maybe_schedule_pace(row, now, params[P_STOP_TIME], emit_tick)) {
        set_semantic_error(error, 85, node);
        return false;
    }
    return swift_emit_timers(
        node, event, row, flow, emit_tick, true, error, params, node_state, fel_meta, fel_records,
        remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

[[gnu::noinline]] bool swift_data_arrival(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong flow = event[PK_FLOW];
    const device ulong *receiver_row =
        tcp_state + params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS + 1] != node ||
        receiver_row[0] != SWIFT_RECEIVER_MARKER ||
        node_state[node_base + N_COUNTER_2] == NONE) {
        set_semantic_error(error, 86, node);
        return false;
    }
    device ulong *record = tcp_state + receiver_row[1];
    ulong now = event[E_TIME];
    ulong psn = event[PK_META_0];
    ulong t1 = event[PK_META_1];
    ulong size = event[PK_SIZE];
    ulong end;
    if ((event[PK_META_2] & 2ul) == 0 || t1 > now || now > SWIFT_MAX_TIME_NS ||
        size == 0 || !checked_add(psn, size, end) || end > record[SW_TOTAL]) {
        set_semantic_error(error, 86, node);
        return false;
    }
    ulong rx_packets = record[SW_RX_PACKETS];
    ulong rx_bytes = record[SW_RX_BYTES];
    ulong used_packets = record[SW_USED_PACKETS];
    ulong used_bytes = record[SW_USED_BYTES];
    bool pkts_full = used_packets >= rx_packets;
    bool bytes_full = used_bytes > rx_bytes || (rx_bytes - used_bytes) < size;

    bool sends_feedback = false;
    ulong fb_kind = SWIFT_ACK_PACKET;
    bool emit_drain = false;
    ulong drain_ns = 0;

    if (pkts_full || bytes_full) {
        record[SW_SINCE_ACK] = 0;
        sends_feedback = true;
        fb_kind = SWIFT_RESOURCE_NACK_PACKET;
    } else {
        ulong service_ns;
        if (!serialization_ns(size, record[SW_RX_SERVICE_BPS], service_ns)) {
            set_semantic_error(error, 86, node);
            return false;
        }
        ulong last_finish = record[SW_LAST_FINISH];
        ulong start_ns = now >= last_finish ? now : last_finish;
        ulong finish_ns;
        if (!checked_add(start_ns, service_ns, finish_ns)) {
            set_semantic_error(error, 86, node);
            return false;
        }
        ulong ring_state = record[SW_RING_STATE];
        ulong ring_head = ring_state & 0xfffffffful;
        ulong ring_len = ring_state >> 32;
        if (rx_packets == 0 || ring_len >= rx_packets || ring_head >= rx_packets) {
            set_semantic_error(error, 86, node);
            return false;
        }
        ulong tail = ring_head + ring_len;
        if (tail >= rx_packets) {
            tail -= rx_packets;
        }
        ulong slot_off = SWIFT_RECEIVER_HEADER_WORDS + tail * 2;
        record[slot_off] = finish_ns;
        record[slot_off + 1] = size;
        ring_len += 1;
        record[SW_RING_STATE] = ring_head | (ring_len << 32);
        used_packets += 1;
        used_bytes += size;
        record[SW_USED_PACKETS] = used_packets;
        record[SW_USED_BYTES] = used_bytes;
        record[SW_LAST_FINISH] = finish_ns;
        ulong ema_q16 = record[SW_CONFIG_PACKED] & 0xfffffffful;
        record[SW_EMA_PACKETS] = swift_ema_u64(
            record[SW_EMA_PACKETS], used_packets * SWIFT_Q16, ema_q16);
        ulong ema_b_lo, ema_b_hi;
        swift_ema_u128(
            record[SW_EMA_BYTES_LO], record[SW_EMA_BYTES_HI],
            used_bytes << 16, used_bytes >> 48, ema_q16, ema_b_lo, ema_b_hi);
        record[SW_EMA_BYTES_LO] = ema_b_lo;
        record[SW_EMA_BYTES_HI] = ema_b_hi;
        if ((record[SW_FLAGS] & SW_FLAG_DRAIN_ARMED) == 0 && finish_ns <= params[P_STOP_TIME]) {
            record[SW_FLAGS] |= SW_FLAG_DRAIN_ARMED;
            emit_drain = true;
            drain_ns = finish_ns;
        }

        ulong expected = record[SW_EXPECTED];
        if (psn == expected) {
            expected += size;
            record[SW_EXPECTED] = expected;
            record[SW_SINCE_ACK] += 1;
            if (record[SW_SINCE_ACK] >= record[SW_ACK_EVERY] || expected == record[SW_TOTAL]) {
                sends_feedback = true;
                fb_kind = SWIFT_ACK_PACKET;
            }
        } else if (psn < expected) {
            if ((record[SW_CONFIG_PACKED] >> 32) != 0) {
                sends_feedback = true;
                fb_kind = SWIFT_ACK_PACKET;
            }
        } else {
            bool admitted = (record[SW_FLAGS] & SW_FLAG_LAST_NACK) == 0 ||
                record[SW_NACK_PSN] != expected;
            if (!admitted) {
                ulong earliest;
                if (checked_add(record[SW_NACK_TIME], record[SW_NACK_INTERVAL], earliest)) {
                    admitted = now >= earliest;
                }
            }
            if (admitted) {
                record[SW_FLAGS] |= SW_FLAG_LAST_NACK;
                record[SW_NACK_PSN] = expected;
                record[SW_NACK_TIME] = now;
                sends_feedback = true;
                fb_kind = SWIFT_NACK_PACKET;
            }
        }
        if (sends_feedback) {
            record[SW_SINCE_ACK] = 0;
        }
    }

    node_state[node_base + N_COUNTER_2] += 1;
    ulong feedback_payload = 0;
    if (sends_feedback && (!allocate_tcp_payload(node, node_state, params, feedback_payload) ||
            node_state[node_base + N_COUNTER_0] == NONE)) {
        set_semantic_error(error, 87, node);
        return false;
    }
    if (sends_feedback) {
        node_state[node_base + N_COUNTER_0] += 1;
    }
    bool schedule_ready = sends_feedback &&
        node_state[node_base + N_SERVICE_VALID] == 0 &&
        node_state[node_base + N_READY_PENDING] == 0;
    if (schedule_ready) {
        node_state[node_base + N_READY_PENDING] = 1;
    }
    if (!record_arrival(
            node, event, 2, error, params, summary, observation_meta, observed, arrivals)) {
        return false;
    }
    if (sends_feedback) {
        ulong level = swift_rx_buffer_level(record);
        ulong packet[EVENT_WORDS];
        packet_clear(packet);
        packet[E_TIME] = now;
        packet[E_PHASE] = 1;
        packet[PK_ID] = feedback_payload;
        packet[PK_FLOW] = flow;
        packet[PK_SIZE] = record[SW_ACK_SIZE];
        packet[PK_KIND] = fb_kind;
        packet[PK_META_0] = record[SW_EXPECTED];
        packet[PK_META_1] = t1;
        packet[PK_META_2] = swift_pack_ack_meta(now, level, false);
        if (!source_queue_insert(node, packet, error, params, queue_meta, queue_records) ||
            !record_sourced(node, packet, error, params, summary, observation_meta, observed)) {
            return false;
        }
        if (schedule_ready && !emit_child(
                node, event, node, TX_READY, now, packet, error, params, node_state, fel_meta,
                fel_records, remote_meta, remote_staging, stream_state, stream_records,
                tcp_state)) {
            return false;
        }
    }
    if (emit_drain) {
        ulong token[EVENT_WORDS];
        swift_token_packet(record[SW_DRAIN_PAYLOAD], flow, SWIFT_DRAIN_TIMER_PACKET, token);
        return emit_child(
            node, event, node, PACING_TIMER, drain_ns, token, error, params, node_state, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }
    return true;
}

[[gnu::noinline]] bool swift_drain_tick(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    const device ulong *receiver_row =
        tcp_state + params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
    if (flow >= params[P_FLOW_COUNT] || flows[flow * FLOW_WORDS + 1] != node ||
        receiver_row[0] != SWIFT_RECEIVER_MARKER) {
        set_semantic_error(error, 86, node);
        return false;
    }
    device ulong *record = tcp_state + receiver_row[1];
    ulong now = event[E_TIME];
    ulong rx_packets = record[SW_RX_PACKETS];
    ulong ring_state = record[SW_RING_STATE];
    ulong ring_head = ring_state & 0xfffffffful;
    ulong ring_len = ring_state >> 32;
    if (record[SW_DRAIN_PAYLOAD] != event[E_PAYLOAD] ||
        (record[SW_FLAGS] & SW_FLAG_DRAIN_ARMED) == 0 ||
        ring_len == 0 || rx_packets == 0 || ring_head >= rx_packets) {
        set_semantic_error(error, 86, node);
        return false;
    }
    ulong head_off = SWIFT_RECEIVER_HEADER_WORDS + ring_head * 2;
    ulong finish_ns = record[head_off];
    ulong bytes = record[head_off + 1];
    if (finish_ns != now || record[SW_USED_PACKETS] == 0 || record[SW_USED_BYTES] < bytes) {
        set_semantic_error(error, 86, node);
        return false;
    }
    record[head_off] = 0;
    record[head_off + 1] = 0;
    ring_head += 1;
    if (ring_head == rx_packets) {
        ring_head = 0;
    }
    ring_len -= 1;
    record[SW_RING_STATE] = ring_head | (ring_len << 32);
    ulong used_packets = record[SW_USED_PACKETS] - 1;
    ulong used_bytes = record[SW_USED_BYTES] - bytes;
    record[SW_USED_PACKETS] = used_packets;
    record[SW_USED_BYTES] = used_bytes;
    ulong ema_q16 = record[SW_CONFIG_PACKED] & 0xfffffffful;
    record[SW_EMA_PACKETS] = swift_ema_u64(
        record[SW_EMA_PACKETS], used_packets * SWIFT_Q16, ema_q16);
    ulong ema_b_lo, ema_b_hi;
    swift_ema_u128(
        record[SW_EMA_BYTES_LO], record[SW_EMA_BYTES_HI],
        used_bytes << 16, used_bytes >> 48, ema_q16, ema_b_lo, ema_b_hi);
    record[SW_EMA_BYTES_LO] = ema_b_lo;
    record[SW_EMA_BYTES_HI] = ema_b_hi;

    if (ring_len > 0) {
        ulong next_finish = record[SWIFT_RECEIVER_HEADER_WORDS + ring_head * 2];
        if (next_finish <= params[P_STOP_TIME]) {
            record[SW_FLAGS] |= SW_FLAG_DRAIN_ARMED;
            ulong token[EVENT_WORDS];
            swift_token_packet(event[E_PAYLOAD], flow, SWIFT_DRAIN_TIMER_PACKET, token);
            return emit_child(
                node, event, node, PACING_TIMER, next_finish, token, error, params, node_state,
                fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
                tcp_state);
        }
    }
    record[SW_FLAGS] &= ~SW_FLAG_DRAIN_ARMED;
    return true;
}
#endif

// At event boundaries a stage is active exactly when its prerequisites are complete.
// Readback can derive the activation flag from these counts.
inline bool stage_prerequisites(ulong flags) {
    return ((flags & SR_HAS_LOCAL) == 0 || (flags & SR_LOCAL_COMPLETE) != 0) &&
        ((flags & SR_HAS_INBOUND) == 0 || (flags & SR_INBOUND_COMPLETE) != 0);
}

// A collective stage waits until its prerequisites are complete. A plan without
// a stage region has no gated flows.
inline bool stage_unreleased(
    ulong flow,
    const device ulong *params,
    const device ulong *tcp_state
) {
    ulong region = params[P_STAGE_OFFSET];
    if (region == NONE) {
        return false;
    }
    ulong flags = tcp_state[region + flow * STAGE_ROW_WORDS + SR_FLAGS];
    return (flags & SR_IS_STAGE) != 0 && !stage_prerequisites(flags);
}

// On the last RESUME for a class, visit its parked bits in generator order. Each word
// is cleared before restarting its pairs. An ACK, NACK, timeout or completion can leave
// a stale bit, so apply the same checks as `validate::expected_pause_parked` after the
// class becomes eligible. Skip unreleased, armed, stopped or window-parked pairs and
// those with no data left to send. Restart the others on the first grid point after
// the RESUME. This preserves Scalar's tick emission order.
[[gnu::noinline]]
inline bool roce_resume_parked(
    ulong node,
    const thread ulong *event,
    ulong row,
    ulong priority,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *scheduler_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
#if DAYS_CREDIT
    // One link-wide list and bitset. A return can leave larger packets parked.
    ulong list = row + CR_TAIL_COUNT;
    ulong pairs = scheduler_state[list];
    ulong bitset = row + CREDIT_ROW_HEADER_WORDS + pairs;
    ulong words = (pairs + 63) / 64;
    ulong unit_bytes = scheduler_state[row + CR_UNIT_BYTES];
    ulong available = scheduler_state[row + CR_AVAILABLE_CREDITS];
#else
    ulong list = scheduler_state[row + 4];
    ulong pairs = scheduler_state[list];
    ulong bitset = pfc_parked_bitset(list, pairs, priority);
    ulong words = (pairs + 63) / 64;
    RECORD_RESUME_SCAN(params, scheduler_state, node, 0, 1);
    RECORD_RESUME_SCAN(params, scheduler_state, node, 2, words);
#endif
    for (ulong word = 0; word < words; ++word) {
        ulong bits = scheduler_state[bitset + word];
        if (bits == 0) {
            continue;
        }
#if DAYS_CREDIT
        ulong keep_bits = 0;
#else
        scheduler_state[bitset + word] = 0;
#endif
        while (bits != 0) {
            ulong slot = word * 64 + ctz(bits);
            bits &= bits - 1;
#if !DAYS_CREDIT
            RECORD_RESUME_SCAN(params, scheduler_state, node, 1, 1);
#endif
            ulong flow = scheduler_state[list + 1 + slot];
            device ulong *generator = generators + flow * GENERATOR_WORDS;
#if DAYS_SWIFT
            if (generator[G_KIND] == GENERATOR_KIND_SWIFT) {
                ulong state = generator[G_SWIFT_STATE];
                if ((state & SWIFT_STATE_PAUSE_PARKED_BIT) == 0) {
                    continue;
                }
#if DAYS_CREDIT
                ulong needed = generator[G_SWIFT_NEXT_PSN] < generator[G_SWIFT_TOTAL]
                    ? credit_packet_units(
                        swift_packet_size(
                            generator[G_SWIFT_MTU],
                            generator[G_SWIFT_TOTAL],
                            generator[G_SWIFT_NEXT_PSN]),
                        unit_bytes)
                    : 0;
                if (available < needed) {
                    keep_bits |= 1ul << (slot % 64);
                    continue;
                }
#endif
                if (event[E_TIME] > SWIFT_MAX_TIME_NS) {
                    set_semantic_error(error, 88, node);
                    return false;
                }
                generator[G_SWIFT_STATE] = state & ~SWIFT_STATE_PAUSE_PARKED_BIT;
                bool emit_tick = false;
                if (!swift_maybe_schedule_pace(
                        generator, event[E_TIME], params[P_STOP_TIME], emit_tick)) {
                    set_semantic_error(error, 88, node);
                    return false;
                }
                if (!swift_emit_timers(
                        node, event, generator, flow, emit_tick, false, error, params, node_state,
                        fel_meta, fel_records, remote_meta, remote_staging, stream_state,
                        stream_records, tcp_state)) {
                    return false;
                }
                continue;
            }
#endif
            ulong total = generator[G_RATE_TOTAL];
#if DAYS_SELECTIVE
            ulong sel_tx_off = roce_selective_tx_offset(flow, params, tcp_state);
            bool is_sel = sel_tx_off != NONE;
            const device ulong *sel_tx = is_sel ? (tcp_state + sel_tx_off) : tcp_state;
            bool skip = is_sel
                ? (generator[G_ROCE_PACER_ARMED] != 0 || generator[G_ROCE_WINDOW_PARKED] != 0 ||
                    generator[G_STATUS] == 3 || !roce_selective_has_work(generator, sel_tx) ||
                    stage_unreleased(flow, params, tcp_state))
                : (generator[G_ROCE_PACER_ARMED] != 0 || generator[G_ROCE_WINDOW_PARKED] != 0 ||
                    generator[G_STATUS] == 3 || generator[G_ROCE_NEXT_PSN] >= total ||
                    generator[G_ROCE_SND_UNA] >= total ||
                    stage_unreleased(flow, params, tcp_state));
            if (skip) {
                continue;
            }
#if DAYS_CREDIT
            ulong needed = 0ul;
            if (is_sel) {
                ulong cand = roce_selective_next_ordinal(generator, sel_tx);
                if (cand != NONE) {
                    needed = credit_packet_units(
                        sel_size_of_ord(generator[G_RATE_PACKET_SIZE], total, cand), unit_bytes);
                }
            } else {
                needed = credit_packet_units(
                    roce_packet_size(generator, generator[G_ROCE_NEXT_PSN]), unit_bytes);
            }
            if (available < needed) {
                keep_bits |= 1ul << (slot % 64);
                continue;
            }
#endif
            dcqcn_materialize_if_due(generator, false, event[E_TIME]);
            bool emit_tick;
            bool ok = is_sel
                ? roce_selective_restart(
                    generator, sel_tx, event[E_TIME], params[P_STOP_TIME], false, emit_tick)
                : roce_restart(generator, event[E_TIME], params[P_STOP_TIME], false, emit_tick);
            if (!ok) {
                set_semantic_error(error, 88, node);
                return false;
            }
            if (is_sel) {
                roce_selective_settle(generator, sel_tx, generator[G_STATUS]);
            } else {
                roce_settle(generator, generator[G_STATUS]);
            }
#else
            if (generator[G_ROCE_PACER_ARMED] != 0 || generator[G_ROCE_WINDOW_PARKED] != 0 ||
                generator[G_STATUS] == 3 || generator[G_ROCE_NEXT_PSN] >= total ||
                generator[G_ROCE_SND_UNA] >= total || stage_unreleased(flow, params, tcp_state)) {
                continue;
            }
#if DAYS_CREDIT
            ulong size = roce_packet_size(generator, generator[G_ROCE_NEXT_PSN]);
#if DAYS_HPCC
            if (generator[G_KIND] == GENERATOR_KIND_HPCC) {
                if (!checked_add(size, generator[G_HPCC_INT_WIRE], size)) {
                    size = NONE;
                }
            }
#endif
            ulong needed = credit_packet_units(size, unit_bytes);
            if (available < needed) {
                keep_bits |= 1ul << (slot % 64);
                continue;
            }
#endif
            // A phase-0 transition: the controller's due instants before the RESUME apply first.
#if DAYS_HPCC
            if (generator[G_KIND] != GENERATOR_KIND_HPCC) {
                dcqcn_materialize_if_due(generator, false, event[E_TIME]);
            }
#else
            dcqcn_materialize_if_due(generator, false, event[E_TIME]);
#endif
            bool emit_tick;
            if (!roce_restart(generator, event[E_TIME], params[P_STOP_TIME], false, emit_tick)) {
                set_semantic_error(error, 88, node);
                return false;
            }
            roce_settle(generator, generator[G_STATUS]);
#endif
            if (!roce_emit_timers(
                    node, event, generator, flow, emit_tick, false, error, params, node_state, fel_meta,
                    fel_records, remote_meta, remote_staging, stream_state, stream_records,
                    tcp_state)) {
                return false;
            }
        }
#if DAYS_CREDIT
        scheduler_state[bitset + word] = keep_bits;
#endif
    }
    return true;
}

// `switch_pfc_remote_arrival`: assign one controller's pause bit; on the last resume, schedule
// service for the first packet whose priority is no longer paused.
[[gnu::noinline]]
inline bool pfc_frame_arrival(
    ulong node,
    const thread ulong *event,
    ulong role,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *queue_meta,
    const device ulong *queue_records,
    device ulong *scheduler_state,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
#if DAYS_CREDIT
    // A return wakes the FIFO host or the next eligible switch packet.
    ulong row = DAYS_MECHANISMS ? credit_queue_row(node, params, scheduler_state) : NONE;
    ulong credits = event[PK_META_1];
    if (row == NONE || scheduler_state[row + CR_HAS_EGRESS] == 0 ||
        node_state[node_base + N_EGRESS] != event[PK_META_0] || credits == 0) {
        set_semantic_error(error, 77, node);
        return false;
    }
    ulong initial = scheduler_state[row + CR_INITIAL_CREDITS];
    ulong available = scheduler_state[row + CR_AVAILABLE_CREDITS];
    if (credits > initial || available > initial - credits) {
        set_semantic_error(error, 78, node);
        return false;
    }
    scheduler_state[row + CR_AVAILABLE_CREDITS] = available + credits;
    ulong priority = 0; // The link-wide parked bitset has no priority classes.
    ulong position = NONE;
    if (node_state[node_base + N_SERVICE_VALID] == 0 && node_state[node_base + N_READY_PENDING] == 0) {
        position = credit_next_eligible_position(
            node, row, role == SWITCH ? scheduler_state[node * SCHEDULER_NODE_WORDS + S_KIND] : NONE,
            queue_meta, queue_records, scheduler_state);
        if (position != NONE && position >= CREDIT_ERR_WRR) {
            set_semantic_error(error, 32 + (CREDIT_ERR_SCHED - position), node);
            return false;
        }
    }
#else
    ulong row = DAYS_MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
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
#endif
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
    // After TX_READY, restart the host's eligible pairs in this class in flow order.
    if (DAYS_MECHANISMS && role == HOST) {
        return roce_resume_parked(
            node, event, row, priority, error, params, node_state, generators, scheduler_state,
            fel_meta, fel_records, remote_meta, remote_staging, stream_state, stream_records,
            tcp_state);
    }
    return true;
}

// Release a blocked stage when this event completes its prerequisites. TCP fills the
// initial window from sequence zero. RoCE anchors its grid and arms the first tick at
// release. Its first send starts any configured timeout. A compute or notification stage
// schedules its timer after the configured duration unless that would exceed the stop.
[[gnu::noinline]]
inline bool stage_release(
    ulong node,
    const thread ulong *event,
    ulong flow,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *tcp_state
) {
    device ulong *row = generators + flow * GENERATOR_WORDS;
    if (row[G_VALID] == 0 || row[G_OWNER] != node || row[G_STATUS] != 1) {
        set_semantic_error(error, 102, node);
        return false;
    }
    ulong now = event[E_TIME];
    ulong kind = row[G_KIND];
    if (kind == 1) {
        return prepare_tcp_attempts(
            node, flow, event, false, 0, true, false, error, params, node_state, generators,
            fel_meta, fel_records, queue_meta, queue_records, remote_meta, remote_staging,
            stream_state, stream_records, summary, observation_meta, observed, tcp_state);
    }
#if DAYS_HPCC
    if (kind == GENERATOR_KIND_ROCE || kind == GENERATOR_KIND_HPCC) {
#else
    if (kind == GENERATOR_KIND_ROCE) {
#endif
        row[G_RATE_FIRST] = now;
        row[G_ROCE_PACER_ARMED] = 1;
        row[G_DEPARTURE] = now;
        roce_settle(row, row[G_STATUS]);
        return roce_emit_timers(
            node, event, row, flow, true, false, error, params, node_state, fel_meta, fel_records,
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
    // A notification token carries its chunk size. A compute token has zero bytes.
    packet[PK_SIZE] = row[G_NOTIFY_BYTES];
    packet[PK_KIND] = row[G_NOTIFY_BYTES] != 0 ? STAGE_NOTIFY_PACKET : DATA_PACKET;
    return emit_child(
        node, event, node, PACING_TIMER, deadline, packet, error, params, node_state, fel_meta,
        fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
}

// Mark the compute stage complete. The stage pass releases its local successors.
inline bool compute_timer(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *generators,
    const device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    if ((tcp_state[params[P_STAGE_OFFSET] + flow * STAGE_ROW_WORDS + SR_FLAGS] & SR_IS_STAGE) ==
        0) {
        return true;
    }
    device ulong *row = generators + flow * GENERATOR_WORDS;
    if (row[G_STATUS] != 0 || row[G_PAYLOAD] != event[E_PAYLOAD] ||
        row[G_DEPARTURE] != event[E_TIME]) {
        set_semantic_error(error, 103, node);
        return false;
    }
    row[G_STATUS] = 2;
    return true;
}

// Complete the sending stage and emit its chunk on the host pair's lane. The stage
// pass handles local completion after this emission.
inline bool notify_timer(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *tcp_state
) {
    ulong flow = event[PK_FLOW];
    device ulong *row = generators + flow * GENERATOR_WORDS;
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

// After the host transition emits its children, visit its predecessor's successor list
// in flow order. Local completion counts once. Inbound joins receive only the advance
// since this flow was last credited. Release each newly eligible stage in that same
// order to preserve Scalar's origin and payload sequences.
[[gnu::noinline]]
inline bool stage_after_event(
    ulong node,
    const thread ulong *event,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *tcp_state
) {
    ulong kind = event[E_KIND];
#if DAYS_HPCC
    uint packet = hpcc_packet_kind_u32(event[PK_KIND]);
#else
    ulong packet = event[PK_KIND] & PK_KIND_MASK;
#endif
    ulong flow = event[PK_FLOW];
    if (node_state[node * NODE_WORDS + N_KIND] != HOST || flow >= params[P_FLOW_COUNT]) {
        return true;
    }
    // A notification credits its whole chunk on arrival. Its timer completes the
    // sender's local stage.
#if DAYS_HPCC
    bool inbound = kind == REMOTE_ARRIVAL &&
        (packet == uint(TCP_DATA_PACKET) || packet == uint(ROCE_DATA_PACKET) ||
            packet == uint(HPCC_DATA_PACKET) || packet == uint(STAGE_NOTIFY_PACKET));
    bool local = (kind == REMOTE_ARRIVAL &&
            (packet == uint(TCP_ACK_PACKET) || packet == uint(ROCE_ACK_PACKET) ||
                packet == uint(ROCE_NACK_PACKET) || packet == uint(HPCC_ACK_PACKET) ||
                packet == uint(HPCC_NACK_PACKET))) ||
        (kind == PACING_TIMER &&
            (packet == uint(DATA_PACKET) || packet == uint(STAGE_NOTIFY_PACKET)));
#else
    bool inbound = kind == REMOTE_ARRIVAL &&
        (packet == TCP_DATA_PACKET || packet == ROCE_DATA_PACKET ||
#if DAYS_SWIFT
            packet == SWIFT_DATA_PACKET ||
#endif
            packet == STAGE_NOTIFY_PACKET);
    bool local = (kind == REMOTE_ARRIVAL &&
            (packet == TCP_ACK_PACKET || packet == ROCE_ACK_PACKET ||
                packet == ROCE_NACK_PACKET
#if DAYS_SELECTIVE
                || packet == ROCE_SELECTIVE_ACK_PACKET
#endif
#if DAYS_SWIFT
                || packet == SWIFT_ACK_PACKET || packet == SWIFT_NACK_PACKET
                || packet == SWIFT_RESOURCE_NACK_PACKET
#endif
            )) ||
        (kind == PACING_TIMER && (packet == DATA_PACKET || packet == STAGE_NOTIFY_PACKET));
#endif
    if (!inbound && !local) {
        return true;
    }
    ulong region = params[P_STAGE_OFFSET];
    ulong list = tcp_state[region + flow * STAGE_ROW_WORDS +
        (inbound ? SR_INBOUND_SUCCESSORS : SR_LOCAL_SUCCESSORS)];
    ulong count = list & (SR_INBOUND_CREDIT - 1);
    if (count == 0) {
        return true;
    }
    ulong frontier = 0;
    if (inbound && packet == STAGE_NOTIFY_PACKET) {
        frontier = event[PK_SIZE];
    } else if (inbound) {
        const device ulong *receiver =
            tcp_state + params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
#if DAYS_SWIFT
        frontier = packet == TCP_DATA_PACKET ? receiver[3]
            : packet == SWIFT_DATA_PACKET ? tcp_state[receiver[1] + SW_EXPECTED]
            : tcp_state[receiver[1] + RR_EXPECTED];
#else
        frontier = packet == TCP_DATA_PACKET ? receiver[3] : tcp_state[receiver[1] + RR_EXPECTED];
#endif
    } else {
        const device ulong *row = generators + flow * GENERATOR_WORDS;
#if DAYS_HPCC
        bool complete = row[G_KIND] == 1 ? row[G_TCP_HIGHEST_ACK] >= row[G_TCP_TOTAL]
            : (row[G_KIND] == GENERATOR_KIND_ROCE || row[G_KIND] == GENERATOR_KIND_HPCC)
                ? row[G_ROCE_SND_UNA] >= row[G_RATE_TOTAL]
            : row[G_KIND] == GENERATOR_KIND_CONSTANT && row[G_STATUS] == 2;
#else
        bool complete = row[G_KIND] == 1 ? row[G_TCP_HIGHEST_ACK] >= row[G_TCP_TOTAL]
            : row[G_KIND] == GENERATOR_KIND_ROCE ? row[G_ROCE_SND_UNA] >= row[G_RATE_TOTAL]
#if DAYS_SWIFT
            : row[G_KIND] == GENERATOR_KIND_SWIFT ? row[G_SWIFT_SND_UNA] >= row[G_SWIFT_TOTAL]
#endif
            : row[G_KIND] == GENERATOR_KIND_CONSTANT && row[G_STATUS] == 2;
#endif
        if (!complete) {
            return true;
        }
        // A completion is credited once: later ACKs of a finished flow count nothing.
        device ulong *own = tcp_state + region + flow * STAGE_ROW_WORDS + SR_FLAGS;
        if ((*own & SR_LOCAL_CREDITED) != 0) {
            return true;
        }
        *own |= SR_LOCAL_CREDITED;
    }
    ulong successors = region + (list >> 32);
    // The advance of this flow's frontier since it was last credited, for its inbound joins.
    ulong advance = 0;
    // The receiver never reads the predecessor's source-owned flags.
    if ((list & SR_INBOUND_CREDIT) != 0) {
        device ulong *credit = tcp_state + successors - 1;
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
        device ulong *stage = tcp_state + region + successor * STAGE_ROW_WORDS;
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

#if DAYS_HPCC
inline bool dispatch_pacing_timer(
#else
[[gnu::noinline]] bool dispatch_pacing_timer(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)routes;
    (void)links;
    (void)in_service;
    (void)departures;
    (void)arrivals;
    ulong node_base = node * NODE_WORDS;
    {
        ulong flow = event[PK_FLOW];
        ulong generator = flow * GENERATOR_WORDS;
        // Dispatch the queue pair's pacing token first, as in Scalar.
#if DAYS_HPCC
        uint timer_kind = hpcc_packet_kind_u32(event[PK_KIND]);
        if (DAYS_MECHANISMS &&
            (timer_kind == uint(ROCE_PACING_TIMER_PACKET) ||
                timer_kind == uint(HPCC_PACING_TIMER_PACKET))) {
            return roce_pacing_tick(
                node, event, timer_kind == uint(HPCC_PACING_TIMER_PACKET), error, params,
                node_state, generators, fel_meta, fel_records, queue_meta, queue_records,
                remote_meta, remote_staging, stream_state, stream_records, summary,
                observation_meta, observed, scheduler_state, tcp_state);
        }
        // The notification token identifies the sending stage's timer.
        if (DAYS_MECHANISMS && timer_kind == uint(STAGE_NOTIFY_PACKET)) {
            return notify_timer(
                node, event, error, params, node_state, generators, flows, fel_meta, fel_records,
                remote_meta, remote_staging, stream_state, stream_records, tcp_state);
        }
#else
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == ROCE_PACING_TIMER_PACKET) {
            return roce_pacing_tick(
                node, event, error, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, scheduler_state, tcp_state);
        }
#if DAYS_SWIFT
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == SWIFT_PACING_TIMER_PACKET) {
            return swift_pacing_tick(
                node, event, error, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, scheduler_state, tcp_state);
        }
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == SWIFT_DRAIN_TIMER_PACKET) {
            return swift_drain_tick(
                node, event, error, params, node_state, flows, fel_meta, fel_records,
                remote_meta, remote_staging, stream_state, stream_records, tcp_state);
        }
#endif
        // The notification token identifies the sending stage's timer.
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == STAGE_NOTIFY_PACKET) {
            return notify_timer(
                node, event, error, params, node_state, generators, flows, fel_meta, fel_records,
                remote_meta, remote_staging, stream_state, stream_records, tcp_state);
        }
#endif
        if (DAYS_MECHANISMS && flow < params[P_FLOW_COUNT] &&
            generators[generator + G_VALID] != 0 && generators[generator + G_OWNER] == node &&
            generators[generator + G_KIND] == GENERATOR_KIND_DCQCN) {
            return dcqcn_pacing_timer(
                node, event, error, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, tcp_state);
        }
        // Handle the compute stage's local timer.
        if (DAYS_MECHANISMS && params[P_STAGE_OFFSET] != NONE && flow < params[P_FLOW_COUNT] &&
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
#if DAYS_SPRAY
        if (DAYS_MECHANISMS) {
            ulong sk = spray_commit_kind(sourced_packet[PK_FLOW], sourced_packet[PK_KIND], event[E_TIME], params, tcp_state);
            if (sk == NONE) {
                set_semantic_error(error, 59, node);
                return false;
            }
            sourced_packet[PK_KIND] = sk;
        }
#endif
        if (!source_queue_insert(
                node, sourced_packet, error, params, queue_meta, queue_records) ||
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
}

#if DAYS_HPCC
inline bool dispatch_packet_arrival(
#else
[[gnu::noinline]] bool dispatch_packet_arrival(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)flows;
    (void)routes;
    (void)links;
    (void)in_service;
    (void)scheduler_state;
    (void)departures;
    (void)arrivals;
    ulong node_base = node * NODE_WORDS;
    ulong role = node_state[node_base + N_KIND];
    {
        if (role != HOST) {
            set_semantic_error(error, 3, node);
            return false;
        }
        ulong generator_base = event[PK_FLOW] * GENERATOR_WORDS;
        bool owns_generator =
            event[PK_FLOW] < params[P_FLOW_COUNT] &&
            generators[generator_base] != 0 &&
            generators[generator_base + 1] == node;
        if (owns_generator && generators[generator_base + G_KIND] == 1) {
            if (
                generators[generator_base + G_STATUS] != 0 ||
                generators[generator_base + G_DEPARTURE] != event[E_TIME] ||
                generators[generator_base + G_PAYLOAD] != event[PK_ID] ||
                (event[PK_KIND] & PK_KIND_MASK) != TCP_DATA_PACKET ||
                event[PK_META_0] != generators[generator_base + G_TCP_NEXT] ||
                event[PK_META_1] != event[E_TIME] ||
                event[PK_META_2] != 0
            ) {
                set_semantic_error(error, 52, node);
                return false;
            }
            if (
                generators[generator_base + G_PACKETS] == NONE ||
                generators[generator_base + G_BYTES] > NONE - event[PK_SIZE] ||
                generators[generator_base + G_TCP_NEXT] > NONE - event[PK_SIZE] ||
                generators[generator_base + G_TCP_FLIGHT] > NONE - event[PK_SIZE] ||
                node_state[node_base + N_COUNTER_0] == NONE
            ) {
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
#if DAYS_SPRAY
            if (DAYS_MECHANISMS) {
                ulong sk = spray_commit_kind(sourced_packet[PK_FLOW], sourced_packet[PK_KIND], event[E_TIME], params, tcp_state);
                if (sk == NONE) {
                    set_semantic_error(error, 53, node);
                    return false;
                }
                sourced_packet[PK_KIND] = sk;
            }
#endif
            if (
                !tcp_ledger_insert(event[PK_FLOW], event, error, params, tcp_state) ||
                !source_queue_insert(
                    node, sourced_packet, error, params, queue_meta, queue_records) ||
                !record_sourced(
                    node,
                    event,
                    error,
                    params,
                    summary,
                    observation_meta,
                    observed
                )
            ) {
                return false;
            }
            return prepare_tcp_attempts(
                node,
                event[PK_FLOW],
                event,
                false,
                0,
                true,
                false,
                error,
                params,
                node_state,
                generators,
                fel_meta,
                fel_records,
                queue_meta,
                queue_records,
                remote_meta,
                remote_staging,
                stream_state,
                stream_records,
                summary,
                observation_meta,
                observed,
                tcp_state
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
                // The interval is half-open. A finished source needs no representable successor.
                ulong interval = generators[generator_base + 13];
                semantic_next = event[E_TIME] < end && interval < end - event[E_TIME];
                if (semantic_next) {
                    candidate = event[E_TIME] + interval;
                }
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
                    tcp_state
                )) {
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
#if DAYS_SPRAY
        if (DAYS_MECHANISMS) {
            ulong sk = spray_commit_kind(sourced_packet[PK_FLOW], sourced_packet[PK_KIND], event[E_TIME], params, tcp_state);
            if (sk == NONE) {
                set_semantic_error(error, 8, node);
                return false;
            }
            sourced_packet[PK_KIND] = sk;
        }
#endif
        if (!source_queue_insert(
            node,
            sourced_packet,
            error,
            params,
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
                tcp_state
            )) {
                return false;
            }
        }
        return true;
    }
}

#if DAYS_HPCC
inline bool dispatch_tx_ready(
#else
[[gnu::noinline]] bool dispatch_tx_ready(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)generators;
    (void)summary;
    (void)observation_meta;
    (void)observed;
    (void)departures;
    (void)arrivals;
    ulong node_base = node * NODE_WORDS;
    ulong role = node_state[node_base + N_KIND];
    {
        node_state[node_base + N_READY_PENDING] = 0;
        if (node_state[node_base + N_SERVICE_VALID] != 0) {
            set_semantic_error(error, 9, node);
            return false;
        }
        ulong selected[EVENT_WORDS];
        ulong scheduler_base = node * SCHEDULER_NODE_WORDS;
        ulong scheduler_kind = role == SWITCH
            ? scheduler_state[scheduler_base + S_KIND]
            : SCHED_FIFO;
        ulong selected_position = 0;
        bool selected_position_valid = true;
        // Select only unpaused priorities. Hosts and FIFO switches take the first eligible
        // packet. If none is eligible, leave the scheduler unchanged.
        ulong pfc_row = DAYS_MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
        ulong paused_mask = DAYS_MECHANISMS && pfc_row != NONE
            ? pfc_paused_mask(pfc_row, scheduler_state) : 0;
        if (DAYS_MECHANISMS && paused_mask != 0) {
            selected_position = pfc_first_eligible(
                node, paused_mask, queue_meta, queue_records, params, scheduler_state);
            if (selected_position == NONE) {
                return true;
            }
        }
#if DAYS_CREDIT
        ulong credit_row = DAYS_MECHANISMS ? credit_queue_row(node, params, scheduler_state) : NONE;
        // Check credits before committing any DRR or WRR changes.
        if (DAYS_MECHANISMS && credit_row != NONE) {
            ulong credit_pos = credit_next_eligible_position(
                node, credit_row, role == SWITCH ? scheduler_kind : NONE,
                queue_meta, queue_records, scheduler_state);
            if (credit_pos == NONE) {
                return true;
            }
            if (credit_pos >= CREDIT_ERR_WRR) {
                set_semantic_error(error, 32 + (CREDIT_ERR_SCHED - credit_pos), node);
                return false;
            }
        }
#endif
        if (scheduler_kind == SCHED_DRR) {
            selected_position_valid = drr_select_position(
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
            selected_position_valid = wrr_select_position(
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
            (DAYS_MECHANISMS && paused_mask != 0);
        bool removed = positional
            ? queue_remove_at(node, selected_position, queue_meta, queue_records, selected)
            : queue_pop(node, queue_meta, queue_records, selected);
        if (!removed) {
            if (scheduler_kind == SCHED_DRR || scheduler_kind == SCHED_WRR) {
                set_semantic_error(error, 35, node);
                return false;
            }
            return true;
        }
#if DAYS_CREDIT
        if (DAYS_MECHANISMS && credit_row != NONE &&
            scheduler_state[credit_row + CR_HAS_EGRESS] != 0) {
            ulong needed = credit_packet_units(
                selected[PK_SIZE], scheduler_state[credit_row + CR_UNIT_BYTES]);
            ulong available = scheduler_state[credit_row + CR_AVAILABLE_CREDITS];
            if (available < needed) {
                set_semantic_error(error, 79, node);
                return false;
            }
            scheduler_state[credit_row + CR_AVAILABLE_CREDITS] = available - needed;
        }
#endif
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
            ulong current = scheduler_state[scheduler_base + S_CURRENT_CLASS];
            ulong credit = scheduler_state[scheduler_base + S_CLASS_OFFSET] +
                current * SCHEDULER_CLASS_WORDS + SC_ACTIVE;
            ulong ignored_position, ignored_size;
            if (scheduler_state[credit] != 0 && !scheduler_first_packet_for_class(
                node, classes, current, queue_meta, queue_records, params,
                scheduler_state, 0, ignored_position, ignored_size
            )) {
                scheduler_state[credit] = 0;
            }
        }
        // PFC drain: the dequeued packet leaves its ingress monitor's occupancy, and crossing XON
        // releases the pause with a resume frame, emitted before the transmission's children.
        ulong resume_ingress = NONE;
        ulong resume_priority = 0;
        if (DAYS_MECHANISMS && role == SWITCH && pfc_row != NONE) {
            resume_priority = pfc_packet_priority(selected, params, scheduler_state);
#if DAYS_SPRAY
            ulong incoming = packet_incoming_link(node, selected, flows, routes, links, params, tcp_state);
#else
            ulong incoming = packet_incoming_link(node, selected, flows, routes, links);
#endif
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
#if DAYS_CREDIT
        // Remove the packet's units from ingress occupancy and collect them for return.
        // Send a credit return when the batch reaches its threshold or occupancy falls to zero.
        if (DAYS_MECHANISMS && role == SWITCH && credit_row != NONE) {
#if DAYS_SPRAY
            ulong incoming = packet_incoming_link(node, selected, flows, routes, links, params, tcp_state);
#else
            ulong incoming = packet_incoming_link(node, selected, flows, routes, links);
#endif
            ulong ingress = incoming == NONE
                ? NONE : credit_ingress_for_link(credit_row, incoming, scheduler_state);
            if (ingress != NONE) {
                ulong units = credit_packet_units(
                    selected[PK_SIZE], scheduler_state[ingress + CI_UNIT_BYTES]);
                ulong occupancy = scheduler_state[ingress + CI_OCCUPANCY_UNITS];
                ulong pending = scheduler_state[ingress + CI_PENDING_RETURN_UNITS];
                if (occupancy < units || pending > NONE - units) {
                    set_semantic_error(error, 79, node);
                    return false;
                }
                occupancy -= units;
                pending += units;
                scheduler_state[ingress + CI_OCCUPANCY_UNITS] = occupancy;
                if (pending >= scheduler_state[ingress + CI_COALESCE_UNITS] || occupancy == 0) {
                    scheduler_state[ingress + CI_PENDING_RETURN_UNITS] = 0;
                    resume_ingress = ingress;
                    resume_priority = pending;
                } else {
                    scheduler_state[ingress + CI_PENDING_RETURN_UNITS] = pending;
                }
            }
        }
#endif
#if DAYS_SWIFT
        if (DAYS_MECHANISMS && role == HOST) {
            bool stamped = false;
            if (!swift_stamp_tx_ready(selected, event[E_TIME], stamped)) {
                set_semantic_error(error, 79, node);
                return false;
            }
            if (stamped && !append_observed(
                    node, selected, error, params, observation_meta, observed)) {
                return false;
            }
        }
#endif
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
#if DAYS_SPRAY
        if (!(DAYS_MECHANISMS
                ? packet_remote_target_mechanisms(selected, egress, flows, routes, links, params, tcp_state, target)
                : packet_remote_target(selected, egress, flows, routes, links, target))) {
#else
        if (!(DAYS_MECHANISMS
                ? packet_remote_target_mechanisms(selected, egress, flows, routes, links, target)
                : packet_remote_target(selected, egress, flows, routes, links, target))) {
#endif
            set_semantic_error(error, 14, node);
            return false;
        }
#if DAYS_HPCC
        if (DAYS_MECHANISMS && !hpcc_int_dequeue(
                role, node, egress, target, selected, queue_meta[node * QUEUE_META_WORDS + 4],
                event[E_TIME], error, params, flows, routes, tcp_state)) {
            return false;
        }
#endif
        if (DAYS_MECHANISMS && resume_ingress != NONE && !emit_pfc_frame(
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
            tcp_state
        )) {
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
            tcp_state
        );
    }
}

#if DAYS_HPCC
inline bool dispatch_tx_complete(
#else
[[gnu::noinline]] bool dispatch_tx_complete(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)generators;
    (void)flows;
    (void)routes;
    (void)links;
    (void)arrivals;
    ulong node_base = node * NODE_WORDS;
    ulong role = node_state[node_base + N_KIND];
    {
        if (
            node_state[node_base + N_SERVICE_VALID] == 0 ||
            in_service[node * EVENT_WORDS + PK_ID] != event[PK_ID]
        ) {
            set_semantic_error(error, 15, node);
            return false;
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
#if DAYS_CREDIT
            ulong credit_row = DAYS_MECHANISMS ? credit_queue_row(node, params, scheduler_state) : NONE;
            if (DAYS_MECHANISMS && credit_row != NONE) {
                ulong position = credit_next_eligible_position(
                    node, credit_row, role == SWITCH
                        ? scheduler_state[node * SCHEDULER_NODE_WORDS + S_KIND] : NONE,
                    queue_meta, queue_records, scheduler_state);
                if (position != NONE && position >= CREDIT_ERR_WRR) {
                    set_semantic_error(error, 32 + (CREDIT_ERR_SCHED - position), node);
                    return false;
                }
#else
            ulong pfc_row = DAYS_MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
            if (DAYS_MECHANISMS && pfc_row != NONE) {
                // PFC: the next decision point serves the first packet whose priority is unpaused;
                // with none eligible, service waits for a resume.
                ulong position = pfc_first_eligible(
                    node, pfc_paused_mask(pfc_row, scheduler_state), queue_meta, queue_records,
                    params, scheduler_state);
#endif
                if (position == NONE) {
                    return true;
                }
                pfc_copy_queue_record(node, position, queue_meta, queue_records, next);
            } else if (!queue_front(node, queue_meta, queue_records, next)) {
                set_semantic_error(error, 17, node);
                return false;
            }
            node_state[node_base + N_READY_PENDING] = 1;
            return emit_child(
                node,
                event,
                node,
                TX_READY,
                event[E_TIME],
                next,
                error,
                params,
                node_state,
                fel_meta,
                fel_records,
                remote_meta,
                remote_staging,
                stream_state,
                stream_records,
                tcp_state
            );
        }
        return true;
    }
}

#if DAYS_HPCC
inline bool dispatch_switch_remote(
#else
[[gnu::noinline]] bool dispatch_switch_remote(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)in_service;
    (void)departures;
    ulong node_base = node * NODE_WORDS;
    ulong role = SWITCH;
    {
#if DAYS_CREDIT
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == CREDIT_RETURN_PACKET) {
#else
        if (DAYS_MECHANISMS && (event[PK_KIND] & PK_KIND_MASK) == PFC_PACKET) {
#endif
            return pfc_frame_arrival(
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
#if DAYS_SPRAY
        if (!(DAYS_MECHANISMS
                ? packet_egress_mechanisms(node, event, flows, routes, links, params, tcp_state, egress)
                : packet_egress(node, event, flows, routes, links, egress))) {
#else
        if (!(DAYS_MECHANISMS
                ? packet_egress_mechanisms(node, event, flows, routes, links, egress)
                : packet_egress(node, event, flows, routes, links, egress))) {
#endif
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
            DAYS_MECHANISMS ? pfc_queue_row(node, params, scheduler_state) : NONE;
        ulong pfc_priority = 0;
        ulong pfc_ingress = NONE;
        if (DAYS_MECHANISMS && pfc_row != NONE) {
            pfc_priority = pfc_packet_priority(event, params, scheduler_state);
#if DAYS_SPRAY
            ulong incoming = packet_incoming_link(node, event, flows, routes, links, params, tcp_state);
#else
            ulong incoming = packet_incoming_link(node, event, flows, routes, links);
#endif
            pfc_ingress = incoming == NONE
                ? NONE : pfc_enabled_ingress(pfc_row, incoming, pfc_priority, scheduler_state);
        }
        ulong admission;
        if (DAYS_MECHANISMS && pfc_ingress != NONE &&
            (scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] >
                NONE - event[PK_SIZE] ||
             scheduler_state[pfc_ingress + PI_OCCUPANCY + pfc_priority] + event[PK_SIZE] >
                scheduler_state[pfc_ingress + PI_CAPACITY + pfc_priority])) {
            admission = 2;
        } else if (!switch_admission_action(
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
#if DAYS_HPCC
            if (DAYS_MECHANISMS && !hpcc_switch_int_drop(
                    node, egress, event, error, params, flows, routes, tcp_state)) {
                return false;
            }
#endif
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
        if (DAYS_MECHANISMS && admission == 1) {
            event[PK_KIND] |= PK_ECN_FLAG;
        }
        ulong scheduler_kind = scheduler_state[scheduler_base + S_KIND];
        bool inserted;
        if (scheduler_kind == SCHED_FIFO) {
            inserted = queue_push(node, event, error, params, queue_meta, queue_records);
        } else if (scheduler_kind == SCHED_SP) {
            inserted = sp_queue_insert(
                node,
                event,
                error,
                params,
                queue_meta,
                queue_records,
                scheduler_state
            );
        } else if (scheduler_kind == SCHED_DRR || scheduler_kind == SCHED_WRR) {
            inserted = queue_push(node, event, error, params, queue_meta, queue_records);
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
        if (DAYS_MECHANISMS && pfc_ingress != NONE) {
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
#if DAYS_CREDIT
        ulong credit_row =
            DAYS_MECHANISMS ? credit_queue_row(node, params, scheduler_state) : NONE;
        if (DAYS_MECHANISMS && credit_row != NONE) {
#if DAYS_SPRAY
            ulong incoming = packet_incoming_link(node, event, flows, routes, links, params, tcp_state);
#else
            ulong incoming = packet_incoming_link(node, event, flows, routes, links);
#endif
            ulong credit_ingress = incoming == NONE
                ? NONE : credit_ingress_for_link(credit_row, incoming, scheduler_state);
            if (credit_ingress != NONE) {
                ulong units = credit_packet_units(
                    event[PK_SIZE], scheduler_state[credit_ingress + CI_UNIT_BYTES]);
                ulong occupancy = scheduler_state[credit_ingress + CI_OCCUPANCY_UNITS];
                if (occupancy > NONE - units) {
                    set_semantic_error(error, 79, node);
                    return false;
                }
                scheduler_state[credit_ingress + CI_OCCUPANCY_UNITS] = occupancy + units;
            }
        }
#endif
        if (
            egress != NONE &&
            node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0 &&
            !(DAYS_MECHANISMS && pfc_row != NONE &&
                pfc_priority_paused(pfc_row, pfc_priority, scheduler_state))
        ) {
#if DAYS_CREDIT
            if (DAYS_MECHANISMS && credit_row != NONE) {
                ulong position = credit_next_eligible_position(
                    node, credit_row, scheduler_state[node * SCHEDULER_NODE_WORDS + S_KIND],
                    queue_meta, queue_records, scheduler_state);
                if (position == NONE) {
                    return true;
                }
                if (position >= CREDIT_ERR_WRR) {
                    set_semantic_error(error, 32 + (CREDIT_ERR_SCHED - position), node);
                    return false;
                }
                ulong meta_base = node * QUEUE_META_WORDS;
                ulong physical = (queue_meta[meta_base + 2] + position) %
                    max(queue_meta[meta_base + 1], 1ul);
                ulong record_base = (queue_meta[meta_base] + physical) * EVENT_WORDS;
                for (uint word = PK_ID; word < EVENT_WORDS; ++word) {
                    event[word] = queue_records[record_base + word];
                }
            }
#endif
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
                tcp_state
            );
        }
        return true;
    }
}

#if DAYS_HPCC
inline bool dispatch_host_tcp_remote(
#else
[[gnu::noinline]] bool dispatch_host_tcp_remote(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)routes;
    (void)links;
    (void)in_service;
    (void)scheduler_state;
    (void)departures;
    ulong node_base = node * NODE_WORDS;
    if ((event[PK_KIND] & PK_KIND_MASK) == TCP_DATA_PACKET) {
        ulong flow = event[PK_FLOW];
        ulong flow_base = flow * FLOW_WORDS;
        ulong receiver = params[P_TCP_RECEIVER_OFFSET] + flow * TCP_RECEIVER_WORDS;
        if (
            flow >= params[P_FLOW_COUNT] ||
            flows[flow_base + 1] != node ||
            tcp_state[receiver] == 0 ||
            tcp_state[receiver + 1] != node ||
            event[PK_META_0] > NONE - event[PK_SIZE]
        ) {
            set_semantic_error(error, 54, node);
            return false;
        }
        if (!tcp_receive_range(
            flow,
            event[PK_META_0],
            event[PK_META_0] + event[PK_SIZE],
            error,
            params,
            tcp_state
        )) {
            return false;
        }
        ulong ack_payload;
        if (
            !allocate_tcp_payload(node, node_state, params, ack_payload) ||
            node_state[node_base + N_COUNTER_2] == NONE ||
            node_state[node_base + N_COUNTER_0] == NONE
        ) {
            set_semantic_error(error, 55, node);
            return false;
        }
        node_state[node_base + N_COUNTER_2] += 1;
        node_state[node_base + N_COUNTER_0] += 1;
        if (!record_arrival(
            node,
            event,
            2,
            error,
            params,
            summary,
            observation_meta,
            observed,
            arrivals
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
        // Every DCTCP data arrival elicits one ACK. Its flag is ECE, even on a duplicate.
        if (DAYS_MECHANISMS && tcp_state[receiver] == DCTCP_RECEIVER_MARKER) {
            ack[PK_KIND] |= event[PK_KIND] & PK_ECN_FLAG;
        }
#if DAYS_SPRAY
        ack[PK_KIND] |= event[PK_KIND] & (PK_SPRAY_VALID | PK_SPRAY_MASK);
#endif
        ack[PK_META_0] = tcp_state[receiver + 3];
        ack[PK_META_1] = event[PK_SIZE];
        ack[PK_META_2] = event[PK_META_1];
        if (
            !source_queue_insert(node, ack, error, params, queue_meta, queue_records) ||
            !record_sourced(node, ack, error, params, summary, observation_meta, observed)
        ) {
            return false;
        }
        if (
            node_state[node_base + N_SERVICE_VALID] == 0 &&
            node_state[node_base + N_READY_PENDING] == 0
        ) {
            node_state[node_base + N_READY_PENDING] = 1;
            return emit_child(
                node,
                event,
                node,
                TX_READY,
                event[E_TIME],
                ack,
                error,
                params,
                node_state,
                fel_meta,
                fel_records,
                remote_meta,
                remote_staging,
                stream_state,
                stream_records,
                tcp_state
            );
        }
        return true;
    }

    {
        ulong flow = event[PK_FLOW];
        ulong flow_base = flow * FLOW_WORDS;
        ulong generator = flow * GENERATOR_WORDS;
        if (
            flow >= params[P_FLOW_COUNT] ||
            flows[flow_base] != node ||
            generators[generator + G_VALID] == 0 ||
            generators[generator + G_OWNER] != node ||
            generators[generator + G_KIND] != 1
        ) {
            set_semantic_error(error, 56, node);
            return false;
        }
#if DAYS_SPRAY
        if (DAYS_MECHANISMS &&
            generators[generator + G_CONTROL + CTL_KIND] == 0 &&
            generators[generator + G_CONTROL + CTL_DCTCP_ALPHA] != 0 &&
            (event[PK_KIND] & PK_ECN_FLAG) != 0 &&
            pk_has_spray(event[PK_KIND])) {
            if (!spray_record_marked_feedback(
                    flow, event[E_TIME], pk_spray_val(event[PK_KIND]), params, tcp_state)) {
                set_semantic_error(error, 56, node);
                return false;
            }
        }
#endif
        if (!record_arrival(
            node,
            event,
            3,
            error,
            params,
            summary,
            observation_meta,
            observed,
            arrivals
        )) {
            return false;
        }
        if (generators[generator + G_FEEDBACK] == NONE) {
            set_semantic_error(error, 57, node);
            return false;
        }
        generators[generator + G_FEEDBACK] += 1;
        ulong acknowledgment = min(event[PK_META_0], generators[generator + G_TCP_NEXT]);
        ulong control[12];
        for (uint word = 0; word < 12; ++word) {
            control[word] = generators[generator + G_CONTROL + word];
        }
        bool processed_ack = false;
        bool retransmit = false;
        ulong retransmit_sequence = 0;
        bool fill = false;
        bool acknowledged_new = false;
        ulong flight_before = generators[generator + G_TCP_FLIGHT];

        if (acknowledgment > generators[generator + G_TCP_HIGHEST_ACK]) {
            ulong acknowledged_bytes =
                acknowledgment - generators[generator + G_TCP_HIGHEST_ACK];
            ulong rtt_sample = event[E_TIME] >= event[PK_META_2]
                ? max(event[E_TIME] - event[PK_META_2], 1ul)
                : 1;
            ulong srtt = generators[generator + G_TCP_SRTT];
            ulong rtt_var = generators[generator + G_TCP_RTTVAR];
            generators[generator + G_TCP_RTO] = update_rto(srtt, rtt_var, rtt_sample);
            generators[generator + G_TCP_SRTT] = srtt;
            generators[generator + G_TCP_RTTVAR] = rtt_var;
            bool no_growth = DAYS_MECHANISMS && control[CTL_KIND] == 0 &&
                control[CTL_DCTCP_ALPHA] != 0 && dctcp_observe(
                    control, acknowledged_bytes, acknowledgment,
                    generators[generator + G_TCP_NEXT], (event[PK_KIND] & PK_ECN_FLAG) != 0
                );
            if (!no_growth) {
                controller_new_ack(
                    control, acknowledged_bytes, event[E_TIME], rtt_sample, acknowledgment
                );
            }
            generators[generator + G_TCP_FLIGHT] =
                flight_before > acknowledged_bytes ? flight_before - acknowledged_bytes : 0;
            generators[generator + G_TCP_HIGHEST_ACK] = acknowledgment;
            generators[generator + G_TCP_DUP_ACKS] = 0;
            generators[generator + G_TCP_RECOVERY_HIGH] = control[CTL_RECOVERY_HIGH];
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
            // Below the recovery point the next byte is missing, in fast recovery and after a timeout.
            if (acknowledgment < generators[generator + G_TCP_RECOVERY_HIGH]) {
                retransmit = true;
                retransmit_sequence = acknowledgment;
            }
            fill = acknowledgment < generators[generator + G_TCP_TOTAL];
            acknowledged_new = true;
            processed_ack = true;
        } else if (
            acknowledgment == generators[generator + G_TCP_HIGHEST_ACK] &&
            acknowledgment < generators[generator + G_TCP_TOTAL] &&
            flight_before != 0
        ) {
            ulong recovery_high = generators[generator + G_TCP_NEXT];
            bool fast = controller_duplicate_ack(control, flight_before);
            generators[generator + G_TCP_DUP_ACKS] = control[CTL_DUP_ACKS];
            if (fast) {
                generators[generator + G_TCP_RECOVERY_HIGH] = recovery_high;
                control[CTL_RECOVERY_HIGH] = recovery_high;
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
            } else if (control[CTL_PHASE] == TCP_FAST_RECOVERY) {
                fill = true;
            }
            processed_ack = true;
        }
        for (uint word = 0; word < 12; ++word) {
            generators[generator + G_CONTROL + word] = control[word];
        }
        generators[generator + G_OUTSTANDING] = generators[generator + G_TCP_FLIGHT];
        generators[generator + G_UNACKNOWLEDGED] = generators[generator + G_TCP_FLIGHT];
        if (
            acknowledged_new &&
            !tcp_ledger_acknowledge(flow, acknowledgment, error, params, tcp_state)
        ) {
            return false;
        }
        if (!processed_ack) {
            return true;
        }
        bool scheduled = generators[generator + G_STATUS] == 0;
        if (scheduled && !retransmit) {
            return true;
        }
        return prepare_tcp_attempts(
            node,
            flow,
            event,
            retransmit,
            retransmit_sequence,
            fill && !scheduled,
            scheduled,
            error,
            params,
            node_state,
            generators,
            fel_meta,
            fel_records,
            queue_meta,
            queue_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            summary,
            observation_meta,
            observed,
            tcp_state
        );
    }
}

#if DAYS_HPCC
inline bool dispatch_host_timeout(
#else
[[gnu::noinline]] bool dispatch_host_timeout(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)flows;
    (void)routes;
    (void)links;
    (void)in_service;
    (void)scheduler_state;
    (void)departures;
    (void)arrivals;
    // Handle RoCE and Swift timeouts before checking ownership of TCP timers.
    if (DAYS_MECHANISMS &&
        event[PK_FLOW] < params[P_FLOW_COUNT] &&
        generators[event[PK_FLOW] * GENERATOR_WORDS + G_VALID] != 0) {
        ulong timeout_kind = generators[event[PK_FLOW] * GENERATOR_WORDS + G_KIND];
#if DAYS_HPCC
        if (timeout_kind == GENERATOR_KIND_ROCE || timeout_kind == GENERATOR_KIND_HPCC) {
#else
        if (timeout_kind == GENERATOR_KIND_ROCE) {
#endif
            return roce_timeout(
                node, event, popped_timer_owner, error, params, node_state, generators, fel_meta,
                fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
        }
    }
#if DAYS_SWIFT
    if (DAYS_MECHANISMS &&
        event[PK_FLOW] < params[P_FLOW_COUNT] &&
        generators[event[PK_FLOW] * GENERATOR_WORDS + G_VALID] != 0 &&
        generators[event[PK_FLOW] * GENERATOR_WORDS + G_KIND] == GENERATOR_KIND_SWIFT) {
        return swift_timeout(
            node, event, popped_timer_owner, error, params, node_state, generators, fel_meta,
            fel_records, remote_meta, remote_staging, stream_state, stream_records, tcp_state);
    }
#endif

    {
        ulong flow = event[PK_FLOW];
        ulong generator = flow * GENERATOR_WORDS;
        bool armed =
            flow < params[P_FLOW_COUNT] &&
            generators[generator + G_VALID] != 0 &&
            generators[generator + G_OWNER] == node &&
            generators[generator + G_KIND] == 1 &&
            generators[generator + G_TCP_TIMER_ACTIVE] != 0 &&
            generators[generator + G_TCP_TIMER_ATTEMPT] == event[E_PAYLOAD] &&
            generators[generator + G_TCP_TIMER_DEADLINE] == event[E_TIME];
        // Eager cancellation means a TCP heap slot belongs to this flow exactly when it
        // matches the armed timer. A mismatch indicates a corrupt index. An imported timeout
        // with no owner can still be discarded as stale.
        bool owned = popped_timer_owner != NONE && popped_timer_owner == flow;
        if (armed != owned) {
            set_semantic_error(error, 61, node);
            return false;
        }
        if (!armed) {
            return true;
        }
        generators[generator + G_TCP_TIMER_ACTIVE] = 0;
        ulong control[12];
        for (uint word = 0; word < 12; ++word) {
            control[word] = generators[generator + G_CONTROL + word];
        }
        ulong flight = generators[generator + G_TCP_FLIGHT];
        ulong recovery_high = generators[generator + G_TCP_NEXT];
        controller_timeout(control, flight, recovery_high);
        generators[generator + G_TCP_DUP_ACKS] = 0;
        generators[generator + G_TCP_RECOVERY_HIGH] = recovery_high;
        for (uint word = 0; word < 12; ++word) {
            generators[generator + G_CONTROL + word] = control[word];
        }
        generators[generator + G_TCP_RTO] = min(
            saturating_mul_u64(generators[generator + G_TCP_TIMER_RTO], 2),
            TCP_MAX_RTO
        );
        return prepare_tcp_attempts(
            node,
            flow,
            event,
            true,
            generators[generator + G_TCP_HIGHEST_ACK],
            false,
            false,
            error,
            params,
            node_state,
            generators,
            fel_meta,
            fel_records,
            queue_meta,
            queue_records,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            summary,
            observation_meta,
            observed,
            tcp_state
        );
    }
}

#if DAYS_HPCC
inline bool dispatch_host_other_remote(
#else
[[gnu::noinline]] bool dispatch_host_other_remote(
#endif
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
    device ulong *tcp_state
) {
    (void)popped_timer_owner;
    (void)in_service;
    (void)departures;
    ulong node_base = node * NODE_WORDS;
    ulong role = HOST;
    {
        ulong flow_base = event[PK_FLOW] * FLOW_WORDS;
#if DAYS_HPCC
        ulong packet_kind = ulong(hpcc_packet_kind_u32(event[PK_KIND]));
#else
        ulong packet_kind = event[PK_KIND] & PK_KIND_MASK;
#endif
        // Deliver RoCE data to the receiver, feedback to the sender and link control to
        // the host's egress.
#if DAYS_HPCC
        if (DAYS_MECHANISMS &&
            (packet_kind == ROCE_DATA_PACKET || packet_kind == HPCC_DATA_PACKET)) {
            return roce_data_arrival(
                node, event, packet_kind == HPCC_DATA_PACKET, error, params, node_state, flows,
                fel_meta, fel_records, queue_meta, queue_records, remote_meta, remote_staging,
                stream_state, stream_records, summary, observation_meta, observed, arrivals,
                tcp_state);
        }
        if (DAYS_MECHANISMS &&
            (packet_kind == ROCE_ACK_PACKET || packet_kind == ROCE_NACK_PACKET ||
                packet_kind == HPCC_ACK_PACKET || packet_kind == HPCC_NACK_PACKET)) {
            bool is_hpcc = packet_kind == HPCC_ACK_PACKET || packet_kind == HPCC_NACK_PACKET;
            bool is_nack = packet_kind == ROCE_NACK_PACKET || packet_kind == HPCC_NACK_PACKET;
            return roce_feedback_arrival(
                node, event, is_nack, is_hpcc, routes, links, error, params, node_state,
                generators, flows, fel_meta, fel_records, remote_meta, remote_staging,
                stream_state, stream_records, summary, observation_meta, observed, arrivals,
                tcp_state);
        }
#else
        if (DAYS_MECHANISMS && packet_kind == ROCE_DATA_PACKET) {
            return roce_data_arrival(
                node, event, error, params, node_state, flows, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, arrivals, tcp_state);
        }
#if DAYS_SELECTIVE
        if (DAYS_MECHANISMS &&
            (packet_kind == ROCE_ACK_PACKET || packet_kind == ROCE_NACK_PACKET ||
                packet_kind == ROCE_SELECTIVE_ACK_PACKET ||
                packet_kind == ROCE_SELECTIVE_NACK_PACKET)) {
            return roce_feedback_arrival(
                node, event, packet_kind, error, params, node_state, generators, flows, fel_meta,
                fel_records, remote_meta, remote_staging, stream_state, stream_records, summary,
                observation_meta, observed, arrivals, tcp_state);
        }
#else
        if (DAYS_MECHANISMS &&
            (packet_kind == ROCE_ACK_PACKET || packet_kind == ROCE_NACK_PACKET)) {
            return roce_feedback_arrival(
                node, event, packet_kind == ROCE_NACK_PACKET, error, params, node_state,
                generators, flows, fel_meta, fel_records, remote_meta, remote_staging,
                stream_state, stream_records, summary, observation_meta, observed, arrivals,
                tcp_state);
        }
#endif
#endif
#if DAYS_SWIFT
        if (DAYS_MECHANISMS && packet_kind == SWIFT_DATA_PACKET) {
            return swift_data_arrival(
                node, event, error, params, node_state, flows, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, arrivals, tcp_state);
        }
        if (DAYS_MECHANISMS && (packet_kind == SWIFT_ACK_PACKET ||
                packet_kind == SWIFT_NACK_PACKET ||
                packet_kind == SWIFT_RESOURCE_NACK_PACKET)) {
            return swift_feedback_arrival(
                node, event, packet_kind, error, params, node_state, generators, flows,
                fel_meta, fel_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, arrivals, tcp_state);
        }
#endif
        // The stage pass credits the chunk to inbound successors after this arrival.
        if (DAYS_MECHANISMS && packet_kind == STAGE_NOTIFY_PACKET) {
            if (event[PK_FLOW] >= params[P_FLOW_COUNT] || flows[flow_base + 1] != node) {
                set_semantic_error(error, 106, node);
                return false;
            }
            return true;
        }
#if DAYS_CREDIT
        if (DAYS_MECHANISMS && packet_kind == CREDIT_RETURN_PACKET) {
#else
        if (DAYS_MECHANISMS && packet_kind == PFC_PACKET) {
#endif
            return pfc_frame_arrival(
                node, event, role, error, params, node_state, generators, queue_meta,
                queue_records, scheduler_state, fel_meta, fel_records, remote_meta,
                remote_staging, stream_state, stream_records, tcp_state);
        }
        if (DAYS_MECHANISMS && packet_kind == DCQCN_CNP_PACKET) {
#if DAYS_SPRAY
            if (event[PK_FLOW] < params[P_FLOW_COUNT] &&
                flows[flow_base] == node &&
                pk_has_spray(event[PK_KIND])) {
                if (!spray_record_marked_feedback(
                        event[PK_FLOW], event[E_TIME], pk_spray_val(event[PK_KIND]),
                        params, tcp_state)) {
                    set_semantic_error(error, 66, node);
                    return false;
                }
            }
#endif
            return dcqcn_cnp_arrival(
                node, event, error, params, generators, flows, summary, observation_meta,
                observed, arrivals);
        }
        if (DAYS_MECHANISMS && packet_kind == DATA_PACKET &&
            event[PK_FLOW] < params[P_FLOW_COUNT] &&
            flows[flow_base + 1] == node) {
            ulong receiver = tcp_state[params[P_TCP_RECEIVER_OFFSET] +
                                       event[PK_FLOW] * TCP_RECEIVER_WORDS];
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
            generators[event[PK_FLOW] * GENERATOR_WORDS] != 0 &&
            generators[event[PK_FLOW] * GENERATOR_WORDS + 1] == node
        ) {
#if DAYS_SPRAY
            if (DAYS_MECHANISMS && (event[PK_KIND] & PK_ECN_FLAG) != 0 &&
                pk_has_spray(event[PK_KIND])) {
                if (!spray_record_marked_feedback(
                        event[PK_FLOW], event[E_TIME], pk_spray_val(event[PK_KIND]),
                        params, tcp_state)) {
                    set_semantic_error(error, 22, node);
                    return false;
                }
            }
#endif
            ulong generator_base = event[PK_FLOW] * GENERATOR_WORDS;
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
                    ? flows[flow_base + 1]
                    : flows[flow_base];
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
}

#if DAYS_HPCC
// Compile each event-kind arm as an independent binary visible function so the AGX backend
// never runs post-RA liveness over a monolithic combined CFG for HPCC builds.
using HpccArmFn = bool(
    ulong,
    thread ulong *,
    ulong,
    device ulong *,
    const device ulong *,
    device ulong *,
    device ulong *,
    const device ulong *,
    const device ulong *,
    const device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *,
    device ulong *);

[[visible]] bool hpcc_arm_0(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_pacing_timer(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_1(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_packet_arrival(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_2(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_tx_ready(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_3(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_tx_complete(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_4(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_switch_remote(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_5(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_host_tcp_remote(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_6(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_host_timeout(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}

[[visible]] bool hpcc_arm_7(
    ulong node, thread ulong *event, ulong popped_timer_owner, device ulong *error,
    const device ulong *params, device ulong *node_state, device ulong *generators,
    const device ulong *flows, const device ulong *routes, const device ulong *links,
    device ulong *fel_meta, device ulong *fel_records, device ulong *queue_meta,
    device ulong *queue_records, device ulong *in_service, device ulong *scheduler_state,
    device ulong *remote_meta, device ulong *remote_staging, device ulong *stream_state,
    device ulong *stream_records, device ulong *summary, device ulong *observation_meta,
    device ulong *observed, device ulong *departures, device ulong *arrivals,
    device ulong *tcp_state
) {
    return dispatch_host_other_remote(
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
}
#endif

inline bool dispatch_event(
    ulong node,
    thread ulong *event,
    ulong popped_timer_owner,
    device ulong *error,
    const device ulong *params,
    device ulong *node_state,
    device ulong *generators,
    const device ulong *flows,
    const device ulong *routes,
    const device ulong *links,
    device ulong *fel_meta,
    device ulong *fel_records,
    device ulong *queue_meta,
    device ulong *queue_records,
    device ulong *in_service,
    device ulong *scheduler_state,
    device ulong *remote_meta,
    device ulong *remote_staging,
    device ulong *stream_state,
    device ulong *stream_records,
    device ulong *summary,
    device ulong *observation_meta,
    device ulong *observed,
    device ulong *departures,
    device ulong *arrivals,
#if DAYS_HPCC
    visible_function_table<HpccArmFn> hpcc_arms,
#endif
    device ulong *tcp_state
) {
    ulong node_base = node * NODE_WORDS;
    ulong role = node_state[node_base + N_KIND];
    ulong kind = event[E_KIND];
#if DAYS_HPCC
    uint arm = 8;
    if (kind == PACING_TIMER && role == HOST) {
        arm = 0;
    } else if (kind == PACKET_ARRIVAL) {
        arm = 1;
    } else if (kind == TX_READY) {
        arm = 2;
    } else if (kind == TX_COMPLETE) {
        arm = 3;
    } else if (kind == REMOTE_ARRIVAL && role == SWITCH) {
        arm = 4;
    } else if (kind == REMOTE_ARRIVAL && role == HOST) {
        uint pkt = hpcc_packet_kind_u32(event[PK_KIND]);
        arm = (pkt == uint(TCP_DATA_PACKET) || pkt == uint(TCP_ACK_PACKET)) ? 5 : 7;
    } else if (kind == RETRANSMISSION_TIMEOUT && role == HOST) {
        arm = 6;
    }
    if (arm >= 8) {
        set_semantic_error(error, 25, node);
        return false;
    }
    return hpcc_arms[arm](
        node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
        links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
        remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
        observed, departures, arrivals, tcp_state);
#else
    if (kind == PACING_TIMER && role == HOST) {
        return dispatch_pacing_timer(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == PACKET_ARRIVAL) {
        return dispatch_packet_arrival(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == TX_READY) {
        return dispatch_tx_ready(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == TX_COMPLETE) {
        return dispatch_tx_complete(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == REMOTE_ARRIVAL && role == SWITCH) {
        return dispatch_switch_remote(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == REMOTE_ARRIVAL && role == HOST &&
        ((event[PK_KIND] & PK_KIND_MASK) == TCP_DATA_PACKET ||
         (event[PK_KIND] & PK_KIND_MASK) == TCP_ACK_PACKET)) {
        return dispatch_host_tcp_remote(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == RETRANSMISSION_TIMEOUT && role == HOST) {
        return dispatch_host_timeout(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    if (kind == REMOTE_ARRIVAL && role == HOST) {
        return dispatch_host_other_remote(
            node, event, popped_timer_owner, error, params, node_state, generators, flows, routes,
            links, fel_meta, fel_records, queue_meta, queue_records, in_service, scheduler_state,
            remote_meta, remote_staging, stream_state, stream_records, summary, observation_meta,
            observed, departures, arrivals, tcp_state);
    }
    set_semantic_error(error, 25, node);
    return false;
#endif
}

inline bool hydrate_tx_complete_event(
    ulong node,
    thread ulong *event,
    device ulong *error,
    const device ulong *in_service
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

// Cache each LP's earliest event time and validity for worklist construction. Until prepare
// finishes, no kernel changes the heap, active entries, stream headers or records used by
// the lookup. Reset writes channel snapshots to a separate region of `stream_state`.
static inline ulong round_scratch_cache(const device ulong *params) {
    return params[P_ROUND_SCRATCH_OFFSET];
}

static inline void store_fel_root(
    device ulong *stream_state,
    const device ulong *params,
    ulong node,
    bool present,
    ulong time
) {
    ulong slot = round_scratch_cache(params) + node * ROUND_SCRATCH_CACHE_WORDS;
    stream_state[slot] = present ? time : 0;
    stream_state[slot + 1] = present ? 1 : 0;
}

static inline bool load_fel_root(
    const device ulong *stream_state,
    const device ulong *params,
    ulong node,
    thread ulong &time
) {
    ulong slot = round_scratch_cache(params) + node * ROUND_SCRATCH_CACHE_WORDS;
    time = stream_state[slot];
    return stream_state[slot + 1] != 0;
}

// Each sweep reserves one row per threadgroup after the FEL root cache. Only lane zero writes
// its threadgroup's row. The next dispatch combines the rows after all writes are visible.
static inline ulong round_scratch_partials(const device ulong *params) {
    return params[P_ROUND_SCRATCH_OFFSET] +
        params[P_NODE_COUNT] * ROUND_SCRATCH_CACHE_WORDS;
}

static inline void store_round_partial(
    device ulong *stream_state,
    const device ulong *params,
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

static inline ulong load_round_partial(
    const device ulong *stream_state,
    const device ulong *params,
    ulong block,
    ulong slot
) {
    return stream_state[
        round_scratch_partials(params) +
        block * ROUND_SCRATCH_PARTIAL_WORDS +
        slot
    ];
}

// One count per threadgroup, sized for a grid as wide as `max(P_NODE_COUNT, 1)`.
// Reset writes every launched slot before prepare reads any of them.
static inline ulong round_scratch_compaction_counts(const device ulong *params) {
    return round_scratch_partials(params) +
        CONTROL_SWEEP_BLOCKS * ROUND_SCRATCH_PARTIAL_WORDS;
}

static inline void store_compaction_count(
    device ulong *stream_state,
    const device ulong *params,
    ulong block,
    ulong value
) {
    stream_state[round_scratch_compaction_counts(params) + block] = value;
}

static inline ulong load_compaction_count(
    const device ulong *stream_state,
    const device ulong *params,
    ulong block
) {
    return stream_state[round_scratch_compaction_counts(params) + block];
}

// Find the earliest valid FEL root in each threadgroup. An invalid result contributes
// nothing to the minimum, so empty threadgroups and grid geometry cannot change the frontier.
kernel void days_horizon_sweep(
    const device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *fel_meta [[buffer(7)]],
    const device ulong *fel_records [[buffer(8)]],
    device ulong *stream_state [[buffer(25)]],
    const device ulong *stream_records [[buffer(26)]],
    uint lane [[thread_index_in_threadgroup]],
    uint block [[threadgroup_position_in_grid]],
    uint block_size [[threads_per_threadgroup]],
    uint blocks [[threadgroups_per_grid]]
) {
    threadgroup ulong minima[1024];
    threadgroup uint validity[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    ) {
        return;
    }
    ulong first = ulong(block) * ulong(block_size) + ulong(lane);
    ulong stride = ulong(blocks) * ulong(block_size);
    ulong minimum = 0;
    bool valid = false;
    for (ulong node = first; node < params[P_NODE_COUNT]; node += stride) {
        ulong candidate = 0;
        bool present = fel_root_time(
            node,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records,
            candidate
        );
        // Reuse this lookup in both worklist passes.
        store_fel_root(stream_state, params, node, present, candidate);
        if (present && (!valid || candidate < minimum)) {
            minimum = candidate;
            valid = true;
        }
    }
    minima[lane] = minimum;
    validity[lane] = valid ? 1 : 0;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride_lanes = 512; stride_lanes != 0; stride_lanes >>= 1) {
        if (lane < stride_lanes) {
            if (
                validity[lane + stride_lanes] != 0 &&
                (
                    validity[lane] == 0 ||
                    minima[lane + stride_lanes] < minima[lane]
                )
            ) {
                minima[lane] = minima[lane + stride_lanes];
                validity[lane] = 1;
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane == 0) {
        store_round_partial(stream_state, params, block, 0, minima[0]);
        store_round_partial(stream_state, params, block, 1, ulong(validity[0]));
    }
}

// The sweep leaves the guard unchanged, so the combine reads only fresh partials.
// Lane zero publishes the frontier and exclusive horizon or marks the run complete.
kernel void days_horizon(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]]
) {
    threadgroup ulong minima[1024];
    threadgroup uint validity[1024];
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
    minima[lane] = minimum;
    validity[lane] = valid ? 1 : 0;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            if (
                validity[lane + stride] != 0 &&
                (
                    validity[lane] == 0 ||
                    minima[lane + stride] < minima[lane]
                )
            ) {
                minima[lane] = minima[lane + stride];
                validity[lane] = 1;
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane != 0) {
        return;
    }
    minimum = minima[0];
    if (
        validity[0] == 0 ||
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

// Reset LP errors and channel batches with one writer per entry. Each threadgroup publishes
// its eligible LP count or `NONE` if the round is disabled. Prepare can then test this
// snapshot without reading control words it updates.
kernel void days_round_reset(
    const device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    device ulong *lp_state [[buffer(18)]],
    device ulong *remote_meta [[buffer(19)]],
    device ulong *stream_state [[buffer(25)]],
#if DAYS_HPCC
    device ulong *tcp_state [[buffer(30)]],
#endif
    uint lane [[thread_index_in_threadgroup]],
    uint block [[threadgroup_position_in_grid]],
    uint block_size [[threads_per_threadgroup]],
    uint blocks [[threadgroups_per_grid]]
) {
    threadgroup ulong counts[1024];
    bool enabled = !(
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 0 ||
        control[C_ROUNDS] >= params[P_ROUND_CAPACITY]
    );
    if (!enabled) {
        if (lane == 0) {
            store_compaction_count(stream_state, params, block, NONE);
        }
        return;
    }

    ulong first = ulong(block) * ulong(block_size) + ulong(lane);
    ulong stride = ulong(blocks) * ulong(block_size);
    if (params[P_STREAMS_ENABLED] != 0) {
        // Snapshot the tail and count before producers write and consumers pop. With order
        // checks, the last word holds the greatest time below a positive exclusive horizon.
        // For a horizon of 2^64 that time is `NONE`. A zero horizon admits no events.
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
    if (first < params[P_NODE_COUNT]) {
        ulong node = first;
        ulong state = node * LP_STATE_WORDS;
        lp_state[state + L_ERROR] = 0;
        lp_state[state + L_ERROR_ARENA] = 0;
        lp_state[state + L_ERROR_NODE] = NONE;
        lp_state[state + L_ERROR_CAPACITY] = 0;
        lp_state[state + L_ERROR_DEMAND] = 0;
        if (params[P_STREAMS_ENABLED] == 0) {
            remote_meta[node * META_WORDS + 3] = 0;
        }
#if DAYS_HPCC
        ulong hpcc_base = params[P_HPCC_OFFSET];
        if (hpcc_base != NONE) {
            tcp_state[hpcc_base + HPCC_HEADER_WORDS + node * HPCC_LP_WORDS + HPCC_LP_OUT_COUNT] = 0;
        }
#endif
        ulong time;
        local_count = ulong(
            load_fel_root(stream_state, params, node, time) &&
            before_horizon(time, control)
        );
    }

    counts[lane] = local_count;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint offset = 1; offset < block_size; offset <<= 1) {
        ulong addend = lane >= offset ? counts[lane - offset] : 0;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        counts[lane] += addend;
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane + 1 == block_size) {
        store_compaction_count(stream_state, params, block, counts[lane]);
    }
}

// Skip disabled rounds using the count snapshot. Prefix sums across threadgroups and
// within each threadgroup give eligible LPs disjoint slots in ascending node order.
kernel void days_round_prepare(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *fel_meta [[buffer(7)]],
    const device ulong *fel_records [[buffer(8)]],
    device ulong *worklist [[buffer(13)]],
    device ulong *lp_state [[buffer(18)]],
    device ulong *remote_meta [[buffer(19)]],
    device ulong *stream_state [[buffer(25)]],
    const device ulong *stream_records [[buffer(26)]],
    uint lane [[thread_index_in_threadgroup]],
    uint block [[threadgroup_position_in_grid]],
    uint block_size [[threads_per_threadgroup]],
    uint blocks [[threadgroups_per_grid]]
) {
    threadgroup ulong counts[1024];
    threadgroup ulong block_base;
    threadgroup ulong active_total;
    ulong block_count = load_compaction_count(stream_state, params, block);
    if (block_count == NONE) {
        return;
    }

    ulong node = ulong(block) * ulong(block_size) + ulong(lane);
    ulong local_count = 0;
    if (node < params[P_NODE_COUNT]) {
        ulong time;
        if (
            load_fel_root(stream_state, params, node, time) &&
            before_horizon(time, control)
        ) {
            local_count += 1;
        }
    }

    counts[lane] = local_count;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint offset = 1; offset < block_size; offset <<= 1) {
        ulong addend = lane >= offset ? counts[lane - offset] : 0;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        counts[lane] += addend;
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    if (lane == 0) {
        ulong base = 0;
        ulong total = 0;
        for (ulong candidate = 0; candidate < blocks; ++candidate) {
            ulong count = load_compaction_count(stream_state, params, candidate);
            if (candidate < block) {
                base += count;
            }
            total += count;
        }
        block_base = base;
        active_total = total;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (active_total > params[P_WORKLIST_CAPACITY]) {
        if (block == 0 && lane == 0) {
            control[C_ERROR] = ERROR_CAPACITY;
            control[C_ERROR_ARENA] = ARENA_WORKLIST;
            control[C_ERROR_NODE] = NONE;
            control[C_ERROR_CAPACITY] = params[P_WORKLIST_CAPACITY];
            control[C_ERROR_DEMAND] = active_total;
            device uint *drain_dispatch =
                reinterpret_cast<device uint *>(control + C_INDIRECT_OFFSET_WORDS);
            drain_dispatch[0] = 0;
            drain_dispatch[1] = 1;
            drain_dispatch[2] = 1;
        }
        return;
    }

    if (local_count != 0) {
        ulong write = block_base + counts[lane] - local_count;
        worklist[write] = node;
        lp_state[node * LP_STATE_WORDS + L_FINISHED] = 0;
    }
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (lane == 0 && block + 1 == blocks) {
        ulong active = active_total;
        device uint *drain_dispatch =
            reinterpret_cast<device uint *>(control + C_INDIRECT_OFFSET_WORDS);
        control[C_ACTIVE] = active;
        control[C_OUTBOX] = 0;
        control[C_CONTINUATION] = 1;
        drain_dispatch[0] = uint(
            (active + params[P_ROUND_THREADS] - 1) / params[P_ROUND_THREADS]
        );
        drain_dispatch[1] = 1;
        drain_dispatch[2] = 1;
    }
}

kernel void days_round(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    device ulong *node_state [[buffer(2)]],
    device ulong *generators [[buffer(3)]],
    const device ulong *flows [[buffer(4)]],
    const device ulong *routes [[buffer(5)]],
    const device ulong *links [[buffer(6)]],
    device ulong *fel_meta [[buffer(7)]],
    device ulong *fel_records [[buffer(8)]],
    device ulong *queue_meta [[buffer(9)]],
    device ulong *queue_records [[buffer(10)]],
    device ulong *in_service [[buffer(11)]],
    const device ulong *worklist [[buffer(13)]],
    device ulong *summary [[buffer(14)]],
    device ulong *observed [[buffer(15)]],
    device ulong *departures [[buffer(16)]],
    device ulong *arrivals [[buffer(17)]],
    device ulong *lp_state [[buffer(18)]],
    device ulong *remote_meta [[buffer(19)]],
    device ulong *remote_staging [[buffer(20)]],
    device ulong *observation_meta [[buffer(21)]],
    device ulong *stream_state [[buffer(25)]],
    device ulong *stream_records [[buffer(26)]],
    device ulong *scheduler_state [[buffer(27)]],
#if DAYS_HPCC
    visible_function_table<HpccArmFn> hpcc_arms [[buffer(29)]],
#endif
    device ulong *tcp_state [[buffer(30)]],
    uint active_index [[thread_position_in_grid]]
) {
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 1 ||
        active_index >= control[C_ACTIVE]
    ) {
        return;
    }
    ulong node = worklist[active_index];
    device ulong *state = lp_state + node * LP_STATE_WORDS;
    if (state[L_FINISHED] != 0 || state[L_ERROR] != 0) {
        return;
    }

    ulong dispatch_transitions = 0;
    while (dispatch_transitions < params[P_TRANSITION_CAPACITY]) {
        ulong event[EVENT_WORDS];
        ulong selected_active;
        ulong selected_stream;
        if (!fel_peek(
            node,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records,
            event,
            selected_active,
            selected_stream
        ) || !before_horizon(event[E_TIME], control)) {
            state[L_FINISHED] = 1;
            return;
        }
        ulong popped_timer_owner;
        if (!fel_pop_selected(
            node,
            selected_active,
            selected_stream,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records,
            tcp_state,
            event,
            popped_timer_owner
        )) {
            set_semantic_error(state, 26, node);
            return;
        }
        if (!hydrate_tx_complete_event(node, event, state, in_service)) {
            return;
        }
        if (!dispatch_event(
            node,
            event,
            popped_timer_owner,
            state,
            params,
            node_state,
            generators,
            flows,
            routes,
            links,
            fel_meta,
            fel_records,
            queue_meta,
            queue_records,
            in_service,
            scheduler_state,
            remote_meta,
            remote_staging,
            stream_state,
            stream_records,
            summary,
            observation_meta,
            observed,
            departures,
            arrivals,
#if DAYS_HPCC
            hpcc_arms,
#endif
            tcp_state
        )) {
            return;
        }
        // Check stage successors after dispatch emits the transition's events.
        if (DAYS_MECHANISMS && params[P_STAGE_OFFSET] != NONE && !stage_after_event(
                node, event, state, params, node_state, generators, fel_meta, fel_records,
                queue_meta, queue_records, remote_meta, remote_staging, stream_state,
                stream_records, summary, observation_meta, observed, tcp_state)) {
            return;
        }
        if (state[L_TRANSITIONS] == NONE) {
            set_semantic_error(state, 27, node);
            return;
        }
        state[L_TRANSITIONS] += 1;
        dispatch_transitions += 1;
    }
}

// Only worklist LPs ran. Each lane visits them in ascending order, so reducing its first
// fault by minimum gives the lowest faulting LP ID. An OR detects any unfinished LP.
kernel void days_round_control_sweep(
    const device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *worklist [[buffer(13)]],
    const device ulong *lp_state [[buffer(18)]],
    device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]],
    uint block [[threadgroup_position_in_grid]],
    uint block_size [[threads_per_threadgroup]],
    uint blocks [[threadgroups_per_grid]]
) {
    threadgroup ulong first_errors[1024];
    threadgroup uint unfinished_lanes[1024];
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 1
    ) {
        return;
    }

    ulong first = ulong(block) * ulong(block_size) + ulong(lane);
    ulong stride = ulong(blocks) * ulong(block_size);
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
    first_errors[lane] = first_error;
    unfinished_lanes[lane] = unfinished;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride_lanes = 512; stride_lanes != 0; stride_lanes >>= 1) {
        if (lane < stride_lanes) {
            first_errors[lane] = min(first_errors[lane], first_errors[lane + stride_lanes]);
            unfinished_lanes[lane] |= unfinished_lanes[lane + stride_lanes];
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane == 0) {
        store_round_partial(stream_state, params, block, 0, first_errors[0]);
        store_round_partial(
            stream_state,
            params,
            block,
            1,
            ulong(unfinished_lanes[0])
        );
    }
}

// An LP error takes precedence over relaunch or exchange. Report the lowest faulting LP ID.
kernel void days_round_control(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *lp_state [[buffer(18)]],
    const device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]]
) {
    threadgroup ulong first_errors[1024];
    threadgroup uint unfinished_lanes[1024];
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
    first_errors[lane] = first_error;
    unfinished_lanes[lane] = unfinished;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            first_errors[lane] = min(first_errors[lane], first_errors[lane + stride]);
            unfinished_lanes[lane] |= unfinished_lanes[lane + stride];
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane != 0) {
        return;
    }
    if (first_errors[0] != NONE) {
        ulong state = first_errors[0] * LP_STATE_WORDS;
        control[C_ERROR] = lp_state[state + L_ERROR];
        control[C_ERROR_ARENA] = lp_state[state + L_ERROR_ARENA];
        control[C_ERROR_NODE] = lp_state[state + L_ERROR_NODE];
        control[C_ERROR_CAPACITY] = lp_state[state + L_ERROR_CAPACITY];
        control[C_ERROR_DEMAND] = lp_state[state + L_ERROR_DEMAND];
    } else if (unfinished_lanes[0] != 0) {
        control[C_RELAUNCHES] += 1;
    } else {
        control[C_CONTINUATION] = 2;
    }
}

// Without streams, one threadgroup scans producer counts in node order to assign disjoint
// outbox ranges and check capacity. Streams write directly to channel rings.
kernel void days_exchange_prefix(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    device ulong *remote_meta [[buffer(19)]],
    uint lane [[thread_index_in_threadgroup]]
) {
    threadgroup ulong sums[1024];
    threadgroup uint exceeded[1024];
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
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint offset = 1; offset < 1024; offset <<= 1) {
        ulong left_sum = lane >= offset ? sums[lane - offset] : 0;
        uint left_exceeded = lane >= offset ? exceeded[lane - offset] : 0;
        ulong own_sum = sums[lane];
        uint own_exceeded = exceeded[lane];
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (lane >= offset) {
            uint combined_exceeded = left_exceeded | own_exceeded;
            ulong combined_sum = saturating_add_ulong(left_sum, own_sum);
            combined_exceeded |= uint(combined_sum > capacity);
            sums[lane] = combined_sum;
            exceeded[lane] = combined_exceeded;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }

    if (lane == 0 && exceeded[1023] != 0) {
        control[C_ERROR] = ERROR_CAPACITY;
        control[C_ERROR_ARENA] = ARENA_OUTBOX;
        control[C_ERROR_NODE] = NONE;
        control[C_ERROR_CAPACITY] = capacity;
        control[C_ERROR_DEMAND] = sums[1023];
    }
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (exceeded[1023] != 0) {
        return;
    }

    ulong write = sums[lane] - local_sum;
    for (ulong producer = start; producer < end; ++producer) {
        ulong base = producer * META_WORDS;
        remote_meta[base + 2] = write;
        write += remote_meta[base + 3];
    }
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (lane == 0) {
        control[C_OUTBOX] = sums[1023];
    }
}

// Without streams, copy each producer's staged events into its assigned outbox range.
kernel void days_exchange_scatter(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    device ulong *outbox [[buffer(12)]],
    const device ulong *remote_meta [[buffer(19)]],
    const device ulong *remote_staging [[buffer(20)]],
    uint global_thread [[thread_position_in_grid]]
) {
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2 ||
        global_thread >= params[P_NODE_COUNT]
    ) {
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
// Test-only check of the merged active list. Verify capacity, ownership, uniqueness and
// head keys. A nonempty heap must have its sole entry at index zero. Each other entry must
// name a nonempty stream. The host compares the total entries for streams with the count
// of nonempty streams. With no local mismatches the former can never exceed the latter,
// so equal totals over the run rule out missing entries in any round.
void merge_audit(
    ulong node,
    const device ulong *params,
    const device ulong *fel_meta,
    const device ulong *fel_records,
    device ulong *stream_state,
    const device ulong *stream_records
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
        bool from_heap = false;
        if (stream == NONE) {
            none_entries += 1;
            if (heap) {
                record = fel_meta[node * META_WORDS] * EVENT_WORDS;
                from_heap = true;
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
            } else if (stream < params[P_STREAM_COUNT]) {
                // The hooks region's per-flow source table follows the LP rows.
                owned = stream_state[
                    params[P_MERGE_AUDIT_OFFSET] +
                    params[P_NODE_COUNT] * MERGE_AUDIT_WORDS +
                    stream - params[P_GENERATOR_STREAM_BASE]
                ] == node;
            }
            if (owned && stream_state[stream * META_WORDS + 3] != 0) {
                ulong capacity = stream_state[stream * META_WORDS + 1];
                ulong physical = stream_state[stream * META_WORDS + 2] % max(capacity, 1ul);
                record = stream_record_offset(stream, physical, params, stream_state);
            }
        }
        if (record == NONE) {
            mismatches += 1;
            continue;
        }
        for (uint word = 0; word < 4; ++word) {
            ulong expected = from_heap ? fel_records[record + word] : stream_records[record + word];
            if (stream_state[entry + 1 + word] != expected) {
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
    // Other threads may be publishing channel counts. Reconstruct the final occupancy
    // from the immutable snapshot, consumer pops and producer batch size.
    ulong nonempty = 0;
    for (
        ulong stream = node;
        stream < params[P_STREAM_COUNT];
        stream += params[P_NODE_COUNT]
    ) {
        ulong count;
        if (stream < params[P_SERVICE_STREAM_BASE]) {
            ulong batch = params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS;
            count = stream_state[batch + 2] - stream_state[VISIBILITY_ROW(params, stream) + 1] +
                stream_state[batch];
        } else {
            count = stream_state[stream * META_WORDS + 3];
        }
        nonempty += ulong(count != 0);
    }
    RECORD_MERGE(params, stream_state, node, MA_MISMATCHES, mismatches);
    RECORD_MERGE(params, stream_state, node, MA_NONEMPTY_STREAMS, nonempty);
    RECORD_MERGE(params, stream_state, node, MA_STREAM_ENTRIES, stream_entries);
}

// Before publishing a batch, check that only pops reduced the count and that the tail
// did not move. The batch must fit beside the starting count and match the producer's
// hash in emission order. Record each failed check separately for the test hooks.
void visibility_audit(
    ulong node,
    ulong channel,
    const device ulong *params,
    device ulong *stream_state,
    const device ulong *stream_records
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

kernel void days_exchange_merge(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    device ulong *fel_meta [[buffer(7)]],
    device ulong *fel_records [[buffer(8)]],
    const device ulong *outbox [[buffer(12)]],
    device ulong *lp_state [[buffer(18)]],
    const device ulong *remote_meta [[buffer(19)]],
    const device ulong *inbound_meta [[buffer(22)]],
    const device ulong *inbound_producers [[buffer(23)]],
    device ulong *merge_cursors [[buffer(24)]],
    device ulong *stream_state [[buffer(25)]],
    const device ulong *stream_records [[buffer(26)]],
    device ulong *tcp_state [[buffer(30)]],
    uint target [[thread_position_in_grid]]
) {
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2 ||
        target >= params[P_NODE_COUNT]
    ) {
        return;
    }
#if DAYS_HPCC
    if (!hpcc_exchange_merge_node(
            ulong(target), lp_state + ulong(target) * LP_STATE_WORDS, params, inbound_meta,
            inbound_producers, tcp_state)) {
        return;
    }
#endif
    if (params[P_STREAMS_ENABLED] != 0) {
        // Local pushes, pops and timer removals maintain the active list. For each inbound
        // channel, publish the producer's batch by increasing the count. Append its head
        // only when the channel was empty and the batch makes it nonempty.
        //
        // The inbound prefix ends at the service stream. The list has one slot per owned
        // stream, including generators, plus one for the heap. Restore the heap to index zero
        // when present. Other entries can appear in any order because the next event is the
        // unique minimum over the list.
        ulong meta =
            params[P_LP_STREAM_META_OFFSET] +
            ulong(target) * LP_STREAM_META_WORDS;
        ulong declared = stream_state[meta];
        ulong declared_count = stream_state[meta + 1];
        ulong active = stream_state[meta + 2];
        ulong active_count = stream_state[meta + 3];
        RECORD_MERGE(params, stream_state, target, MA_INVOCATIONS, 1);
        if (
            active_count > 1 &&
            fel_meta[ulong(target) * META_WORDS + 3] != 0 &&
            stream_state[active] != NONE
        ) {
            for (ulong index = 1; index < active_count; ++index) {
                ulong entry = active + index * ACTIVE_STREAM_ENTRY_WORDS;
                if (stream_state[entry] == NONE) {
                    for (uint word = 0; word < ACTIVE_STREAM_ENTRY_WORDS; ++word) {
                        ulong value = stream_state[active + word];
                        stream_state[active + word] = stream_state[entry + word];
                        stream_state[entry + word] = value;
                    }
                    break;
                }
            }
        }
        for (ulong index = 0; index < declared_count; ++index) {
            ulong stream = stream_state[declared + index];
            RECORD_MERGE(params, stream_state, target, MA_STREAMS_READ, 1);
            if (stream >= params[P_SERVICE_STREAM_BASE]) {
                break;
            }
#ifdef DAYS_MERGE_AUDIT
            visibility_audit(target, stream, params, stream_state, stream_records);
#endif
            ulong written = stream_state[
                params[P_CHANNEL_BATCH_OFFSET] + stream * CHANNEL_BATCH_WORDS
            ];
            if (written == 0) {
                continue;
            }
            ulong stream_base = stream * META_WORDS;
            ulong count = stream_state[stream_base + 3];
            stream_state[stream_base + 3] = count + written;
#ifdef DAYS_CHANNEL_HIGH_WATER
            ulong slot = params[P_CHANNEL_HIGH_WATER_OFFSET] + stream;
            stream_state[slot] = max(stream_state[slot], count + written);
#endif
            RECORD_STREAM_HIGH_WATER(params, stream_state, stream, count + written);
            if (count == 0) {
                ulong entry = active + active_count * ACTIVE_STREAM_ENTRY_WORDS;
                active_count += 1;
                RECORD_MERGE(params, stream_state, target, MA_APPENDED, 1);
                stream_state[entry] = stream;
                ulong capacity = stream_state[stream_base + 1];
                ulong physical = stream_state[stream_base + 2] % max(capacity, 1ul);
                ulong record = stream_record_offset(
                    stream,
                    physical,
                    params,
                    stream_state
                );
                for (uint word = 0; word < 4; ++word) {
                    stream_state[entry + 1 + word] = stream_records[record + word];
                }
            }
        }
        stream_state[meta + 3] = active_count;
#ifdef DAYS_MERGE_AUDIT
        merge_audit(
            target,
            params,
            fel_meta,
            fel_records,
            stream_state,
            stream_records
        );
#endif
        return;
    }
    ulong inbound_base = ulong(target) * INBOUND_META_WORDS;
    ulong edge_start = inbound_meta[inbound_base];
    ulong edge_count = inbound_meta[inbound_base + 1];
    for (ulong edge = edge_start; edge < edge_start + edge_count; ++edge) {
        merge_cursors[edge] = 0;
    }

    device ulong *error = lp_state + ulong(target) * LP_STATE_WORDS;
    while (true) {
        ulong best_edge = NONE;
        ulong best_slot = 0;
        for (ulong edge = edge_start; edge < edge_start + edge_count; ++edge) {
            ulong producer = inbound_producers[edge];
            ulong producer_base = producer * META_WORDS;
            ulong count = remote_meta[producer_base + 3];
            ulong cursor = merge_cursors[edge];
            while (cursor < count) {
                ulong slot = remote_meta[producer_base + 2] + cursor;
                if (outbox[slot * EVENT_WORDS + E_TARGET] == target) {
                    break;
                }
                cursor += 1;
            }
            merge_cursors[edge] = cursor;
            if (cursor == count) {
                continue;
            }
            ulong slot = remote_meta[producer_base + 2] + cursor;
            if (
                best_edge == NONE ||
                stored_key_less(outbox, slot, best_slot)
            ) {
                best_edge = edge;
                best_slot = slot;
            }
        }
        if (best_edge == NONE) {
            break;
        }
        ulong event[EVENT_WORDS];
        copy_device_to_thread(outbox, best_slot, event);
        if (before_horizon(event[E_TIME], control)) {
            set_semantic_error(error, 28, target);
            return;
        }
        if (!heap_push(
            target,
            event,
            error,
            params,
            fel_meta,
            fel_records,
            tcp_state
        )) {
            return;
        }
        merge_cursors[best_edge] += 1;
    }
}

// Find the lowest faulting LP ID and, for full observations, reduce the three log counts
// and capacity flags. Saturating addition of nonnegative counts gives the same clamped sum
// under any grouping. No partial exceeds the total, and the root tests the total too,
// so each flag records exactly whether the clamped count exceeds capacity.
kernel void days_round_finalize_sweep(
    const device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *lp_state [[buffer(18)]],
    const device ulong *observation_meta [[buffer(21)]],
    device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]],
    uint block [[threadgroup_position_in_grid]],
    uint block_size [[threads_per_threadgroup]],
    uint blocks [[threadgroups_per_grid]]
) {
    threadgroup ulong values[1024];
    threadgroup uint exceeded[1024];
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
    ulong first = ulong(block) * ulong(block_size) + ulong(lane);
    ulong stride = ulong(blocks) * ulong(block_size);
    for (ulong node = first; node < params[P_NODE_COUNT]; node += stride) {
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
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride_lanes = 512; stride_lanes != 0; stride_lanes >>= 1) {
        if (lane < stride_lanes) {
            values[lane] = min(values[lane], values[lane + stride_lanes]);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane == 0) {
        store_round_partial(stream_state, params, block, 0, values[0]);
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    for (uint log = 0; log < 3; ++log) {
        values[lane] = local_totals[log];
        exceeded[lane] = local_exceeded[log];
        threadgroup_barrier(mem_flags::mem_threadgroup);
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
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        if (lane == 0) {
            store_round_partial(stream_state, params, block, 1 + log * 2, values[0]);
            store_round_partial(
                stream_state,
                params,
                block,
                2 + log * 2,
                ulong(exceeded[0])
            );
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
}

// Check LP errors before log capacities. Streams with summary observations skip the
// sweep and finish without reading its partials.
kernel void days_round_finalize(
    device ulong *control [[buffer(0)]],
    const device ulong *params [[buffer(1)]],
    const device ulong *lp_state [[buffer(18)]],
    const device ulong *stream_state [[buffer(25)]],
    uint lane [[thread_index_in_threadgroup]]
) {
    threadgroup ulong values[1024];
    threadgroup uint exceeded[1024];
    // Only lane zero publishes a streams + Summary round. Select it from immutable
    // parameters before any other lane can read the continuation word it clears.
    bool fast = !DAYS_HPCC && params[P_STREAMS_ENABLED] != 0 && params[P_FULL_OBSERVATIONS] == 0;
    if (fast && lane != 0) {
        return;
    }
    if (
        control[C_ERROR] != 0 ||
        control[C_DONE] != 0 ||
        control[C_CONTINUATION] != 2
    ) {
        return;
    }

    if (fast) {
        control[C_CONTINUATION] = 0;
        control[C_ROUNDS] += 1;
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
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for (uint stride = 512; stride != 0; stride >>= 1) {
        if (lane < stride) {
            values[lane] = min(values[lane], values[lane + stride]);
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    if (lane == 0 && values[0] != NONE) {
        ulong state = values[0] * LP_STATE_WORDS;
        control[C_ERROR] = lp_state[state + L_ERROR];
        control[C_ERROR_ARENA] = lp_state[state + L_ERROR_ARENA];
        control[C_ERROR_NODE] = lp_state[state + L_ERROR_NODE];
        control[C_ERROR_CAPACITY] = lp_state[state + L_ERROR_CAPACITY];
        control[C_ERROR_DEMAND] = lp_state[state + L_ERROR_DEMAND];
    }
    threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    if (values[0] != NONE) {
        return;
    }
    // Complete the reduction-result read before reusing the threadgroup scratch planes.
    threadgroup_barrier(mem_flags::mem_threadgroup);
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
        threadgroup_barrier(mem_flags::mem_threadgroup);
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
            threadgroup_barrier(mem_flags::mem_threadgroup);
        }
        if (lane == 0 && exceeded[0] != 0 && control[C_ERROR] == 0) {
            control[C_ERROR] = ERROR_CAPACITY;
            control[C_ERROR_ARENA] = arenas[log];
            control[C_ERROR_NODE] = NONE;
            control[C_ERROR_CAPACITY] = capacities[log];
            control[C_ERROR_DEMAND] = values[0];
        }
        threadgroup_barrier(mem_flags::mem_device | mem_flags::mem_threadgroup);
    }
    if (lane == 0 && control[C_ERROR] == 0) {
        control[C_CONTINUATION] = 0;
        control[C_ROUNDS] += 1;
    }
}

// After a successful attempt, gather live records for readback. One thread owns each
// entity. The host assigns disjoint destinations by prefix sum of live counts in decode
// order. Ring slots follow `CompactionEntity::live_record_slots`. Only the dedicated
// destination buffer is writable, so gathering leaves simulation state unchanged.
constant uint COMPACT_PLAN_ROW_WORDS = 5;

kernel void days_compact_gather(
    device ulong *destination [[buffer(0)]],
    const device ulong *source [[buffer(1)]],
    const device ulong *plan [[buffer(2)]],
    const device ulong *args [[buffer(3)]],
    uint entity [[thread_position_in_grid]]
) {
    ulong entity_count = args[0];
    ulong record_words = args[1];
    bool ring = args[2] != 0;
    if (ulong(entity) >= entity_count) {
        return;
    }
    const device ulong *row = plan + ulong(entity) * COMPACT_PLAN_ROW_WORDS;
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
