//! Exact execution contracts and the scalar oracle for the Days executor.
//!
//! Fixed-width event records and exact integer-time helpers form the common input contract for
//! later CPU and GPU executors. The scalar backend defines their executable reference behavior.

pub mod adaptive;
mod aqm_trace;
pub mod bbr;
mod certificate_capture;
pub mod cpu;
#[cfg(feature = "cuda")]
pub mod cuda;
mod dcqcn;
mod device_bbr;
mod device_capacity;
#[cfg(any(
    test,
    feature = "cuda",
    all(feature = "metal", target_vendor = "apple")
))]
mod device_compaction;
mod device_credit;
mod device_event_record;
mod device_falcon;
mod device_hpcc;
#[cfg(any(
    test,
    feature = "cuda",
    all(feature = "metal", target_vendor = "apple")
))]
mod device_mechanism;
mod device_pfc;
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
mod device_plane;
mod device_ports;
mod device_sack;
mod device_scheduler;
pub mod device_sizing;
mod device_spray;
#[cfg(any(
    test,
    feature = "cuda",
    all(feature = "metal", target_vendor = "apple")
))]
mod device_stage;
pub mod ecn_ramp;
pub mod event;
pub mod falcon;
pub mod falcon_cc;
pub mod falcon_window;
mod fel;
pub mod image;
// `build.rs` and each backend use a part of it.
#[allow(dead_code)]
mod kernel_modules;
pub mod mark_point;
mod mechanism_trace;

/// Shared vocabulary for the lowering manifest and the runtime stage certificate.
pub mod collective_csv {
    pub use crate::mechanism_trace::{
        channel_policy, chunk_policy, collective_algorithm, collective_phase, flow_phase,
        seeded_matrix,
    };
}

pub mod broadcast;
pub mod hierarchy;
pub mod hpcc;
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
mod merge_audit;
#[cfg(all(feature = "metal", target_vendor = "apple"))]
pub mod metal;
pub mod model;
pub mod nscc;
pub mod nvls;
mod packet_store;
mod packet_words;
pub mod partition;
pub mod phase_marks;
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
mod planner_capacity;
pub mod plb;
pub mod recursive;
mod result;
mod roce;
pub mod roce_selective;
pub mod sack;
pub mod safe_horizon;
pub mod scalar;
mod seeded_matrix;
mod splitmix;
pub mod spray;
mod stage_index;
mod stage_sizing;
mod state_digest;
pub mod swift;
pub mod tcp;
mod tcp_ledger;
mod tcp_ledger_ring;
pub mod tcp_trace;
pub mod time;
pub mod trees;
pub mod trim;
pub mod validate;

/// Optional driver-thread observer. Workers and kernels never access the sink.
pub trait Progress {
    /// Called at batch boundaries before doing any work to collect a sample.
    fn ready(&self) -> bool {
        true
    }

    /// Simulated time and cumulative events in the current execution attempt.
    fn update(&mut self, simulated_ns: u64, events: u128);
}

pub use aqm_trace::{AqmTraceError, aqm_transitions_csv, packet_kind as packet_kind_name};
pub use certificate_capture::{
    CaptureRequest, CertificateCaptureError, EcmpPendingEventRecord, EcmpPendingKind,
    EcmpRemoteArrivalRecord, EcmpTxCompleteRecord, EcmpTxStartRecord, ProducerWitnesses,
    ScalarCertificateCapture, TailDropDisposition, TailDropEventRecord, TailDropUpstreamTxRecord,
    TransportWitnesses, ecmp_transitions_csv, ensure_from_zero_image,
    run_scalar_with_certificate_capture, run_scalar_with_witnesses, taildrop_transitions_csv,
};
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub use cpu::take_unreferenced_cpu_packets_for_testing;
pub use cpu::{
    CpuConfig, CpuFaultInjection, CpuFaultKind, CpuPinning, CpuRoundMetrics, CpuRoundRecords,
    CpuRun, CpuRunTotals, StaticPartitionPolicy, run_cpu, run_cpu_with_observations,
};
#[cfg(all(feature = "cuda", feature = "planner-test-hooks"))]
#[doc(hidden)]
pub use cuda::assert_cuda_planner_bit_equal_for_testing;
#[cfg(feature = "cuda")]
pub use cuda::{
    CudaArena, CudaConfig, CudaDevicePlan, CudaError, CudaExecutor, CudaInitializationTimings,
    CudaMemoryLayout, CudaRun, cuda_device_count, cuda_device_plans, run_cuda,
    run_cuda_with_observations,
};
#[cfg(all(feature = "cuda", feature = "planner-test-hooks"))]
#[doc(hidden)]
pub use cuda::{
    CudaPartitionPlanReport, cuda_partition_plan_report_for_testing,
    cuda_single_partition_plan_is_whole_for_testing, mechanism_plane_words_cuda_for_testing,
    pfc_state_scans_cuda_plan_for_testing, size_cuda_plan_for_testing,
};
pub use dcqcn::{
    DCQCN_ALPHA_ONE, DcqcnAdvance, DcqcnArithmeticError, DcqcnController, DcqcnControllerConfig,
    DcqcnTransitionKind, DcqcnTransitionRecord,
};
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub use device_capacity::channel_high_water_words_read_for_testing;
pub use device_capacity::{
    CapacityRetryRecord, CapacityWarmStart, ChannelStreamCapacityLevel, DeviceCapacityCaps,
    DeviceCapacityFloors,
};
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
pub use device_mechanism::RoundKernel;
pub use device_sizing::{
    DeviceEventArenaSizing, DevicePlaneSizing, DeviceSizingError, DeviceSizingReport,
    MechanismPlaneWords, size_default_device_plan,
};
pub use event::{
    Event, EventFelClass, EventKey, EventKind, FlowId, LinkId, NodeId, PayloadId, event_fel_class,
    event_phase,
};
pub use hpcc::{
    CreditIntQueueState, HostHpccState, HpccConfig, HpccControlState, HpccDataHeader,
    HpccGenerator, HpccHistoryEntry, HpccIntHop, HpccLinkSample, HpccPacketInt, HpccSenderHistory,
    PfcIntQueueState, SwitchIntState,
};
pub use image::{
    BbrHost, CREDIT_RETURN_FRAME_BYTES, CollectiveAlgorithm, CollectiveChannelPolicy,
    CollectiveChunkPolicy, CollectivePhase, CollectiveStage, CollectiveStageIdentity, ComputeStage,
    ConstantGenerator, CreditEgressState, CreditIngressState, CreditQueueState, CreditReturnHeader,
    EcnCodepoint, FalconHandle, FalconHost, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState,
    GeneratorFeedbackState, GeneratorStatus, GeneratorTermination, HostLinkExtra, HostPfcState,
    HostState, LinkDescriptor, NodeDescriptor, PacketDescriptor, PacketKind, PfcHeader,
    PfcIngressState, PfcQueueState, RemoteChannel, RendezvousStage, RendezvousTask, RoceAckHeader,
    RoceCongestionControl, RoceDataHeader, RoceGenerator, RoceNackMark, RoceNackReason,
    RoceNsccAckHeader, RocePacer, RoceReceiverState, RoceSelectiveNackHeader, RoceTrimmedHeader,
    SackHost, SackPort, SackReplies, SackReply, ScheduledEmission, SeededCollective,
    SimulationImage, StageDependencies, StageOperation, StagePredecessors, StageRole, StageStream,
    SwiftAckHeader, SwiftDataHeader, SwiftGenerator, SwiftHostReceivers, SwiftReceiverState,
    SwiftRxReservation, SwitchLinkControl, SwitchQueueState, SwitchState, TcpAckHeader,
    TcpDataHeader, TcpGenerator, TcpReceiveRange, TcpReceiverState, TcpReceivers, TcpSackAckHeader,
    TcpTimerState, default_propagation_ns,
};
pub use mechanism_trace::{
    CollectiveActivationCause, CollectiveProgressRecord, CollectiveStageKind, CollectiveTraceError,
    DrrTransitionRecord, FifoTransitionKind, FifoTransitionRecord, MechanismTraceError,
    MechanismTransitionRecord, PfcControlAction, PfcControlTransitionRecord, PfcOccupancyAction,
    PfcThresholdTransitionRecord, SchedulerPacket, SchedulerTraceError, SpTransitionKind,
    SpTransitionRecord, WfqQueuedPacket, WfqReplayState, WfqTransitionKind, WfqTransitionRecord,
    WrrTransitionRecord, collective_transitions_csv, dcqcn_transitions_csv, drr_transitions_csv,
    fifo_transitions_csv, pfc_transitions_csv, roce_receiver_transitions_csv,
    roce_selective_receiver_transitions_csv, roce_selective_sender_transitions_csv,
    roce_sender_transitions_csv, sp_transitions_csv, wfq_transitions_csv, wrr_transitions_csv,
};
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
#[doc(hidden)]
pub use merge_audit::{MergeAuditRow, take_merge_audit_for_testing};
#[cfg(all(
    feature = "metal",
    feature = "planner-test-hooks",
    target_vendor = "apple"
))]
#[doc(hidden)]
pub use metal::assert_metal_planner_bit_equal_for_testing;
#[cfg(all(feature = "metal-test-hooks", target_vendor = "apple"))]
#[doc(hidden)]
pub use metal::{
    ArenaOccupancyHighWater, DominantArenaHighWater, take_dominant_arena_high_water_for_testing,
};
#[cfg(all(feature = "metal", target_vendor = "apple"))]
pub use metal::{
    MetalArena, MetalConfig, MetalError, MetalExecutor, MetalInitializationTimings,
    MetalMemoryLayout, MetalRun, run_metal, run_metal_with_observations,
};
#[cfg(all(
    feature = "metal",
    feature = "planner-test-hooks",
    target_vendor = "apple"
))]
#[doc(hidden)]
pub use metal::{mechanism_plane_words_metal_for_testing, size_metal_plan_for_testing};
pub use model::{
    DropMarkPolicy, DrrSchedulerState, EcnRampPolicy, ExactRational, NodeKind, SchedulerKind,
    TransitionHandler, WfqSchedulerState, WrrSchedulerState, resolve_transition,
};
pub use roce::{
    RoceEmission, RocePacerState, RoceReceiverAction, RoceReceiverRecord, RoceReceiverView,
    RoceSenderKind, RoceSenderRecord, RoceSenderView, RoceTransitionRecord,
};
pub use roce_selective::{
    HostSelectiveRoceState, MAX_REORDER_PACKETS, MIN_SELECTIVE_ACK_SIZE_BYTES,
    RoceSelectiveAckHeader, RoceSelectiveReceiverAction, RoceSelectiveReceiverRecord,
    RoceSelectiveReceiverState, RoceSelectiveReceiverView, RoceSelectiveSenderKind,
    RoceSelectiveSenderRecord, RoceSelectiveSenderState, RoceSelectiveSenderView,
    RoceSelectiveTransitionRecord,
};
pub use safe_horizon::{
    LpRoundWork, RoundMetrics, ScalarRoundRun, run_scalar_rounds,
    run_scalar_rounds_with_observations,
};
pub use scalar::{
    AqmTransitionAction, AqmTransitionRecord, ArrivalDisposition, DiagnosticPlanes, ExecutionError,
    ObservationMode, PacketArrivalObservation, PacketDeparture, RunResult, RunSummary,
    TcpTransitionInput, TcpTransitionRecord, run_scalar, run_scalar_with_observations,
};
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub use scalar::{ControlInsertScans, take_control_insert_scans_for_testing};
pub use seeded_matrix::{Inadmissible, RoutingSkew, SeededAllToAll};
pub use spray::{
    DecodedPath, MAX_ENTROPY_COUNT, NONE_EV, SprayConfig, SprayEpochCache, SprayFabric,
    SprayFabricKind, SprayFeedbackState, SprayFlowState, SprayImage, SprayMode, SprayPacketChoice,
    SprayRunState,
};
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub use stage_sizing::stage_widths_for_testing;
pub use state_digest::state_digest;
pub use swift::{
    SWIFT_MAX_CWND_PACKETS, SWIFT_MAX_RX_LEVEL, SWIFT_MAX_RX_PACKETS, SWIFT_MAX_TIME_NS,
    SWIFT_NIC_DECREASE, SWIFT_NIC_INCREASE, SWIFT_Q16, SWIFT_RETRANSMIT_LIMIT,
    SWIFT_RETRANSMIT_TIMEOUT_SCALAR, SWIFT_SCALE_TABLE_LEN, SwiftFeedbackKind, SwiftRefusal,
    SwiftScaleTable, SwiftTransitionKind, SwiftTransitionRecord,
};
pub use tcp::{CUBIC_WINDOW_SCALE, DCTCP_SCALE, DctcpWindow, TcpCongestionControl, TcpPhase};
pub use tcp_trace::{TcpTraceError, tcp_transitions_csv};
pub use time::{TimeError, link_arrival_time_ns, serialization_time_ns};
pub use validate::spray::observed_route;
pub use validate::{
    Backend, RunImage, ValidatedImage, ValidationError, pfc_line_rate_bytes,
    pfc_required_headroom_bytes, validate,
};
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub use validate::{
    assert_validate_flow_index_equivalent_for_testing,
    assert_validate_generator_index_equivalent_for_testing, take_generator_passes_for_testing,
    validate_flow_index_builds_stage_lookups_for_testing,
};

#[cfg(feature = "viz")]
pub mod viz;
