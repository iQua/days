import Proof.Accept.CardRows
import Proof.Accept.Receivers
import Proof.Accept.Paths

/-! # The premises about the senders and receivers of one compiled image

`transport_premises` runs, for each sender and receiver of the image `compiled` of the open namespace, the checks
that the validator makes of its state. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start
open HostArm (kindOf)

theorem not_none : image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq .Dcqcn .None = ok false := by
  unfold image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq; rfl

theorem none_none : image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq .None .None = ok true := by
  unfold image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq; rfl

/-- `Admitted` as one conjunction, which `simp` can decide. -/
theorem admitted_iff (s : TcpSpec.Cubic) : TcpProof.Admitted s ↔ 0 < s.smss ∧ TcpSpec.seg ≤ s.cwnd ∧ s.cwnd ≤ TcpSpec.maxWindow ∧
    s.ssthresh ≤ TcpSpec.maxWindow ∧ s.west ≤ TcpSpec.maxWindow ∧ s.wmax ≤ TcpSpec.maxWindow ∧ s.prior ≤ TcpSpec.maxWindow :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- `Bounded.aimed` as a test: the flow that the validator finds for a TCP receiver has the host as its target. -/
theorem aimed_of {im : Start.Image} (each : ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s →
    ∀ r ∈ (HostArm.tcpRows s.tcp_receivers).val, (HostArm.flowOf im r.flow).all (fun f => decide (f.target = d.id)) = true) :
    ∀ d ∈ im.nodes.val, d.kind = .Host → ∀ s, im.host_states.val[d.state_slot.val]? = some s →
      ∀ r ∈ (HostArm.tcpRows s.tcp_receivers).val, ∀ f, HostArm.flowOf im r.flow = some f → f.target = d.id := by
  intro d md kind s here r mr f found
  have := each d md kind s here r mr
  simpa [found] using this

/-- `echoes` of `Bound`, from the check of each flow of the image. -/
theorem echoes_of {im : Image} (each : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
      ∀ f ∈ im.flows.val, f.id = g.flow → validate.tcp.dctcp t f.dctcp = ok true) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t → ∀ f,
      scalar.image_flow im g.flow = ok (.Ok f) → validate.tcp.dctcp t f.dctcp = ok true := by
  intro s ms g mg t kind f found
  have := Wiring.flow_known (net := im) (id := g.flow) (f := f) (by unfold HostArm.flowOf; rw [found]; rfl)
  exact each s ms g mg t kind f (by simpa [slice_val] using this.1) this.2

/-- The segments of a flow among the packets of an image. -/
def segmentsOf (im : Image) (flow : event.FlowId) : List Packet :=
  im.initial_packets.val.filter fun q => decide (q.flow = flow) && match q.kind with | .TcpData _ => true | _ => false

/-- The segments of a flow pass the check of the validator, which reads them in order. -/
theorem sequenced_of {im : Image} {t next} {q : Packet} (mem : q ∈ segmentsOf im q.flow)
    (run : validate.tcp.sequences (TcpProof.Bank.Model.iterator Packet) t next (segmentsOf im q.flow) = ok (.Ok ())) :
    ∃ (P : Type) (step : core.ops.function.FnMut P Unit (Option Packet)) (all : P) (packets : List Packet),
      TcpProof.Bank.Reads step all packets ∧ q ∈ packets ∧ validate.tcp.sequences step t next all = ok (.Ok ()) :=
  ⟨_, _, _, _, TcpProof.Bank.Model.reads _, mem, run⟩

theorem last_u64 : core.num.U64.MAX = 18446744073709551615#u64 := rfl

/-- The word and the bit of the first packet in a bitmap. -/
theorem first_word : (0#u64 >>> 6#i32 : Result U64) = ok 0#u64 := rfl
theorem first_bit : (1#u64 <<< 0#u64 : Result U64) = ok 1#u64 := rfl

/-- The number of ticks that a sender with a tick has. -/
theorem one_tick : core.convert.num.FromUsizeBool.from true = 1#usize := rfl
theorem no_tick : core.convert.num.FromUsizeBool.from false = 0#usize := rfl

theorem no_bits : roce_selective.popcount64 0#u64 = ok 0#u32 := by
  obtain ⟨n, run, is⟩ := SelectiveProof.popcount64_refines 0#u64
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (is.trans (by decide))))

/-- `Questioned` for a queue pair of RoCE, with the record of its flow. -/
theorem roce_questioned {stop : U64} {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {r record}
    (kind : g.kind = .Roce r) (found : scalar.selective.find_sender selective g.flow = ok record)
    (checks : match record with
      | none => validate.qp.state g r = ok (.Ok ())
      | some s => validate.selective.state g r s = ok (.Ok ()) ∧ ∃ count at' : U64,
          validate.selective.timeout (reads fun _ : Unit => at').FnMutInst.FnOnceInst r s count () = ok (.Ok ())) :
    Questioned stop selective g := by
  unfold Questioned
  rw [kind]
  intro record' found'
  cases Completion.same (found.symm.trans found')
  cases record with
  | none => exact checks
  | some s => obtain ⟨state, count, at', run⟩ := checks; exact ⟨state, _, _, count, (), run⟩

/-- `Attended`, with the engine's search for each record. -/
theorem received_of {im : Image} (receivers : ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state →
      ∀ p ∈ state.receivers.val, ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.flow = p.flow ∧ g.kind = .Roce r ∧
        scalar.selective.find_sender h'.roce_selective g.flow = ok (some s) ∧
        validate.selective.receiver r s p = ok (.Ok ())) : Attended im := by
  intro h mh state has p mp
  obtain ⟨h', mh', g, mg, r, s, flow, kind, look, run⟩ := receivers h mh state has p mp
  exact ⟨h', mh', g, mg, r, s, flow, kind, HostArm.recordFor_of look, run⟩

/-- `ConstantsAll` from the checks of each sender. A sender has another kind, or it has a stage, or its three checks return. -/
theorem constants_of {im : Image} (each : ∀ h ∈ im.host_states.val, ∀ x ∈ h.generators.val.zipIdx,
    ((∀ c, x.1.kind ≠ .Constant c) ∨ ∃ w, h.stages.val[x.2]? = some (some w)) ∨ ∃ c, x.1.kind = .Constant c ∧
      validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining x.1 c = ok (.Ok left) ∧
        ∃ (read : core.ops.function.Fn Unit event.PayloadId (Option Packet)) (count : core.ops.function.Fn Unit (event.PayloadId × U64) Usize)
          (active : Bool), validate.source.constant_emission read count x.1 c left im.stop_time_ns () () = ok (.Ok active) ∧
          ∀ q ∈ im.initial_packets.val, x.1.flow = q.flow → validate.source.full_packet q c.packet_size_bytes = ok true) : OnSpec.ConstantsAll im := by
  have checked : ∀ h ∈ im.host_states.val, ∀ (i : Nat) g, h.generators.val[i]? = some g → OnSpec.Ungated h.stages.val i → ∀ c, g.kind = .Constant c → _ :=
    fun h mh i g at' free c kind => (each h mh (g, i) (List.mem_zipIdx_iff_getElem?.mpr at')).resolve_left fun other =>
      other.elim (fun other => other c kind) fun ⟨w, is⟩ => free w is
  constructor
  · intro h mh i g at' free c kind
    obtain ⟨c', kind', shape, left, remains, read, count, active, emission, _⟩ := checked h mh i g at' free c kind
    cases kind.symm.trans kind'
    exact ⟨shape, left, remains, _, _, read, count, (), (), active, emission⟩
  · intro q mq h mh i g at' free c kind flow
    obtain ⟨c', kind', _, _, _, _, _, _, _, whole⟩ := checked h mh i g at' free c kind
    cases kind.symm.trans kind'
    exact whole q mq flow

/-- `Vetted` for an image without Swift. -/
theorem vetted_of {im : Image} (none' : ∀ h ∈ im.host_states.val, (HostArm.receiversOf h).swift = []) : OnSpec.Vetted im :=
  ⟨fun h mh r mr => by rw [none' h mh] at mr; cases mr⟩

/-- `Answered.swift`, from the check of each receiver with its sender. -/
theorem swift_answered {im : Image} (vetted : OnSpec.Vetted im) (single : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
      ∀ t ∈ im.host_states.val, ∀ h ∈ t.generators.val, g.flow = h.flow → g = h)
    (has : ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∀ q, g.kind = .Swift q → ∃ s ∈ im.host_states.val, ∃ r ∈ (HostArm.receiversOf s).swift,
      r.flow = g.flow) : ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∀ q, g.kind = .Swift q →
        ∃ s ∈ im.host_states.val, ∃ r ∈ (HostArm.receiversOf s).swift, r.flow = g.flow ∧ ∃ (token : Option Packet) (ticks head : Usize),
          RustSwift.validate.swift.validate_receiver_state q g.bytes_emitted r im.stop_time_ns token ticks head = ok (.Ok ()) := by
  intro t mt g mg q kind
  obtain ⟨s, ms, r, mr, flow⟩ := has t mt g mg q kind
  obtain ⟨t', mt', g', mg', q', flow', kind', token, ticks, head, _, run⟩ := vetted.receivers s ms r mr
  obtain rfl := single t mt g mg t' mt' g' mg' (flow.symm.trans flow'.symm)
  cases kind.symm.trans kind'
  exact ⟨s, ms, r, mr, flow, token, ticks, head, run⟩

/-- A port that has paused no class. -/
theorem quiet_port {p : image.PfcQueueState}
    (valid : ∀ m ∈ p.ingresses.val, ∀ (i : Usize) (h : i.val < 8), PfcControl.Threshold.Valid (PfcControl.Threshold.monitor m i h))
    (none' : ∀ c ∈ p.paused_by_controller.val, c.entries = []) : SwitchArm.PauseSound p :=
  ⟨valid, fun c mem => by simp [SwitchArm.Ascending, none' c mem]⟩

/-- **Without a sender that waits, the scan of the validator finds empty sets.** -/
theorem waiting_quiet {T : Type} {rd : core.ops.function.Fn T event.FlowId (Option U8)} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {records : Option roce_selective.HostSelectiveRoceState} {ends : Option image.FalconHost} {p : T}
    (none' : ∀ (j : Nat) g, gens.val[j]? = some g → validate.card.waits_in rd g (stageAt stages.val j) records ends p = ok none) :
    validate.card.waiting rd gens stages records ends p = ok (Array.make 8#usize [⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩]) := by
  have loop : ∀ (n : Nat) {i : Usize} {sets : HostArm.Waiting}, gens.val.length - i.val = n →
      validate.card.waiting_loop rd gens stages records ends p sets i = ok sets := by
    intro n
    induction n with
    | zero =>
      intro i sets left
      rw [validate.card.waiting_loop.eq_def]
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
      rw [ite_eq_right (by omega)]
    | succ n ih =>
      intro i sets left
      have h : i.val < gens.val.length := by omega
      obtain ⟨next, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (Nat.le_trans h gens.length_ineq))
      have eq : next.val = i.val + 1 := by simpa using eq
      have staged := stage_read (stages := stages) (i := i)
      have at_i : gens.index_usize i = ok gens.val[i.val] := by simp [Slice.index_usize, List.getElem?_eq_getElem h]
      rw [validate.card.waiting_loop.eq_def]
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, h, ↓reduceIte]
      rw [staged, bind_ok, at_i, bind_ok, none' _ _ (List.getElem?_eq_getElem h), bind_ok]
      simp only [bind_ok, add, ih (show gens.val.length - next.val = n by omega)]
  unfold validate.card.waiting
  simp only [alloc.collections.btree.set.BTreeSetTGlobal.new, bind_ok]
  exact loop _ rfl

/-- **`Carded` for an image in which no sender waits**: the sets of each card are empty, and its round is at the start. -/
theorem carded_of {im : Image}
    (still : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l →
      (∀ c ∈ l.paused_by_controller.val, c.entries = []) ∧ (∀ w ∈ l.waiting.val, w.entries = []) ∧ l.next = 0#usize)
    (bare : ∀ s ∈ im.host_states.val, s.pfc = none → ∀ g ∈ s.generators.val, validate.card.takes_part g.kind = ok false)
    (scheduled : ∀ s ∈ im.host_states.val, ∀ x ∈ s.generators.val.zipIdx, ∃ record, scalar.selective.find_sender s.roce_selective x.1.flow = ok record ∧
      Scheduled im.stop_time_ns s.roce_selective x.1 record (gated (stageAt s.stages.val x.2)))
    (quiet : ∀ s ∈ im.host_states.val, s.pfc.isSome → ∀ x ∈ s.generators.val.zipIdx,
      validate.card.waits_in (reads (classOf im)) x.1 (stageAt s.stages.val x.2) s.roce_selective (FalconProof.endsOf s.swift_receivers) () = ok none) : Carded im where
  ascending s ms l is c mem := by simp [SwitchArm.Ascending, (still s ms l is).1 c mem]
  listed s ms l is := by
    obtain ⟨_, empty, start⟩ := still s ms l is
    refine ⟨_, waiting_quiet fun j g at' => by
        simpa using quiet s ms (by rw [is]; rfl) (g, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using at')),
      (agrees_iff _ _).mpr ?_, ?_⟩
    · refine (Aeneas.Std.Array.eq_iff ..).mpr ?_
      have : l.waiting.val = List.replicate 8 ⟨[]⟩ := by
        refine List.eq_replicate_iff.mpr ⟨by simp, fun w mem => ?_⟩
        have := empty w mem
        cases w
        cases this
        rfl
      exact this
    · unfold validate.card.round
      simp [start]
  bare := bare
  scheduled s ms i g at' record look := by
    obtain ⟨record', look', run⟩ := scheduled s ms (g, i) (List.mem_zipIdx_iff_getElem?.mpr at')
    cases Completion.same (look.symm.trans look')
    exact run

/-- `Questioned` for a Swift sender. The validator takes the number of hops from the route, and refuses the sender if it names another. -/
theorem swift_questioned {stop : U64} {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {q}
    (kind : g.kind = .Swift q) (config : RustSwift.validate.swift.validate_sender_config q q.forward_hops stop = ok (.Ok ()))
    (state : RustSwift.validate.swift.validate_sender_state g q = ok (.Ok ())) : Questioned stop selective g := by
  unfold Questioned
  rw [kind]
  exact ⟨⟨_, config⟩, state⟩

/-- `Scheduled` for a Swift sender with a tick to come and no packet on its way. -/
theorem swift_scheduled {stop : U64} {sel} {g : image.FlowGeneratorState} {q} {record : Option roce_selective.RoceSelectiveSenderState} {off : Bool}
    (kind : g.kind = .Swift q) (token : Packet)
    (run : RustSwift.validate.swift.validate_sender_timers g q off (some token) 1#usize 0#u64 0#u64 stop = ok (.Ok ())) :
    Scheduled stop sel g record off := by
  unfold Scheduled
  rw [kind]
  exact ⟨_, _, _, _, run⟩

/-- The bound of a time in the checks for Swift. -/
theorem time_bound : (1#u64 <<< 56#i32 : Result U64) = ok 72057594037927936#u64 := rfl

/-- Evaluate a check of the Swift group (`Proof/Swift/Funs.lean`). `compute` unfolds the functions of the scalar engine only. -/
macro "swift_check" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  run [RustSwift.validate.swift.validate_receiver_ring_loop, RustSwift.swift.isqrt_u64_domain_loop]
    [RustSwift.validate.swift.validate_receiver_state, RustSwift.validate.swift.validate_receiver_drain,
     RustSwift.validate.swift.validate_receiver_ring, RustSwift.validate.swift.validate_receiver_config_and_pools,
     RustSwift.validate.swift.validate_sender_timers, RustSwift.validate.swift.validate_sender_state,
     RustSwift.validate.swift.validate_sender_status, RustSwift.validate.swift.validate_sender_windows,
     RustSwift.validate.swift.validate_sender_sequences, RustSwift.validate.swift.validate_sender_config,
     RustSwift.validate.senders.timer_token, RustSwift.event.FlowId.Insts.CoreCmpPartialEqFlowId.eq,
     RustSwift.image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, RustSwift.swift.effective_cwnd_q16,
     RustSwift.swift.rx_service_ns, RustSwift.swift.div_ceil_u128, RustSwift.swift.aligned, RustSwift.swift.sqrt_scale,
     RustSwift.swift.isqrt_u64_domain, RustSwift.swift.SWIFT_Q16, RustSwift.swift.SWIFT_NS_PER_SECOND,
     RustSwift.swift.SWIFT_MAX_RX_PACKETS, RustSwift.swift.SWIFT_MAX_TIME_NS, RustSwift.swift.SWIFT_NIC_DECREASE,
     RustSwift.swift.SWIFT_MAX_RX_LEVEL, RustSwift.swift.SWIFT_MAX_CWND_PACKETS, RustSwift.event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
     image.GeneratorStatus.read_discriminant, time_bound, RustSwift.validate.card.status, RustSwift.swift.need, RustSwift.swift.on_its_way,
     RustSwift.swift.div_ceil_u64, RustSwift.swift.window_open, RustSwift.swift.in_flight_packets, RustSwift.swift.allowed_packets, one_tick, no_tick, $ls,*])

set_option hygiene false in
/-- The checks of the state of each sender. -/
macro "questioned_premise" : command => `(
theorem questioned : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Questioned compiled.stop_time_ns s.roce_selective g := by
  each []
  all_goals
    first
      | trivial
      | (refine roce_questioned rfl (by compute; rfl) ?_
         first
           | (compute; done)
           | (refine ⟨?_, 0#u64, 0#u64, ?_⟩ <;> compute [no_bits, first_word, first_bit, reads]; done))
      | (unfold Questioned; refine ⟨3#usize, lit [], ?_⟩; compute [lit_val]; done)
      | (refine swift_questioned rfl ?_ ?_
         · swift_check [compiled]
         · first
             | (swift_check [compiled]; done)
             | (swift_check [compiled]; with_unfolding_all decide))
      | (unfold Questioned
         refine ⟨by compute, by compute, by compute, by compute, by compute, _, by compute; rfl, ?_, by simp⟩
         compute))

/-- Read both parts of a selective sender before evaluating the generated
    need function. A Go-back-N pair calls its own function directly. -/
macro "read_need" : tactic => `(tactic| (
  simp (config := {failIfUnchanged := false}) [selectiveNeed, HostArm.controlFor,
    SelectiveProof.controlOf, SelectiveProof.tableOf, SelectiveProof.entry]
  compute
  rfl))

set_option hygiene false in
/-- `Carded`, for an image in which each queue pair whose stage has started has a tick to come. -/
macro "carded_premise" : command => `(
theorem carded : Carded compiled := by
  refine carded_of ?_ ?_ ?_ ?_
  · each []
    all_goals
      intro l has
      first
        | (cases has; done)
        | (cases has; exact ⟨by look [Small.eight], by look [Small.eight], rfl⟩)
  · each []
    all_goals
      intro bare
      first
        | (cases bare; done)
        | (repeat' with_reducible apply And.intro
           all_goals first | trivial | (compute; done) | (look []; done))
  · each [List.zipIdx_cons, List.zipIdx_nil]
    all_goals
      refine ⟨_, by compute; rfl, ?_⟩
      first
        | (unfold Scheduled; trivial)
        | (unfold Scheduled; refine ⟨_, 1#usize, by read_need, ?_⟩
           compute [gated, stageAt, one_tick, no_bits, first_word, first_bit]; done)
        | (unfold Scheduled; refine ⟨_, 0#usize, by read_need, ?_⟩
           compute [gated, stageAt, no_tick]; done)
        | (unfold Scheduled; intro _; refine ⟨_, by compute; rfl, ?_⟩; compute; done)
        | (unfold Scheduled; intro off; simp [gated, stageAt] at off; done)
        | (refine swift_scheduled rfl packets[0] ?_; swift_check [compiled, packets, gated, stageAt]; done)
        | (refine swift_scheduled rfl packets[1] ?_; swift_check [compiled, packets, gated, stageAt]; done)
  · each [List.zipIdx_cons, List.zipIdx_nil]
    all_goals
      intro has
      first
        | (cases has; done)
        | (repeat' with_reducible apply And.intro
           all_goals first | trivial | (compute [gated, stageAt]; done)))

set_option hygiene false in
/-- The checks of the Go-back-N, HPCC, TCP and Swift receivers, each with the sender of its flow. -/
macro "replies_premise" : command => `(
theorem listened : Listened compiled := by
  unfold Listened
  each [HostArm.receiversOf, HostArm.tcpRows]
  all_goals
    try intro same'
    first
      | exact absurd same' (by decide)
      | (constructor <;> intro q kind <;> first
          | (cases kind; done)
          | (cases kind; exact ⟨0#u64, by compute⟩)
          | (cases kind; compute; done))
theorem answered : Answered compiled := by
  constructor
  · each [HostArm.receiversOf, HostArm.tcpRows]
    all_goals sender_found (⟨rfl, ⟨false, _, rfl, rfl⟩, fun q kind => by cases kind; compute⟩)
  · exact swift_answered vetted (by look []) (by look [HostArm.receiversOf, HostArm.tcpRows]))

set_option hygiene false in
/-- The sender of each receiver, and the checks of selective recovery. -/
macro "answered_premise" : command => `(
carded_premise
theorem received : Attended compiled := by
  first
    | (unfold Attended; look []; done)
    | (apply received_of
       each []
       all_goals
         intro state has
         obtain rfl := Option.some.inj has
         each []
         all_goals
           sender_found (⟨_, _, rfl, rfl, by compute; rfl, by compute [no_bits, first_word, first_bit]⟩))
theorem vetted : OnSpec.Vetted compiled := by
  first
    | (apply vetted_of; each [HostArm.receiversOf, HostArm.tcpRows]; done)
    | (constructor
       each [HostArm.receiversOf, HostArm.tcpRows]
       all_goals first
         | (refine ⟨hosts[0], List.mem_of_getElem? (i := 0) rfl, _, List.mem_of_getElem? (i := 0) rfl, _, rfl, rfl, some packets[1], 0#usize, 0#usize, ?_, ?_⟩
            · rintro _ ⟨⟩; look []; done
            · swift_check [compiled, packets]; done)
         | (refine ⟨hosts[1], List.mem_of_getElem? (i := 1) rfl, _, List.mem_of_getElem? (i := 0) rfl, _, rfl, rfl, some packets[2], 0#usize, 0#usize, ?_, ?_⟩
            · rintro _ ⟨⟩; look []; done
            · swift_check [compiled, packets]; done))
theorem constants : OnSpec.ConstantsAll compiled := by
  apply constants_of
  each [List.zipIdx_cons, List.zipIdx_nil]
  all_goals first
    | (left; look []; done)
    | (right
       refine ⟨_, rfl, by compute, _, by compute; rfl, answers _ _ (packets[0]?), answers _ _ 1#usize, _, by compute [answers]; rfl, ?_⟩
       look [validate.source.full_packet, image.PacketKind.is_data])
replies_premise)

set_option hygiene false in
/-- The premises about the senders and receivers. The term says whether the image runs HPCC. -/
macro "transport_premises" hpcc:term:max : command => `(
theorem flag : scalar.image_has_hpcc compiled = ok $hpcc := by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem sequenced : Sequenced compiled := by
  constructor
  · each []
    all_goals
      intro same'
      first
        | exact absurd same' (by decide)
        | (simp; done)
        | exact .inl rfl
        | (refine .inr ⟨⟨_, rfl⟩, sequenced_of (im := compiled) ?_ ?_⟩
           · look [segmentsOf]
           · compute [segmentsOf, TcpProof.Bank.Model.iterator])
  · look []
theorem bound : Bound compiled := by
  refine ⟨⟨?echoes, ?heard, ?aimed, ?pairs, ?windows⟩, ?segments, ?paused, ?ascending, ?positive, ?ranged⟩
  case ranged => exact sacked.ranged
  case positive =>
    look [HostArm.Positive]
  case segments =>
    look [kindOf]
  case echoes =>
    apply echoes_of
    each []
    all_goals
      intro t kind
      first
        | (simp at kind; done)
        | (cases kind; look []; try compute)
  case heard =>
    look [HostArm.receiversOf, HostArm.tcpRows]
    try compute
  case aimed =>
    apply aimed_of
    look [HostArm.tcpRows, HostArm.flowOf]
    try compute
  case pairs =>
    each []
    all_goals
      intro r kind
      first
        | (simp at kind; done)
        | (cases kind
           refine ⟨?_, ?_, ?_⟩
           · first
               | (simp [validate.qp.mode, not_none]; done)
               | (compute [half, lit_sat, last_u64]; done)
           · compute [half, lit_sat]
           · unfold validate.dcqcn.controller_state
             compute [half, lit_sat])
  case paused =>
    each [pfcOf]
    all_goals
      intro p which
      first
        | (simp at which; done)
        | (cases which
           refine quiet_port ?_ (by look [Small.eight])
           each []
           all_goals
             intro i h
             have cases8 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
             rcases cases8 with e | e | e | e | e | e | e | e <;> simp [PfcControl.Threshold.Valid, PfcControl.Threshold.monitor, Small.eight, e])
  case ascending => exact carded.ascending
  case windows =>
    each []
    all_goals
      intro q kind
      first
        | (simp at kind; done)
        | (cases kind
           exact ⟨⟨2#u64, 1#u64, by compute⟩, ⟨2#usize, lit [], by compute⟩⟩))

end DispatchProof.Accept
