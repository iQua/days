import Proof.Accept.ArrivalRows
import Proof.Accept.AttemptRows
import Proof.Accept.Handlers
import Proof.Accept.PlbRows
import Proof.Accept.Receivers
import Proof.Accept.SackHosts
import Proof.Accept.SackOptions
import Proof.Dispatch.SackRanges
import Proof.Dispatch.Ticked

/-! # The calls for trimming, marking at departure, SACK and PLB

`Trimmed`, `Sacked` and `Labelled` list the calls of the validator for these mechanisms, each about a whole image. The theorems below give the facts that a
run needs of them. An image without a mechanism meets its list (`Trimmed.off`, `Sacked.off`, `Labelled.off`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image heldAt)
open DispatchProof.Completion (bound same creditOf)
open HostArm (receiversOf)

variable {im : Image}

/-! ## Trimming and marking at departure -/

/-- **The calls for trimming and marking at departure.** `config` is the answer of `trim_config`. -/
structure Trimmed (im : Image) (config : Option trim.TrimConfig) : Prop where
  read : image.SimulationImage.trim_config im = ok config
  alike : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q config = ok true
  allowed : ∀ c, config = some c → validate.trim.allow im c = ok (.Ok ())
  departure : validate.departure im = ok (.Ok ())
  /-- Rows of `validate_payload_egress`: `q` is the packet and `f` the flow that the validator finds. -/
  held : ∀ d ∈ im.nodes.val, ∀ x ∈ heldAt im d, ∀ q ∈ im.initial_packets.val, q.id.val = x.1 → ∀ f ∈ im.flows.val, f.id = q.flow →
    validate.trim.held q d.id f.source = ok true
  /-- Rows of `validate_events`. -/
  arrives : ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → ∀ q ∈ im.initial_packets.val, q.id = e.payload → ∀ f ∈ im.flows.val, f.id = q.flow →
    ∀ origin ∈ im.nodes.val, origin.id = e.key.origin_node → validate.trim.arrives q origin.kind e.target f.target = ok true
  /-- Rows of `validate_roce_packets`, for the packets that a port has cut. -/
  cuts : ∀ q ∈ im.initial_packets.val, ∀ h, q.kind = .RoceTrimmed h → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧
    ∃ record peer first ack, scalar.selective.find_sender s.roce_selective g.flow = ok (some record) ∧ validate.selective.packet q g record peer config first ack = ok (.Ok ())

section
variable {config : Option trim.TrimConfig}

/-- **All ports have the settings of the image.** -/
theorem Trimmed.settings (t : Trimmed im config) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q = config :=
  fun s ms q mq => Trims.alike (t.alike s ms q mq)

theorem Trimmed.admitted (t : Trimmed im config) {c : trim.TrimConfig} (is : config = some c) : Trims.Admitted im c := Trims.admitted (t.allowed c is)

/-- **A port that trims has no WFQ.** -/
theorem Trimmed.fifo (t : Trimmed im config) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q ≠ none → ∀ w, q.scheduler ≠ .WeightedFairQueue w := by
  intro s ms q mq trims
  cases is : config with
  | none => exact absurd ((t.settings s ms q mq).trans is) trims
  | some c => exact (t.admitted is).fifo s ms q mq

/-- **Without the flag of the driver no port trims and no port marks at departure.** -/
theorem Trimmed.plain (t : Trimmed im config) (off : scalar.port_options im = ok false) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q = none ∧ ¬PortRows.Departs q := (PortRows.flag t.read t.alike off).1

/-- **A cut packet of the image** belongs to a selective pair, names an attempt of its sender and has the size that a port gives it. -/
theorem Trimmed.cut (t : Trimmed im config) (paced : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Roce r → 0 < r.pacer.mtu_bytes.val)
    {q : image.PacketDescriptor} (mq : q ∈ im.initial_packets.val) {h : image.RoceTrimmedHeader} (is : q.kind = .RoceTrimmed h) :
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ (∃ record, scalar.selective.find_sender s.roce_selective g.flow = ok (some record)) ∧
      ∃ r c, g.kind = .Roce r ∧ config = some c ∧ h.psn.val < r.pacer.total_bytes.val ∧
      h.psn.val % r.pacer.mtu_bytes.val = 0 ∧ q.size_bytes.val = min c.size_bytes.val (r.pacer.total_bytes.val - h.psn.val) := by
  obtain ⟨s, ms, g, mg, flow, record, peer, first, ack, look, run⟩ := t.cuts q mq h is
  obtain ⟨r, kind⟩ : ∃ r, g.kind = .Roce r := by
    unfold validate.selective.packet at run
    cases kind : g.kind <;> rw [kind] at run <;> first | exact ⟨_, rfl⟩ | exact nomatch same run
  obtain ⟨c, on, inside, place, _, size⟩ := AttemptRows.cut kind is (paced s ms g mg r kind) run
  exact ⟨s, ms, g, mg, flow, ⟨record, look⟩, r, c, kind, on, inside, place, size⟩

/-- An image without a cut packet, as each compiled image is, meets the rows about cut packets. -/
theorem Trimmed.whole (read : image.SimulationImage.trim_config im = ok config) (alike : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q config = ok true)
    (allowed : ∀ c, config = some c → validate.trim.allow im c = ok (.Ok ())) (departure : validate.departure im = ok (.Ok ()))
    (whole : ∀ q ∈ im.initial_packets.val, ∀ h, q.kind ≠ .RoceTrimmed h) : Trimmed im config where
  read := read
  alike := alike
  allowed := allowed
  departure := departure
  held d md x mx q mq id f mf flow := by
    have := whole q mq
    cases is : q.kind <;> simp_all [validate.trim.held, validate.trim.is_trimmed]
  arrives e me kind q mq id f mf flow n mn origin := by
    have := whole q mq
    cases is : q.kind <;> simp_all [validate.trim.arrives]
  cuts q mq h is := absurd is (whole q mq h)

/-- An image in which nothing trims. -/
theorem Trimmed.off (read : image.SimulationImage.trim_config im = ok none) (alike : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, validate.trim.alike q none = ok true)
    (departure : validate.departure im = ok (.Ok ())) (whole : ∀ q ∈ im.initial_packets.val, ∀ h, q.kind ≠ .RoceTrimmed h) : Trimmed im none :=
  .whole read alike nofun departure whole

end

/-- **The rows of `validate_wfq_state`**: the tags of each WFQ queue and its clock. -/
structure Clocked (im : Image) : Prop where
  stamped : ∃ flow : event.PayloadId → event.FlowId, (∀ d ∈ im.initial_packets.val, flow d.id = d.flow) ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w → Start.Stamped w q.queue.contents q.in_service.toList flow
  first : ∃ first, validate.spray.earliest im.initial_events.deref = ok first ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ w, q.scheduler = .WeightedFairQueue w → validate.wfq.overtaken w first = ok none

/-- **A port with WFQ has no high queue**, because a port that trims has no WFQ. -/
theorem Trimmed.paced {config : Option trim.TrimConfig} (t : Trimmed im config) (c : Clocked im) : Start.Paced im where
  stamped := c.stamped
  first := c.first
  plain s ms q mq w is := by
    by_contra waits
    refine t.fifo s ms q mq (fun none' => waits ?_) w is
    unfold Trims.settings at none'
    unfold DispatchProof.Completion.high
    split at none' <;> simp_all

/-! ## TCP with SACK -/

/-- `sack::gather` and `sack::settle` accepted the options, with the closures `ack`, `extended` and `data` of `sack::validate`. -/
def Sacked.Options (im : Image) : Prop :=
  ∃ (A D : Type) (ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str))
    (data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)) (a : A) (d : D), Accept.Options.Checked ack data im a d

/-- **`sack::gather` ran with no port to expect**, if no host has SACK or a Falcon table. -/
def Sacked.PortScan (im : Image) : Prop :=
  im.has_falcon = ok false → (∀ h ∈ im.host_states.val, ¬PortRows.Sacks h) → ∃ ports live live',
    validate.sack.gather im.nodes.deref im.host_states.deref im.switch_states.deref ⟨[]⟩ live = ok (.Ok (), ports, live')

/-- **The calls of `sack::validate`.** -/
structure Sacked (im : Image) : Prop where
  options : Sacked.Options im
  scan : Sacked.PortScan im
  senders : ∀ h ∈ im.host_states.val, ∀ table, h.tcp_receivers = .WithSack table → ∀ g ∈ h.generators.val, ∀ s b, g.kind = .Tcp s →
    (g.flow, b) ∈ table.senders.entries → validate.sack.sender b s g.next_emission.status = ok true
  /-- The size of the flow is the one of its sender, whose check bounds it. -/
  receivers : ∀ h ∈ im.host_states.val, ∀ table, h.tcp_receivers = .WithSack table → ∀ e ∈ table.receivers.entries, ∃ row ∈ (receiversOf h).tcp, row.flow = e.1 ∧
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = e.1 ∧ ∃ t, g.kind = .Tcp t ∧ 2 * t.total_bytes.val + 3 ≤ Usize.max ∧
      validate.sack.receiver e.2 row.next_expected_sequence t.total_bytes = ok true
  /-- `senders::ascends` accepted each TCP receiver of the host. -/
  ordered : ∀ h ∈ im.host_states.val, ∀ table, h.tcp_receivers = .WithSack table → ∀ (i : Nat) flow, (table.rows.val.map (·.flow))[i]? = some flow →
    validate.senders.ascends (if i = 0 then none else (table.rows.val.map (·.flow))[i - 1]?) flow = ok true
  /-- A `BTreeMap` has each key once. -/
  keys : ∀ h ∈ im.host_states.val, ∀ table, h.tcp_receivers = .WithSack table →
    (table.senders.entries.map Prod.fst).Nodup ∧ (table.receivers.entries.map Prod.fst).Nodup
  uncredited : im.has_reply_rows = ok true → device_pfc.image_has_credit im = ok false

/-- **Each scoreboard of the image agrees with its sender.** -/
theorem Sacked.boards (s : Sacked im) (good : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, TcpProof.Host.Good g) :
    ∀ h ∈ im.host_states.val, TcpTimeout.Boards h :=
  fun h mh => SackHosts.boards (s.senders h mh) (good h mh) fun table is => (s.keys h mh table is).1

/-- **The ranges of each SACK receiver** are a state of the specification at the frontier of its TCP row. -/
theorem Sacked.held (s : Sacked im) : ∀ h ∈ im.host_states.val, ∀ table, h.tcp_receivers = .WithSack table → ∀ e ∈ table.receivers.entries,
    ∃ row ∈ (receiversOf h).tcp, row.flow = e.1 ∧ ∃ total, SackProof.Holds e.2 row.next_expected_sequence.val total
      ⟨row.next_expected_sequence.val, SackProof.Ring.view e.2.recent⟩ := by
  intro h mh table is e me
  obtain ⟨row, mr, flow, _, _, _, _, _, t, _, room, run⟩ := s.receivers h mh table is e me
  exact ⟨row, mr, flow, t.total_bytes.val, SackHosts.held run room⟩

/-- **Each receiver with SACK holds a state of the specification** inside the bytes of its flow (`Bound.ranged`). -/
theorem Sacked.ranged (s : Sacked im) : ∀ h ∈ im.host_states.val, HostArm.Ranged im h.tcp_receivers := by
  intro h mh table is
  have once : (table.rows.val.map (·.flow)).Nodup := (ascends_all (s.ordered h mh table is)).imp fun less same' => absurd (congrArg UScalar.val same') less.ne
  refine ⟨once, (s.keys h mh table is).2, fun e me r mr flow => ?_⟩
  obtain ⟨row, mrow, flow', t, mt, g, mg, own, q, kind, room, run⟩ := s.receivers h mh table is e me
  have mrow : row ∈ table.rows.val := by simpa [receiversOf, HostArm.tcpRows, is] using mrow
  obtain rfl := List.inj_on_of_nodup_map once mr mrow (flow.trans flow'.symm)
  exact ⟨q.total_bytes.val, _, ⟨t, mt, g, mg, own.trans flow.symm, q, kind, rfl⟩, SackHosts.held run room⟩

/-- An image without SACK at a host, a switch or in a packet. -/
theorem Sacked.off (hosts : ∀ h ∈ im.host_states.val, ¬PortRows.Sacks h) (gather : Sacked.Options im) (none' : im.has_reply_rows = ok false)
    (scan : ∃ ports live live', validate.sack.gather im.nodes.deref im.host_states.deref im.switch_states.deref ⟨[]⟩ live = ok (.Ok (), ports, live')) :
    Sacked im where
  options := gather
  scan _ _ := scan
  senders h mh table is := absurd ⟨table, is⟩ (hosts h mh)
  receivers h mh table is := absurd ⟨table, is⟩ (hosts h mh)
  ordered h mh table is := absurd ⟨table, is⟩ (hosts h mh)
  keys h mh table is := absurd ⟨table, is⟩ (hosts h mh)
  uncredited on := nomatch same (none'.symm.trans on)

/-! ## PLB -/

/-- **`spray::labelled_row` accepted the row of each flow with PLB**, with the limits of the Swift or Falcon sender of the flow. -/
def Labelled (im : Image) : Prop :=
  ∀ plan, im.spray = some plan → ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ f, plan.flows.val[(UScalar.cast .Usize g.flow).val]? = some f →
    ∀ row, f.plb = some row →
      (∃ sender, g.kind = .Swift sender ∧ validate.spray.labelled_row im.seed plan.fabric f row (PlbRows.swiftBounds sender) g.rng_state = ok true) ∨
      ∃ handle tx, g.kind = .Falcon handle ∧ FalconProof.senderAt h.swift_receivers g.flow = some tx ∧
        validate.spray.labelled_row im.seed plan.fabric f row (handle.total_bytes, handle.mtu_bytes, tx.control.max_cwnd_packets) g.rng_state = ok true

theorem Labelled.off (none' : ∀ plan, im.spray = some plan → ∀ f ∈ plan.flows.val, f.plb = none) : Labelled im :=
  fun plan is _ _ _ _ f at' row has => by rw [none' plan is f (List.mem_of_getElem? at')] at has; cases has

/-- **The state of each row of PLB**, in the words of the specification. -/
theorem Labelled.rows (l : Labelled im) {plan : spray.SprayImage} (is : im.spray = some plan) {h : image.HostState} (mh : h ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mg : g ∈ h.generators.val) {f : spray.SprayFlowState} (at' : plan.flows.val[(UScalar.cast .Usize g.flow).val]? = some f)
    {row : plb.PlbFlow} (has : f.plb = some row) :
    (∃ sender, g.kind = .Swift sender ∧ PlbRows.Row im.seed plan.fabric f row sender g.rng_state) ∨
    ∃ handle tx, g.kind = .Falcon handle ∧ FalconProof.senderAt h.swift_receivers g.flow = some tx ∧
      PlbRows.Limits im.seed plan.fabric f row handle.total_bytes handle.mtu_bytes tx.control.max_cwnd_packets g.rng_state := by
  rcases l plan is h mh g mg f at' row has with ⟨sender, kind, run⟩ | ⟨handle, tx, kind, found, run⟩
  · exact .inl ⟨sender, kind, PlbRows.labelled run⟩
  · exact .inr ⟨handle, tx, kind, found, PlbRows.limits run⟩

/-! ## Credits stand beside none of them -/

/-- **A run with the options of a port has no port with credits.** The flag is on for a port that trims or marks at departure, for a host with SACK or Falcon and for PLB. -/
theorem Driven.uncredited {HPCC SPRAY SWIFT : Bool} {config : Option trim.TrimConfig} (d : Driven HPCC SPRAY SWIFT true im) (t : Trimmed im config) (s : Sacked im) :
    ∀ w ∈ im.switch_states.val, ∀ q ∈ w.queues.val, creditOf q.pfc = none := by
  have from' (none' : ∀ w ∈ im.switch_states.val, ∀ q ∈ w.queues.val, ∀ o, image.SwitchQueueState.credit_state q ≠ ok (some o)) :
      ∀ w ∈ im.switch_states.val, ∀ q ∈ w.queues.val, creditOf q.pfc = none := by
    intro w mw q mq
    have := none' w mw q mq
    unfold image.SwitchQueueState.credit_state image.SwitchLinkControl.credit_in at this
    rcases is : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp_all [creditOf]
  rcases d.options rfl with options | ⟨on, swift⟩
  · unfold scalar.port_options at options
    rw [t.read, bind_ok] at options
    cases is : config with
    | some c => exact from' (t.admitted is).uncredited.1
    | none =>
      simp only [is, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at options
      obtain ⟨b, marks, options⟩ := bound options
      cases b with
      | true =>
        obtain ⟨w, mw, q, mq, departs⟩ := (PortRows.marked marks).mp rfl
        exact from' (PortRows.departure t.departure mw mq departs).2.1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at options
        exact credit_none (s.uncredited options)
  · exact credit_none (d.labels on swift).2.2

end DispatchProof.Accept
