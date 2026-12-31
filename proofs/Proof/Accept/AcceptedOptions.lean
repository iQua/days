import Proof.Accept.Accepted

/-! # What an accepted image says of trimming, marking at departure, SACK and PLB

Each theorem gives one premise of the arms of a run, from `Accepted`. The conclusions use the words of Dispatch. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf receiversOf fixedOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- The state of each switch belongs to an LP. -/
private theorem Accepted.switched (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k := by
  have exact' := (Slots.state_slots a.slots).2
  intro k s at'
  obtain ⟨n, declared, own⟩ := List.mem_filterMap.mp ((exact'.2 k).mpr (by simpa [slice_val] using (List.getElem?_eq_some_iff.mp at').1))
  refine ⟨n, by simpa [slice_val] using declared, ?_⟩
  cases kind : n.kind <;> simp [kind, EventProof.role] at own ⊢
  simpa using own

private theorem Accepted.hosted (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k := by
  have exact' := a.hosts
  intro k s at'
  obtain ⟨n, declared, own⟩ := List.mem_filterMap.mp ((exact'.2 k).mpr (List.getElem?_eq_some_iff.mp at').1)
  refine ⟨n, declared, ?_⟩
  cases kind : n.kind <;> simp [kind, EventProof.role] at own ⊢
  simpa using own

/-- **The flow of a sender is in the table.** -/
theorem Accepted.sent (a : Accepted HPCC SPRAY SWIFT TRIM im last) {s : image.HostState} (ms : s ∈ im.host_states.val) {g : image.FlowGeneratorState}
    (mg : g ∈ s.generators.val) : ∃ f, HostArm.flowOf im g.flow = some f ∧ f ∈ im.flows.val ∧ f.id = g.flow := by
  obtain ⟨i, here⟩ := List.getElem?_of_mem ms
  obtain ⟨m, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨d, _, _, _, f, _, id, there, _⟩ := Senders.placed a.hosts a.sends here at'
  exact ⟨f, id ▸ flow_found a.flowIds (List.mem_of_getElem? there), List.mem_of_getElem? there, id⟩

/-! ## Ports -/

/-- **A run without the fourth flag** has no port that trims or marks at departure, and no host with SACK. -/
theorem Accepted.untuned (a : Accepted HPCC SPRAY SWIFT false im last) :
    (∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q = none ∧ ¬PortRows.Departs q) ∧ ∀ h ∈ im.host_states.val, ¬PortRows.Sacks h := by
  obtain ⟨config, t⟩ := a.trimmed
  exact PortRows.flag t.read t.alike ((flags_of a.driven a.unmixed).plain rfl)

/-- **All ports of an image trim to one size, or none does.** -/
theorem Accepted.alike (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∃ config, image.SimulationImage.trim_config im = ok config ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q = config := by
  obtain ⟨config, t⟩ := a.trimmed
  exact ⟨config, t.read, t.settings⟩

/-- **A port that trims has no WFQ.** -/
theorem Accepted.fifo (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q ≠ none → ∀ w, q.scheduler ≠ .WeightedFairQueue w :=
  a.trimmed.choose_spec.fifo

/-- **In a run with the fourth flag no port has credits.** -/
theorem Accepted.uncredited (a : Accepted HPCC SPRAY SWIFT true im last) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none :=
  (flags_of a.driven a.unmixed).uncredited a.trimmed.choose_spec a.sacked

/-- **No port with SACK mixes trimming with PFC or telemetry.** -/
theorem Accepted.compatible (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Compatible q.pfc := by
  obtain ⟨_, _, _, _, _, _, checked⟩ := a.sacked.options
  exact Options.compatible checked a.switched

/-- **A cut packet that waits at a node** was cut by a port behind its source. -/
theorem Accepted.cut_held (a : Accepted HPCC SPRAY SWIFT TRIM im last) {d : image.NodeDescriptor} (md : d ∈ im.nodes.val) {x} (mx : x ∈ heldAt im d)
    {q : Packet} (mq : q ∈ im.initial_packets.val) (id : q.id.val = x.1) (cut : kindOf q.kind = .roceTrimmed) {f : image.FlowDescriptor} (mf : f ∈ im.flows.val)
    (flow : f.id = q.flow) : d.id ≠ f.source := by
  have run := a.trimmed.choose_spec.held d md x mx q mq id f mf flow
  cases is : q.kind <;> rw [is] at cut <;> first | exact Trims.held run is | simp [kindOf] at cut

/-- **A cut packet on a link** comes from a switch. If it carries the mark of the last hop, it goes to the target of its flow. -/
theorem Accepted.cut_arrives (a : Accepted HPCC SPRAY SWIFT TRIM im last) {e : event.Event} (me : e ∈ im.initial_events.val) (kind : e.kind = .RemoteArrival)
    {q : Packet} (mq : q ∈ im.initial_packets.val) (id : q.id = e.payload) {h : image.RoceTrimmedHeader} (cut : q.kind = .RoceTrimmed h)
    {f : image.FlowDescriptor} (mf : f ∈ im.flows.val) (flow : f.id = q.flow) {n : image.NodeDescriptor} (mn : n ∈ im.nodes.val) (origin : n.id = e.key.origin_node) :
    n.kind = .Switch ∧ (h.last_hop = true → e.target = f.target) :=
  Trims.arrives (a.trimmed.choose_spec.arrives e me kind q mq id f mf flow n mn origin) cut

/-! ## SACK -/

/-- The Falcon table has the order needed by the merge of arriving replies. -/
theorem Accepted.bitmap_order (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    ∀ s ∈ im.host_states.val, (HostArm.bitmapsOf s.swift_receivers).entries.Pairwise (·.1.val < ·.1.val) := by
  obtain ⟨_, _, _, _, _, _, checked⟩ := a.sacked.options
  exact Options.bitmap_order checked a.hosted

/-- **Each table of SACK blocks lists its replies in ascending order of the packet.** The multicore engine starts its filters on the mail with it. -/
theorem Accepted.option_order (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    (∀ s ∈ im.host_states.val, (HostArm.optionsOf s.tcp_receivers).entries.Pairwise (·.1.val < ·.1.val)) ∧
      ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, (SwitchArm.optionsOf u.pfc).entries.Pairwise (·.1.val < ·.1.val) := by
  obtain ⟨_, _, _, _, _, _, checked⟩ := a.sacked.options
  exact Options.option_order checked a.hosted a.switched

/-- **Each live option belongs to a SACK acknowledgment of the image.** -/
theorem Accepted.known (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    (∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.optionsOf s.tcp_receivers) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true) ∧
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ p, replyIn (SwitchArm.optionsOf u.pfc) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  obtain ⟨_, _, _, _, _, _, checked⟩ := a.sacked.options
  exact Options.known checked a.hosted a.switched

/-! ## The size of the data of a RoCE pair -/

/-- **A RoCE sender** has an MTU of 32 bits, and has sent at most all bytes of its flow. -/
theorem Accepted.sized (a : Accepted HPCC SPRAY SWIFT TRIM im last) {s : image.HostState} (ms : s ∈ im.host_states.val) {g : image.FlowGeneratorState}
    (mg : g ∈ s.generators.val) {r : image.RoceGenerator} (kind : g.kind = .Roce r) :
    0 < r.pacer.mtu_bytes.val ∧ r.pacer.mtu_bytes.val < 2 ^ 32 ∧ g.bytes_emitted.val ≤ r.pacer.total_bytes.val := by
  obtain ⟨o, look⟩ := HostArm.record_search_ends s.roce_selective g.flow
  obtain ⟨back, look'⟩ := HostArm.mut_found look
  have asked := a.asks s ms g mg
  cases o with
  | none =>
    have counted := asked.counted
    unfold HostArm.Counted at counted
    unfold Asked at asked
    rw [kind] at counted asked
    have := AttemptRows.stated (asked.1 _ look').1
    exact ⟨this.1, this.2.1, (counted.1 _ look').1.within⟩
  | some x =>
    unfold Asked at asked
    rw [kind] at asked
    have := AttemptRows.recorded (asked.2 _ _ look').1
    exact ⟨this.1.1, this.1.2.1, this.2⟩

/-- **A RoCE data packet of the image was made as one attempt**: one MTU from its start, or the rest of the flow. -/
theorem Accepted.placed (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q : Packet} (mq : q ∈ im.initial_packets.val) {h : image.RoceDataHeader} (data : q.kind = .RoceData h)
    {s : image.HostState} (ms : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) (flow : g.flow = q.flow) :
    ∃ r, g.kind = .Roce r ∧ AttemptRows.Whole r h.psn.val q.size_bytes.val := by
  have check := a.fit q mq s ms g mg flow
  rw [data] at check
  obtain ⟨r, kind⟩ : ∃ r, g.kind = .Roce r := by
    rcases check with ⟨_, f, arg, peer, _, run⟩ | ⟨record, receiver, trim, first, ack, run⟩
    · unfold validate.qp.packet at run
      cases kind : g.kind <;> rw [kind] at run <;> first | exact ⟨_, rfl⟩ | exact nomatch Start.same run
    · unfold validate.selective.packet at run
      cases kind : g.kind <;> rw [kind] at run <;> first | exact ⟨_, rfl⟩ | exact nomatch Start.same run
  have sized := a.sized ms mg kind
  refine ⟨r, kind, ?_⟩
  rcases check with ⟨_, f, arg, peer, _, run⟩ | ⟨record, receiver, trim, first, ack, run⟩
  · obtain ⟨sent, size⟩ := AttemptRows.placed_go_back_n kind data run
    exact ⟨sent.trans_le sized.2.2, size⟩
  · exact AttemptRows.placed kind data sized.1 run

/-- A flow with a route is not local. -/
private theorem crossing {f : image.FlowDescriptor} {id : event.FlowId} (found : HostArm.flowOf im id = some f) (route : f.route.val ≠ []) :
    validate.trim.local im.flows.deref id = ok false := by
  unfold validate.trim.local
  have total : ∃ o, validate.packets.flow_at im.flows.deref id = ok o := by
    unfold validate.packets.flow_at
    simp only [lift, bind_ok]
    split
    · split
      · rename_i inside
        obtain ⟨x, read, _⟩ := Protocols.success (Slice.index_usize_spec im.flows.deref (UScalar.cast .Usize id) (by simpa [Slice.len, UScalar.lt_equiv] using inside))
        rw [read, bind_ok]
        simp only [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, bind_ok]
        split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨o, look⟩ := total
  rw [look, bind_ok]
  cases o with
  | none => rfl
  | some g =>
    cases Option.some.inj ((flow_at_iff look rfl).symm.trans found)
    simpa [alloc.vec.Vec.is_empty] using route

/-- **A packet that a port has cut** belongs to a selective pair. It names an attempt of its sender, and its size is the trim size or the rest of the flow. -/
theorem Accepted.cut_placed (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q : Packet} (mq : q ∈ im.initial_packets.val) {h : image.RoceTrimmedHeader}
    (cut : q.kind = .RoceTrimmed h) : ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧
      (∃ record, scalar.selective.find_sender s.roce_selective g.flow = ok (some record)) ∧ ∃ r c, g.kind = .Roce r ∧
        image.SimulationImage.trim_config im = ok (some c) ∧ h.psn.val < r.pacer.total_bytes.val ∧ h.psn.val % r.pacer.mtu_bytes.val = 0 ∧
          q.size_bytes.val = min c.size_bytes.val (r.pacer.total_bytes.val - h.psn.val) ∧ q.size_bytes.val ≤ r.pacer.mtu_bytes.val := by
  obtain ⟨config, t⟩ := a.trimmed
  obtain ⟨s, ms, g, mg, flow, look, r, c, kind, rfl, inside, place, size⟩ := t.cut (fun s ms g mg r kind => (a.sized ms mg kind).1) mq cut
  refine ⟨s, ms, g, mg, flow, look, r, c, kind, t.read, inside, place, size, ?_⟩
  obtain ⟨record, look⟩ := look
  obtain ⟨f, found, mf, id⟩ := a.sent ms mg
  have route := a.flows.routes a.staging a.single ms mg kind mf id
  have less := (t.admitted rfl).shorter s ms g mg (crossing found route) r.pacer.mtu_bytes.val ⟨r, record, kind, rfl, look⟩
  rw [size]
  exact (Nat.min_le_left _ _).trans less.le

/-- **No other packet with an end belongs to a RoCE sender**: it is of TCP or of HPCC. -/
theorem Accepted.foreign (a : Accepted HPCC SPRAY SWIFT TRIM im last) {q : Packet} (mq : q ∈ im.initial_packets.val) (onward : HostArm.forward q.kind = true)
    (ends : edgeOf q ≠ none) {s : image.HostState} (ms : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) (flow : g.flow = q.flow)
    {r : image.RoceGenerator} (kind : g.kind = .Roce r) : (∃ h, q.kind = .RoceData h) ∨ ∃ h, q.kind = .RoceTrimmed h := by
  have check := a.fit q mq s ms g mg flow
  unfold edgeOf at ends
  cases is : q.kind <;> simp only [is, HostArm.forward, kindOf, reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true] at ends onward check
  case RoceData h => exact .inl ⟨h, rfl⟩
  case RoceTrimmed h => exact .inr ⟨h, rfl⟩
  case TcpData h =>
    obtain ⟨t, tcp⟩ := (a.typed.segment mq is).2 s ms g mg flow
    cases kind.symm.trans tcp
  case HpccData => obtain ⟨_, other, _⟩ := check; cases kind.symm.trans other
  all_goals simp at onward

end DispatchProof.Accept
