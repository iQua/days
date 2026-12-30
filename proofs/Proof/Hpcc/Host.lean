import Proof.Hpcc.Control

/-!
# HPCC scalar host and switch runtime refinement

Refines runtime functions of `days_executor::scalar::hpcc`. [Settle.lean](Settle.lean) has the pacing, and [Tick.lean](Tick.lean), [Frame.lean](Frame.lean),
[Reply.lean](Reply.lean) and [Timeout.lean](Timeout.lean) have the whole steps.
- Packet size and packet build: `packet_wire_bytes`, `data_packet`
- Go-Back-N receive in order: `receive_data`
- The controller of a reply, and whether a timeout is live: `feedback_control`, `live_timeout`
- Switch INT lifecycle: `switch_int_drop`, `switch_int_dequeue`
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

attribute [local simp]
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame
  core.result.Result.Insts.CoreOpsTry.branch
  core.option.Option.ok_or
  lift

/-! ### `packet_wire_bytes` -/

theorem packet_wire_bytes_refines (sender : hpcc.HpccGenerator) (psn : U64) :
    ∃ o, scalar.hpcc.packet_wire_bytes sender psn = ok o ∧
      o.map (·.val) =
        let p := HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val psn.val
        if p + sender.int_wire_bytes.val ≤ HpccSpec.maxU64 then
          some (p + sender.int_wire_bytes.val)
        else none := by
  obtain ⟨p, hp, hpv⟩ := packet_payload_bytes_refines sender.pacer.mtu_bytes sender.pacer.total_bytes psn
  have hadd := U64.checked_add_bv_spec p sender.int_wire_bytes
  refine ⟨U64.checked_add p sender.int_wire_bytes, ?_, ?_⟩
  · simp only [scalar.hpcc.packet_wire_bytes, hp, bind_ok]
  · cases e : U64.checked_add p sender.int_wire_bytes <;> rw [e] at hadd
    · simp only at hadd
      have hgt : p.val + sender.int_wire_bytes.val > HpccSpec.maxU64 := by
        rw [U64.max_eq] at hadd; simp only [HpccSpec.maxU64]; omega
      rw [← hpv]
      simp [show ¬(p.val + sender.int_wire_bytes.val ≤ HpccSpec.maxU64) by omega]
    · rename_i w
      obtain ⟨hle, hwv, _⟩ := hadd
      have hle' : p.val + sender.int_wire_bytes.val ≤ HpccSpec.maxU64 := by
        rw [U64.max_eq] at hle; simp only [HpccSpec.maxU64]; omega
      rw [← hpv]
      simp [hle', hwv]

/-! ### `data_packet` and `receive_data` -/

theorem data_packet_refines (flow : event.FlowId) (now : U64) (emission : roce.RoceEmission)
    (wire_bytes : U64) :
    ∃ r, scalar.hpcc.data_packet flow now emission wire_bytes = ok r ∧
      if _h : emission.bytes.val ≤ HpccSpec.maxU32 then
        ∃ pkt, r = .Ok pkt ∧
          pkt.id = emission.payload ∧ pkt.flow = flow ∧
          pkt.size_bytes = wire_bytes ∧ pkt.ecn_marked = false ∧
          ∃ hdr, pkt.kind = .HpccData hdr ∧
            hdr.psn = emission.psn ∧ hdr.sent_time_ns = now ∧
            hdr.payload_bytes.val = emission.bytes.val ∧
            hdr.retransmission = emission.retransmission
      else
        r = .Err (.InconsistentRocePacket flow emission.payload) := by
  have hmax32 : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = HpccSpec.maxU32 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; decide
  unfold scalar.hpcc.data_packet
  by_cases hbig : emission.bytes > core.convert.num.FromU64U32.from core.num.U32.MAX
  · have hgt : ¬(emission.bytes.val ≤ HpccSpec.maxU32) := by
      have := (UScalar.lt_equiv _ _).mp hbig; rw [hmax32] at this; omega
    exact ⟨.Err (.InconsistentRocePacket flow emission.payload),
      by simp only [lift, bind_ok, hbig, ↓reduceIte], by simp only [hgt, ↓reduceDIte]⟩
  · have hle : emission.bytes.val ≤ HpccSpec.maxU32 := by
      have := (UScalar.lt_equiv _ _).not.mp hbig; rw [hmax32] at this; omega
    have hcast : (UScalar.cast .U32 emission.bytes).val = emission.bytes.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt]
      simp only [HpccSpec.maxU32] at hle; omega
    let pkt : image.PacketDescriptor := {
      id := emission.payload,
      flow,
      size_bytes := wire_bytes,
      ecn_marked := false,
      kind := .HpccData {
        psn := emission.psn,
        sent_time_ns := now,
        payload_bytes := UScalar.cast .U32 emission.bytes,
        retransmission := emission.retransmission
      }
    }
    refine ⟨.Ok pkt, by simp only [lift, bind_ok, hbig, ↓reduceIte, pkt], ?_⟩
    simp only [hle, ↓reduceDIte]
    exact ⟨pkt, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, hcast, rfl⟩

/-- `receive_data` validates payload bounds against `header.payload_bytes` (not wire size),
advances `expected_psn` by `header.payload_bytes`, and echoes `sent_time_ns`, `payload_bytes`,
and `ce_echo` into `HpccAck` / `HpccNack` with `size_bytes = receiver.ack_size_bytes`. -/
theorem receive_data_in_order_refines
    (node count : U64) (receiver : image.RoceReceiverState)
    (packet : image.PacketDescriptor) (header : hpcc.HpccDataHeader)
    (now received next sourced : U64) (idle pending : Bool)
    (hpos : 0 < header.payload_bytes.val)
    (hwire : header.payload_bytes.val ≤ packet.size_bytes.val)
    (hin : header.psn = receiver.expected_psn)
    (hbound : header.psn.val + header.payload_bytes.val ≤ receiver.total_bytes.val)
    (hkind : packet.kind = .HpccData header)
    (hpkt_room : receiver.packets_since_ack.val < U64.max)
    (hrec_room : received.val < U64.max)
    (halloc_ok : ∃ pid n1 s1, scalar.hpcc.allocate node count next sourced = ok (.Ok pid, n1, s1)) :
    ∃ step rec' r1 n1 s1 p1,
      scalar.hpcc.receive_data node count receiver packet header now received next sourced idle pending =
        ok (.Ok step, rec', r1, n1, s1, p1) ∧
      rec'.expected_psn.val = receiver.expected_psn.val + header.payload_bytes.val ∧
      step.advance.val = header.payload_bytes.val ∧
      r1.val = received.val + 1 ∧
      (∀ fb, step.feedback = some fb →
        fb.size_bytes = receiver.ack_size_bytes ∧
        fb.ecn_marked = false ∧
        fb.kind = .HpccAck {
          acknowledgment := rec'.expected_psn,
          echoed_sent_time_ns := header.sent_time_ns,
          acknowledged_bytes := header.payload_bytes,
          ce_echo := packet.ecn_marked
        }) := by
  let pb : U64 := core.convert.num.FromU64U32.from header.payload_bytes
  have hpbv : pb.val = header.payload_bytes.val := core.convert.num.FromU64U32.from_val_eq _
  have hpb0 : pb ≠ 0#u64 := fun h => by
    have : pb.val = 0 := by rw [h]; rfl
    omega
  have hlt_w : ¬(packet.size_bytes < pb) := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; omega
  have htot_max : receiver.total_bytes.val ≤ U64.max := by
    rw [U64.max_eq]; exact U64.le_max _
  have hadd_p := U64.checked_add_bv_spec header.psn pb
  cases eadd : U64.checked_add header.psn pb with
  | none =>
    rw [eadd] at hadd_p; simp only at hadd_p; omega
  | some psn_end =>
    rw [eadd] at hadd_p
    obtain ⟨_, hpsn_endv, _⟩ := hadd_p
    have hnot_gt : ¬(psn_end > receiver.total_bytes) := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; omega
    obtain ⟨exp1, hexp1, hexp1v⟩ := u64_add receiver.expected_psn pb (by
      rw [← hin]; omega)
    obtain ⟨psa1, hpsa1, hpsa1v⟩ := u64_add receiver.packets_since_ack 1#u64 (by
      rw [show (1#u64).val = 1 from rfl]; omega)
    obtain ⟨adv, hadv, hadvv⟩ := u64_sub exp1 receiver.expected_psn (by omega)
    have hrec_add := U64.checked_add_bv_spec received 1#u64
    cases erec : U64.checked_add received 1#u64 with
    | none =>
      rw [erec] at hrec_add; simp only [show (1#u64).val = 1 from rfl] at hrec_add; omega
    | some rec1 =>
      rw [erec] at hrec_add
      obtain ⟨_, hrec1v, _⟩ := hrec_add
      rw [show (1#u64).val = 1 from rfl] at hrec1v
      have hroce : ∃ act rec',
          roce.receive receiver header.psn pb now = ok (act, rec') ∧
          rec'.expected_psn = exp1 ∧ rec'.ack_size_bytes = receiver.ack_size_bytes ∧
          (act = .Ack ∨ act = .None) := by
        unfold roce.receive
        simp only [hin, ↓reduceIte, hexp1, hpsa1, bind_ok]
        by_cases h1 : psa1 ≥ receiver.ack_every_packets
        · exact ⟨.Ack, { receiver with expected_psn := exp1, packets_since_ack := 0#u64 },
            by simp [h1, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inl rfl⟩
        · by_cases h2 : exp1 = receiver.total_bytes
          · exact ⟨.Ack, { receiver with expected_psn := exp1, packets_since_ack := 0#u64 },
              by simp [h1, h2, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inl rfl⟩
          · exact ⟨.None, { receiver with expected_psn := exp1, packets_since_ack := psa1 },
              by simp [h1, h2, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inr rfl⟩
      obtain ⟨act, rec', hroce_eq, hexp_eq, hack_sz, hact_cases⟩ := hroce
      have hec : image.PacketDescriptor.ecn_codepoint packet =
          ok (if packet.ecn_marked then image.EcnCodepoint.Ce else image.EcnCodepoint.Ect0) := by
        cases hmk : packet.ecn_marked <;>
          simp [image.PacketDescriptor.ecn_codepoint, hkind, image.PacketKind.travels_forward, image.PacketKind.is_data, hmk]
      have hce_eq : image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq
          (if packet.ecn_marked then image.EcnCodepoint.Ce else image.EcnCodepoint.Ect0)
          image.EcnCodepoint.Ce = ok packet.ecn_marked := by
        cases hmk : packet.ecn_marked
        · simp [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq]; decide
        · simp [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq]
      rcases hact_cases with rfl | rfl
      · obtain ⟨pid, n1, s1, halloc⟩ := halloc_ok
        let ready := if idle then !pending else false
        let p1 := if ready then true else pending
        have hnot_nack : roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq .Ack .Nack = ok false := by
          simp [roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq]; decide
        let fb : image.PacketDescriptor := {
          packet with
          id := pid,
          size_bytes := rec'.ack_size_bytes,
          ecn_marked := false,
          kind := .HpccAck {
            acknowledgment := rec'.expected_psn,
            echoed_sent_time_ns := header.sent_time_ns,
            acknowledged_bytes := header.payload_bytes,
            ce_echo := packet.ecn_marked
          }
        }
        refine ⟨{ advance := adv, feedback := some fb, ready }, rec', rec1, n1, s1, p1, ?_, ?_, ?_, hrec1v, ?_⟩
        · unfold scalar.hpcc.receive_data
          have hpb_eq : core.convert.num.FromU64U32.from header.payload_bytes = pb := rfl
          rw [hpb_eq]
          simp only [lift, bind_ok, hpb0, hlt_w, eadd, core.option.Option.is_none_or,
            scalar.hpcc.receive_data.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
            hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte, hroce_eq, erec,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
          cases idle <;> cases pending <;>
            simp [hexp_eq, hadv, roce.RoceReceiverAction.sends_feedback, halloc, hec, hce_eq,
              hnot_nack, fb, ready, p1]
        · rw [hexp_eq, hexp1v, hpbv]
        · dsimp only; omega
        · intro fb' hfb; cases hfb; exact ⟨hack_sz, rfl, rfl⟩
      · refine ⟨{ advance := adv, feedback := none, ready := false }, rec', rec1, next, sourced, pending,
          ?_, ?_, ?_, hrec1v, fun _ h => by cases h⟩
        · unfold scalar.hpcc.receive_data
          have hpb_eq : core.convert.num.FromU64U32.from header.payload_bytes = pb := rfl
          rw [hpb_eq]
          simp only [lift, bind_ok, hpb0, hlt_w, eadd, core.option.Option.is_none_or,
            scalar.hpcc.receive_data.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
            hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte, hroce_eq, erec,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
          simp [hexp_eq, hadv, roce.RoceReceiverAction.sends_feedback]
        · rw [hexp_eq, hexp1v, hpbv]
        · dsimp only; omega

/-! ### `feedback_control`, `feedback` and `live_timeout` -/

/-- Completed pairs (`snd_una_before ≥ total` or `snd_una ≥ total`) ignore feedback completely.
Live pairs reconstruct per-hop samples and apply `HpccSpec.onAck` via `on_ack_refines`. -/
theorem feedback_control_refines
    (hpcc_gen : hpcc.HpccGenerator) (history : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (switch_links : Slice (event.LinkId × U64)) (hops : Slice hpcc.HpccIntHop)
    (packet : image.PacketDescriptor) (acknowledgment snd_una_before : U64)
    (hvalid : HpccSpec.validConfig (cfgOf hpcc_gen.config) = true) :
    ∃ r gen' hist',
      scalar.hpcc.feedback_control hpcc_gen history switch_links hops packet acknowledgment snd_una_before =
        ok (r, gen', hist') ∧
      if snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val ∨
         hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val then
        r = .Ok () ∧ gen' = hpcc_gen ∧ hist' = history
      else
        match HpccSpec.reconstructSamples
            (switch_links.val.map fun p => (p.1.val, p.2.val))
            (hops.val.map hopOf) with
        | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
        | some samples =>
          match HpccSpec.onAck (cfgOf hpcc_gen.config)
              (stateOf { window_bytes := hpcc_gen.window_bytes,
                         reference_window_bytes := hpcc_gen.reference_window_bytes,
                         current_rate_bps := hpcc_gen.current_rate_bps,
                         last_update_seq := hpcc_gen.last_update_seq,
                         smoothed_u_q32 := hpcc_gen.smoothed_u_q32,
                         inc_stage := hpcc_gen.inc_stage } history.val)
              acknowledgment.val hpcc_gen.next_psn.val samples with
          | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
          | some s' =>
            r = .Ok () ∧
            stateOf { window_bytes := gen'.window_bytes,
                      reference_window_bytes := gen'.reference_window_bytes,
                      current_rate_bps := gen'.current_rate_bps,
                      last_update_seq := gen'.last_update_seq,
                      smoothed_u_q32 := gen'.smoothed_u_q32,
                      inc_stage := gen'.inc_stage } hist'.val = s' ∧
            gen'.pacer = hpcc_gen.pacer ∧ gen'.config = hpcc_gen.config ∧
            gen'.next_psn = hpcc_gen.next_psn ∧ gen'.snd_una = hpcc_gen.snd_una := by
  unfold scalar.hpcc.feedback_control
  by_cases h1 : snd_una_before ≥ hpcc_gen.pacer.total_bytes
  · have h1v : snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val := (UScalar.le_equiv _ _).mp h1
    exact ⟨.Ok (), hpcc_gen, history, by simp [h1], by simp [h1v]⟩
  · by_cases h2 : hpcc_gen.snd_una ≥ hpcc_gen.pacer.total_bytes
    · have h2v : hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val := (UScalar.le_equiv _ _).mp h2
      exact ⟨.Ok (), hpcc_gen, history, by simp [h1, h2], by simp [h2v]⟩
    · have hlive : ¬(snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val ∨
          hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val) := by
        have ha := (UScalar.le_equiv hpcc_gen.pacer.total_bytes snd_una_before).not.mp h1
        have hb := (UScalar.le_equiv hpcc_gen.pacer.total_bytes hpcc_gen.snd_una).not.mp h2
        omega
      obtain ⟨os, hos, hosv⟩ := reconstruct_samples_refines switch_links hops
      cases os with
      | none =>
        simp only [Option.map_none] at hosv
        refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), hpcc_gen, history, ?_, ?_⟩
        · simp [h1, h2, hos]
        · simp [hlive, ← hosv]
      | some samples_vec =>
        simp only [Option.map_some] at hosv
        let st0 : hpcc.HpccControlState := {
          window_bytes := hpcc_gen.window_bytes,
          reference_window_bytes := hpcc_gen.reference_window_bytes,
          current_rate_bps := hpcc_gen.current_rate_bps,
          last_update_seq := hpcc_gen.last_update_seq,
          smoothed_u_q32 := hpcc_gen.smoothed_u_q32,
          inc_stage := hpcc_gen.inc_stage
        }
        obtain ⟨ost, hist1, hon, honv⟩ := on_ack_refines hpcc_gen.config st0 history
          acknowledgment hpcc_gen.next_psn (alloc.vec.Vec.deref samples_vec) hvalid
        have hderef : (alloc.vec.Vec.deref samples_vec).val = samples_vec.val := by
          simp [alloc.vec.Vec.deref]
        rw [hderef] at honv
        cases ost with
        | none =>
          simp only [Option.map_none] at honv
          refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), hpcc_gen, hist1, ?_, ?_⟩
          · simp [h1, h2, hos, hpcc.HpccGenerator.control_state, hon, st0]
          · simp only [hlive, ↓reduceIte, ← hosv]
            change match HpccSpec.onAck (cfgOf hpcc_gen.config) (stateOf st0 history.val)
              acknowledgment.val hpcc_gen.next_psn.val (samples_vec.val.map sampleOf) with
              | none => _ | some _ => _
            rw [← honv]
            trivial
        | some st1 =>
          simp only [Option.map_some] at honv
          let gen1 : hpcc.HpccGenerator := {
            hpcc_gen with
            window_bytes := st1.window_bytes,
            reference_window_bytes := st1.reference_window_bytes,
            current_rate_bps := st1.current_rate_bps,
            last_update_seq := st1.last_update_seq,
            smoothed_u_q32 := st1.smoothed_u_q32,
            inc_stage := st1.inc_stage
          }
          refine ⟨.Ok (), gen1, hist1, ?_, ?_⟩
          · simp [h1, h2, hos, hpcc.HpccGenerator.control_state, hon,
              hpcc.HpccGenerator.apply_control_state, st0, gen1]
          · simp only [hlive, ↓reduceIte, ← hosv]
            change match HpccSpec.onAck (cfgOf hpcc_gen.config) (stateOf st0 history.val)
              acknowledgment.val hpcc_gen.next_psn.val (samples_vec.val.map sampleOf) with
              | none => _ | some s' => _
            rw [← honv]
            exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩

theorem live_timeout_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (parent : event.Event) :
    scalar.hpcc.live_timeout g sender parent =
      ok (decide (sender.rto_ns.val ≠ 0 ∧ sender.snd_una.val < g.bytes_emitted.val ∧
        sender.rto_deadline_ns = parent.key.time_ns ∧
        sender.pacing_timer_payload = parent.payload)) := by
  unfold scalar.hpcc.live_timeout
  by_cases h1 : sender.rto_ns = 0#u64
  · have h1v : sender.rto_ns.val = 0 := by rw [h1]; rfl
    have h1b : (sender.rto_ns != 0#u64) = false := by simp [h1]
    simp [h1b, h1v]
  · have h1v : sender.rto_ns.val ≠ 0 := fun hz => h1 ((UScalar.eq_equiv _ _).mpr hz)
    have h1b : (sender.rto_ns != 0#u64) = true := by simp [h1]
    by_cases h2 : sender.snd_una < g.bytes_emitted
    · have h2v := (UScalar.lt_equiv _ _).mp h2
      by_cases h3 : sender.rto_deadline_ns = parent.key.time_ns
      · simp [h1b, h2, h3, h1v, h2v, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
      · simp [h1b, h2, h3]
    · have h2v : ¬(sender.snd_una.val < g.bytes_emitted.val) := (UScalar.lt_equiv _ _).not.mp h2
      simp [h1b, h2, h2v]

/-! ### `switch_int_drop` and `switch_int_dequeue` -/

theorem switch_int_drop_refines (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor)
    (is_first_switch_hop : Bool)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) int.live_int.val) :
    ∃ r int', scalar.hpcc.switch_int_drop int packet is_first_switch_hop = ok (r, int') ∧
      StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
      int'.tx_bytes = int.tx_bytes ∧ int'.stamps = int.stamps ∧
      match packet.kind with
      | .HpccData _ =>
        if is_first_switch_hop then r = .Ok () ∧ int' = int
        else
          (∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = .Ok () ∧
            int'.live_int.val.length + 1 = int.live_int.val.length ∨
          (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
            r = .Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int
      | .HpccAck _ | .HpccNack _ =>
        (∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = .Ok () ∧
          int'.live_int.val.length + 1 = int.live_int.val.length ∨
        (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
          r = .Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int
      | _ => r = .Ok () ∧ int' = int := by
  have hrem_case :
      ∃ (r : core.result.Result Unit scalar.ExecutionError) (int' : hpcc.SwitchIntState),
        (do
          let (o, v) ← hpcc.live_int_remove int.live_int packet.id
          if core.option.Option.is_none o then
            ok (core.result.Result.Err (.InconsistentRocePacket packet.flow packet.id), { int with live_int := v })
          else ok (core.result.Result.Ok (), { int with live_int := v })) = ok (r, int') ∧
        StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
        int'.tx_bytes = int.tx_bytes ∧ int'.stamps = int.stamps ∧
        ((∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = core.result.Result.Ok () ∧
           int'.live_int.val.length + 1 = int.live_int.val.length ∨
         (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
           r = core.result.Result.Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int) := by
    obtain ⟨rem, v, hrem, hspec⟩ := live_int_remove_spec int.live_int packet.id hsorted
    cases rem with
    | none =>
      obtain ⟨rfl, hnot⟩ := hspec
      exact ⟨.Err (.InconsistentRocePacket packet.flow packet.id), int,
        by simp [hrem, core.option.Option.is_none], hsorted, rfl, rfl, Or.inr ⟨hnot, rfl, rfl⟩⟩
    | some x =>
      obtain ⟨p, hp, rfl, hpid, hv, hvs⟩ := hspec
      have hlen : v.val.length + 1 = int.live_int.val.length := by
        rw [hv, List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
      exact ⟨.Ok (), { int with live_int := v }, by simp [hrem, core.option.Option.is_none],
        hvs, rfl, rfl, Or.inl ⟨⟨_, List.getElem_mem hp, hpid⟩, rfl, hlen⟩⟩
  cases hk : packet.kind with
  | HpccData _ =>
    cases is_first_switch_hop with
    | true => exact ⟨.Ok (), int, by simp [scalar.hpcc.switch_int_drop, hk], hsorted, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
      exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk, Bool.false_eq_true, ↓reduceIte]; exact hrun,
        hs, htx, hst, hcase⟩
  | HpccAck _ =>
    obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
    exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk]; exact hrun, hs, htx, hst, hcase⟩
  | HpccNack _ =>
    obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
    exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk]; exact hrun, hs, htx, hst, hcase⟩
  | _ =>
    exact ⟨.Ok (), int, by simp [scalar.hpcc.switch_int_drop, hk], hsorted, rfl, rfl, rfl, rfl⟩

/-- Switch egress dequeue on an `HpccData` packet stamps `(waiting_after_dequeue, now_ns, tx_bytes_before)`
matching `HpccSpec.stampDequeue` and advances `tx_bytes` by `packet.size_bytes`. -/
theorem switch_int_dequeue_data_refines
    (node : event.NodeId) (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor)
    (hdr : hpcc.HpccDataHeader) (waiting now_ns : U64) (is_first_switch_hop : Bool)
    (hk : packet.kind = .HpccData hdr)
    (hstamps : int.stamps = true)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) int.live_int.val)
    (hroom : ∀ e ∈ int.live_int.val, e.hops.val.length < Usize.max) :
    ∃ r int', scalar.hpcc.switch_int_dequeue node int packet waiting now_ns is_first_switch_hop =
        ok (r, int') ∧
      StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
      if is_first_switch_hop then
        match HpccSpec.stampDequeue true true waiting.val now_ns.val int.tx_bytes.val packet.size_bytes.val [] with
        | none => r = .Err (.CounterOverflow node)
        | some (nextTx, hopsSpec) =>
          ∃ rec_, r = .Ok (some rec_) ∧ rec_.payload = packet.id ∧
            rec_.hops.val.map hopOf = hopsSpec ∧ int'.tx_bytes.val = nextTx ∧
            int'.live_int = int.live_int
      else
        match int.live_int.val.find? (fun e => e.payload == packet.id) with
        | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
        | some prevRec =>
          match HpccSpec.stampDequeue true true waiting.val now_ns.val int.tx_bytes.val packet.size_bytes.val
              (prevRec.hops.val.map hopOf) with
          | none => r = .Err (.CounterOverflow node)
          | some (nextTx, hopsSpec) =>
            ∃ rec_, r = .Ok (some rec_) ∧ rec_.payload = packet.id ∧
              rec_.hops.val.map hopOf = hopsSpec ∧ int'.tx_bytes.val = nextTx := by
  cases is_first_switch_hop with
  | true =>
    let emptyHops := alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize
    have h0_lt : emptyHops.val.length < Usize.max := by
      rw [vec_with_capacity_val]; simp only [List.length_nil]
      cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
    obtain ⟨o, hops1, hst, hstv⟩ := stamp_dequeue_refines true true waiting now_ns int.tx_bytes
      packet.size_bytes emptyHops (fun _ _ => h0_lt)
    have hemp : emptyHops.val.map hopOf = [] := by
      dsimp only [emptyHops]; rw [vec_with_capacity_val, List.map_nil]
    cases o with
    | none =>
      refine ⟨.Err (.CounterOverflow node), int, ?_, hsorted, ?_⟩
      · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps,
          show alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize = emptyHops from rfl, hst]
      · simp only [hemp] at hstv
        simp [hstv.1]
    | some nextTx =>
      refine ⟨.Ok (some { payload := packet.id, hops := hops1 }), { int with tx_bytes := nextTx },
        ?_, hsorted, ?_⟩
      · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps,
          show alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize = emptyHops from rfl, hst]
      · simp only [hemp] at hstv
        dsimp only
        rw [hstv]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨rem, v, hrem, hspec⟩ := live_int_remove_spec int.live_int packet.id hsorted
    cases rem with
    | none =>
      obtain ⟨rfl, hnot⟩ := hspec
      have hfind : int.live_int.val.find? (fun e => e.payload == packet.id) = none := by
        rw [List.find?_eq_none]
        intro e he; simp [hnot e he]
      refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), int, ?_, hsorted, ?_⟩
      · cases int; simp_all [scalar.hpcc.switch_int_dequeue]
      · simp [hfind]
    | some prevRec =>
      obtain ⟨p, hp, rfl, hpid, hv, hvs⟩ := hspec
      have hfind : int.live_int.val.find? (fun e => e.payload == packet.id) = some int.live_int.val[p] := by
        have hmem := List.getElem_mem hp
        cases hf : int.live_int.val.find? (fun e => e.payload == packet.id) with
        | none =>
          have := (List.find?_eq_none.mp hf) _ hmem
          simp [hpid] at this
        | some found =>
          have hf_mem := List.mem_of_find?_eq_some hf
          have hf_pred := List.find?_some hf
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hf_mem
          have hqid : int.live_int.val[q].payload = packet.id := by simpa using hf_pred
          have hqp : q = p := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := hsorted q p hq hp hlt; dsimp only at this; rw [hqid, hpid] at this; exact Nat.lt_irrefl _ this
            · have := hsorted p q hp hq hgt; dsimp only at this; rw [hqid, hpid] at this; exact Nat.lt_irrefl _ this
          subst hqp; rfl
      obtain ⟨o, hops1, hst, hstv⟩ := stamp_dequeue_refines true true waiting now_ns int.tx_bytes
        packet.size_bytes int.live_int.val[p].hops (fun _ _ => hroom _ (List.getElem_mem hp))
      cases o with
      | none =>
        refine ⟨.Err (.CounterOverflow node), { int with live_int := v }, ?_, hvs, ?_⟩
        · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps, hrem, hst]
        · simp [hfind, hstv.1]
      | some nextTx =>
        refine ⟨.Ok (some { payload := packet.id, hops := hops1 }),
          { int with tx_bytes := nextTx, live_int := v }, ?_, hvs, ?_⟩
        · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps, hrem, hst]
        · simp only [Bool.false_eq_true, ↓reduceIte, hfind, hstv]
          exact ⟨_, rfl, rfl, rfl, trivial⟩

end HpccProof
