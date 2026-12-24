import Proof.Accept.LinkRows
import Proof.Accept.Receivers
import Proof.Accept.Paths
import Proof.Dispatch.DcqcnImageWitness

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

theorem no_bits : roce_selective.popcount64 0#u64 = ok 0#u32 := by
  obtain ⟨n, run, is⟩ := SelectiveProof.popcount64_refines 0#u64
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (is.trans (by decide))))

/-- `Asked` for a queue pair with selective recovery. -/
theorem asked_selective {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {r s back}
    (kind : g.kind = .Roce r) (found : scalar.selective.find_sender_mut selective g.flow = ok (some s, back))
    (state : validate.selective.state g r s = ok (.Ok ())) (count at' : U64)
    (timer : validate.selective.timeout (reads fun _ : Unit => at').FnMutInst.FnOnceInst r s count () = ok (.Ok ())) : Asked selective g := by
  unfold Asked
  rw [kind]
  refine ⟨fun back none' => ?_, fun s' back' found' => ?_⟩
  · rw [found] at none'; simp at none'
  · rw [found] at found'
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at found'
    obtain ⟨rfl, _⟩ := found'
    exact ⟨state, _, _, count, (), timer⟩

/-- `Attended`, with the engine's search for each record. -/
theorem received_of {im : Image} (receivers : ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state →
      ∀ p ∈ state.receivers.val, ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.flow = p.flow ∧ g.kind = .Roce r ∧
        (∃ back, scalar.selective.find_sender_mut h'.roce_selective g.flow = ok (some s, back)) ∧
        validate.selective.receiver r s p = ok (.Ok ())) : Attended im := by
  intro h mh state has p mp
  obtain ⟨h', mh', g, mg, r, s, flow, kind, ⟨_, look⟩, run⟩ := receivers h mh state has p mp
  exact ⟨h', mh', g, mg, r, s, flow, kind, HostArm.recordFor_some look, run⟩

/-- `RatesAll` for an image without a token bucket source. No configuration makes one. -/
theorem rates_of {im : Image} (none' : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind ≠ .Rate r) : OnSpec.RatesAll im :=
  fun h mh g mg r is => absurd is (none' h mh g mg r)

/-- `ConstantsAll` from the checks of each sender. A sender has another kind, or it has a stage, or its three checks return. -/
theorem constants_of {im : Image} (each : ∀ h ∈ im.host_states.val, ∀ x ∈ h.generators.val.zipIdx,
    ((∀ c, x.1.kind ≠ .Constant c) ∨ ∃ w, h.stages.val[x.2]? = some (some w)) ∨ ∃ c, x.1.kind = .Constant c ∧
      validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining x.1 c = ok (.Ok left) ∧
        ∃ (read : core.ops.function.Fn Unit event.PayloadId (Option Packet)) (count : core.ops.function.Fn Unit (event.PayloadId × U64) Usize)
          (active : Bool), validate.source.constant_emission read count x.1 c left im.stop_time_ns () () = ok (.Ok active) ∧
          ∀ q ∈ im.initial_packets.val, x.1.flow = q.flow → validate.source.full_packet q c.packet_size_bytes = ok true) : OnSpec.ConstantsAll im := by
  have checked : ∀ h ∈ im.host_states.val, ∀ (i : Nat) g, h.generators.val[i]? = some g → OnSpec.Sourced h.stages.val i → ∀ c, g.kind = .Constant c → _ :=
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
theorem vetted_of {im : Image} (none' : ∀ h ∈ im.host_states.val, (∀ g ∈ h.generators.val, ∀ q, g.kind ≠ .Swift q) ∧
    (HostArm.receiversOf h).swift = []) : OnSpec.Vetted im :=
  ⟨fun h mh g mg q is => absurd is ((none' h mh).1 g mg q), fun h mh r mr => by rw [(none' h mh).2] at mr; cases mr⟩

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

theorem vacant_loop_quiet {l : image.HostPfcState} (none' : ∀ w ∈ l.pause_parked.val, w.entries = []) (n : Nat) : ∀ {k : Usize}, 8 - k.val = n →
    validate.parked.vacant_loop l k = ok true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k left
    rw [validate.parked.vacant_loop]
    simp only [lift, bind_ok]
    split
    · next more =>
      have inside : k.val < 8 := by simpa using more
      have h : k.val < l.pause_parked.val.length := by simpa using inside
      have read : Array.index_usize l.pause_parked k = ok l.pause_parked.val[k.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem h]
      have empty := none' _ (List.getElem_mem h)
      obtain ⟨j, step, at'⟩ := Protocols.success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have size : alloc.collections.btree.set.BTreeSet.len alloc.alloc.Global.Insts.CoreAllocAllocatorClone l.pause_parked.val[k.val] =
          ok 0#usize := by
        simp only [alloc.collections.btree.set.BTreeSet.len, empty, List.length_nil, Nat.zero_le, ↓reduceIte, ok.injEq]
        apply UScalar.eq_of_val_eq
        change BitVec.toNat (BitVec.ofNat _ 0) = _
        simp
      rw [read, bind_ok, size, bind_ok]
      simp [step, ih _ (by simp at at'; omega) (k := j) rfl]
    · rfl

/-- A link with empty lists passes the check of the validator. -/
theorem quiet_vacant {l : image.HostPfcState} (pfc : ∃ pfc, image.HostPfcState.is_pfc l = ok pfc)
    (credit : ∃ credit, image.HostPfcState.credit_state l = ok credit) (none' : ∀ w ∈ l.pause_parked.val, w.entries = []) :
    validate.parked.vacant l = ok true := by
  obtain ⟨pfc, one⟩ := pfc
  obtain ⟨credit, two⟩ := credit
  unfold validate.parked.vacant
  rw [one, bind_ok, two, bind_ok, vacant_loop_quiet none' _ rfl]
  cases pfc <;> cases credit <;> simp

/-- `Parking` for an image with empty sets. Each pair whose stage has started has a tick to come. -/
theorem parking_of {im : Image} (each : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l →
    (∀ c ∈ l.paused_by_controller.val, c.entries = []) ∧ (∃ pfc, image.HostPfcState.is_pfc l = ok pfc) ∧
      (∃ credit, image.HostPfcState.credit_state l = ok credit) ∧ (∀ w ∈ l.pause_parked.val, w.entries = []) ∧
        ∀ x ∈ s.generators.val.zipIdx, ∃ record, scalar.selective.find_sender s.roce_selective x.1.flow = ok record ∧
          (PfcControl.Host.activeAt s.stages.deref x.2 = false ∨ validate.parked.waits x.1 record = ok false) ∧
            ∀ cls, Scheduled l cls x.1 record (!PfcControl.Host.activeAt s.stages.deref x.2)) : Parking im := by
  refine ⟨fun s ms l is c mem => by simp [SwitchArm.Ascending, (each s ms l is).1 c mem], fun s ms l is => quiet_vacant (each s ms l is).2.1 (each s ms l is).2.2.1 (each s ms l is).2.2.2.1,
    fun s ms l is _ => ?_, fun s ms l is i g at' cls _ record look => ?_⟩
  · obtain ⟨_, _, ⟨credit, link⟩, none', all⟩ := each s ms l is
    have same' : l.pause_parked = blank := by
      refine Aeneas.Std.Array.ext _ _ (List.ext_getElem? fun c => ?_)
      by_cases h : c < 8
      · have h' : c < l.pause_parked.val.length := by simpa using h
        have := none' _ (List.getElem_mem h')
        rw [blank_get h]
        refine (List.getElem?_eq_getElem h').trans (congrArg some ?_)
        revert this
        cases l.pause_parked.val[c]
        rintro rfl
        rfl
      · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by simpa [blank, Array.make] using h)]
    refine ⟨l.pause_parked, quiet_expected link same' fun i g at' => ?_, (agrees_iff _ _).mpr rfl⟩
    obtain ⟨record, look, rest, _⟩ := all (g, i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa only [slice_val] using at'))
    exact ⟨record, look, rest⟩
  · obtain ⟨record', look', _, check⟩ := (each s ms l is).2.2.2.2 (g, i) (List.mem_zipIdx_iff_getElem?.mpr at')
    cases (look.symm.trans look' |> Completion.same)
    exact check cls

set_option hygiene false in
/-- The check of each sender, for an image without selective recovery. -/
macro "asked_premises" : command => `(
theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  each []
  all_goals
    unfold Asked
    first
      | trivial
      | (refine ⟨fun _ _ => ?_, fun s back found => ?_⟩
         · compute
         · simp [scalar.selective.find_sender_mut] at found; done)
      | (refine ⟨3#usize, lit [], ?_⟩; compute [lit_val]; done)
      | (refine ⟨_, ?_, by compute <;> rfl, ?_, ?_, by simp, by simp, ?_⟩
         · compute
         · compute
         · compute
         · simp [TcpProof.controlOf, TcpProof.Control.Valid, TcpProof.Control.Admitted, TcpProof.renoOf, TcpProof.Control.smss,
             TcpProof.Control.phase, TcpProof.Control.recover, TcpProof.phaseOf, admitted_iff, TcpProof.cubicOf,
             TcpProof.windowOf, TcpSpec.Dctcp.scale, TcpSpec.seg, TcpSpec.maxWindow]))

set_option hygiene false in
/-- The check of each sender, for an image with selective recovery. -/
macro "selective_premises" : command => `(
theorem asked : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g := by
  each []
  all_goals
    refine asked_selective rfl (by compute; exact ⟨rfl, rfl⟩) ?_ 0#u64 0#u64 ?_
    · compute [no_bits, first_word, first_bit]
    · compute [reads])

set_option hygiene false in
/-- `Parking`, for an image in which each pair whose stage has started has a tick to come. -/
macro "parking_premise" : command => `(
theorem parking : Parking compiled := by
  apply parking_of
  each []
  all_goals
    intro l has
    first
      | (cases has; done)
      | (cases has
         refine ⟨by look [Small.eight], ⟨_, by compute; rfl⟩, ⟨_, by compute; rfl⟩, by look [Small.eight], ?_⟩
         each [List.zipIdx_cons, List.zipIdx_nil]
         all_goals
           refine ⟨_, by compute; rfl, ?_, fun cls => ?_⟩
           · first
               | (right; compute; done)
               | (left; compute [PfcControl.Host.activeAt]; done)
           · first
               | (unfold Scheduled; refine ⟨1#usize, ?_⟩; compute [PfcControl.Host.activeAt, no_bits, first_word, first_bit]; done)
               | (unfold Scheduled; refine ⟨0#usize, ?_⟩; compute [PfcControl.Host.activeAt]; done)
               | (unfold Scheduled; intro _; compute [PfcControl.Host.activeAt]; done)
               | compute [Scheduled, PfcControl.Host.activeAt]))

set_option hygiene false in
/-- The checks of the receivers of Go-back-N, HPCC, TCP and DCQCN pairs, each with the sender of its flow. -/
macro "replies_premise" : command => `(
theorem listened : Listened compiled := by
  unfold Listened
  each [HostArm.receiversOf]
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
  · each [HostArm.receiversOf]
    all_goals sender_found (⟨rfl, ⟨false, _, rfl, rfl⟩, fun q kind => by cases kind; compute⟩)
  · each [HostArm.receiversOf]
    all_goals first
      | sender_found (⟨rfl, ⟨false, _, rfl, rfl⟩, fun q kind => by cases kind; compute⟩)
      | (compute; done)
  · exact swift_answered vetted (by look []) (by look [HostArm.receiversOf]))

set_option hygiene false in
/-- The sender of each receiver, and the checks of selective recovery. -/
macro "answered_premise" : command => `(
parking_premise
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
           sender_found (⟨_, _, rfl, rfl, ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, by compute [no_bits, first_word, first_bit]⟩))
theorem vetted : OnSpec.Vetted compiled := by
  first
    | exact Small.Swift.vetted
    | (apply vetted_of; each [HostArm.receiversOf] <;> simp; done)
theorem rates : OnSpec.RatesAll compiled := rates_of (by look [])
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
        | (refine .inr ⟨⟨_, rfl⟩, sequenced_of (im := compiled) ?_ ?_⟩
           · look [segmentsOf]
           · compute [segmentsOf, TcpProof.Bank.Model.iterator])
  · look []
theorem bound : Bound compiled := by
  refine ⟨⟨?echoes, ?heard, ?pairs, ?rated, ?windows⟩, ?segments, ?paused, ?waits⟩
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
    look []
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
               | (compute [none_none, Dcqcn.one, lit_sat, last_u64]; done)
           · compute [Dcqcn.times, Dcqcn.one, lit_sat]
           · unfold validate.dcqcn.controller_state
             simp only [Dcqcn.scale]
             compute [Dcqcn.one, lit_sat])
  case rated =>
    look []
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
  case waits => exact parking.sound asked
  case windows =>
    each []
    all_goals
      intro q kind
      first
        | (simp at kind; done)
        | (cases kind
           exact ⟨⟨2#u64, 1#u64, by compute⟩, ⟨2#usize, lit [], by compute⟩⟩))

end DispatchProof.Accept
