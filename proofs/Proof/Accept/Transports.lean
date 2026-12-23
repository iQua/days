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

/-- `answered` of `Accepted`, from the check for each flow of the image. -/
theorem answered_of {im : Image} (each : ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f ∈ im.flows.val, f.id = g.flow →
      ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val) :
    ∀ s ∈ im.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
      ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf im g.flow = some f →
        ∃ bytes caused, validate.packets.reply (reads (replyBytes im)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
  intro s ms row mr
  obtain ⟨t, mt, g, mg, own, rest⟩ := each s ms row mr
  refine ⟨t, mt, g, mg, own, fun f found => ?_⟩
  obtain ⟨mf, id⟩ := Wiring.flow_known found
  exact rest f (by simpa [slice_val] using mf) id

/-- `Recovery` for an image in which no pair waits for the link or has queued repairs. -/
theorem recovery_of {im : Image}
    (empty : ∀ h ∈ im.host_states.val, ∀ l, h.pfc = some l → ∀ w ∈ l.pause_parked.val, w.entries = [])
    (armed : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r → r.pacer_armed = true)
    (cursors : ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state →
      (∀ g ∈ h.generators.val, ∃ s, (∃ back, scalar.selective.find_sender_mut h.roce_selective g.flow = ok (some s, back)) ∧
        s.repair_cursor.val = 0) ∧
      ∀ p ∈ state.receivers.val, ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.kind = .Roce r ∧
        (∃ back, scalar.selective.find_sender_mut h'.roce_selective g.flow = ok (some s, back)) ∧
        validate.selective.receiver r s p = ok (.Ok ())) : OnSpec.Recovery im := by
  have some' : ∀ {h : image.HostState} {flow s}, HostArm.recordFor h.roce_selective flow = some s → ∃ state, h.roce_selective = some state := by
    intro h flow s is
    cases has : h.roce_selective with
    | none => rw [has, OnSpec.bare_record ⟨_, rfl⟩] at is; cases is
    | some state => exact ⟨state, rfl⟩
  refine ⟨fun h mh g mg r s _ is x _ => ?_, fun h mh state has p mp => ?_, fun h mh l link i g r s cls at' kind is _ c w here => ?_⟩
  · obtain ⟨state, has⟩ := some' is
    obtain ⟨_, look⟩ := OnSpec.recordFor_found is
    obtain ⟨s', ⟨_, look'⟩, first⟩ := (cursors h mh state has).1 g mg
    have same := look.symm.trans look'
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at same
    obtain ⟨rfl, _⟩ := same
    rw [first]
    exact Nat.zero_le x
  · obtain ⟨h', mh', g, mg, r, s, kind, ⟨_, look⟩, run⟩ := (cursors h mh state has).2 p mp
    exact ⟨h', mh', g, mg, r, s, kind, HostArm.recordFor_some look, run⟩
  · simp [HostArm.members, empty h mh l link w (List.mem_of_getElem? here), SelectiveProof.Held, SelectiveProof.waitsOn,
      SelectiveProof.selectiveSenderState, SelectiveProof.selectivePacer, armed h mh g (List.mem_of_getElem? at') r kind]

/-- `RatesAll` for an image without a token bucket source. No configuration makes one. -/
theorem rates_of {im : Image} (none' : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind ≠ .Rate r) : OnSpec.RatesAll im :=
  fun h mh g mg r is => absurd is (none' h mh g mg r)

/-- `ConstantsAll` from the checks of each sender. A sender has another kind, or it has a stage, or its three checks return. -/
theorem constants_of {im : Image} (each : ∀ h ∈ im.host_states.val, ∀ x ∈ h.generators.val.zipIdx,
    ((∀ c, x.1.kind ≠ .Constant c) ∨ ∃ w, h.stages.val[x.2]? = some (some w)) ∨ ∃ c, x.1.kind = .Constant c ∧
      validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining x.1 c = ok (.Ok left) ∧
        ∃ (read : core.ops.function.Fn Unit event.PayloadId (Option Packet)) (count : core.ops.function.Fn Unit (event.PayloadId × U64) Usize)
          (active : Bool), validate.source.constant_emission read count x.1 c left im.stop_time_ns () () = ok (.Ok active) ∧
          ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → x.1.flow = q.flow → q.size_bytes = c.packet_size_bytes) : OnSpec.ConstantsAll im := by
  have checked : ∀ h ∈ im.host_states.val, ∀ (i : Nat) g, h.generators.val[i]? = some g → OnSpec.Sourced h.stages.val i → ∀ c, g.kind = .Constant c → _ :=
    fun h mh i g at' free c kind => (each h mh (g, i) (List.mem_zipIdx_iff_getElem?.mpr at')).resolve_left fun other =>
      other.elim (fun other => other c kind) fun ⟨w, is⟩ => free w is
  constructor
  · intro h mh i g at' free c kind
    obtain ⟨c', kind', shape, left, remains, read, count, active, emission, _⟩ := checked h mh i g at' free c kind
    cases kind.symm.trans kind'
    exact ⟨shape, left, remains, _, _, read, count, (), (), active, emission⟩
  · intro q mq data h mh i g at' free c kind flow
    obtain ⟨c', kind', _, _, _, _, _, _, _, whole⟩ := checked h mh i g at' free c kind
    cases kind.symm.trans kind'
    exact whole q mq data flow

/-- `Vetted` for an image without Swift. -/
theorem vetted_of {im : Image} (none' : ∀ h ∈ im.host_states.val, (∀ g ∈ h.generators.val, ∀ q, g.kind ≠ .Swift q) ∧
    (HostArm.receiversOf h).swift = []) : OnSpec.Vetted im :=
  ⟨fun h mh g mg q is => absurd is ((none' h mh).1 g mg q), fun h mh r mr => by rw [(none' h mh).2] at mr; cases mr⟩

/-- A port that has paused no class. -/
theorem quiet_port {p : image.PfcQueueState}
    (valid : ∀ m ∈ p.ingresses.val, ∀ (i : Usize) (h : i.val < 8), PfcControl.Threshold.Valid (PfcControl.Threshold.monitor m i h))
    (none' : ∀ c ∈ p.paused_by_controller.val, c.entries = []) : SwitchArm.PauseSound p :=
  ⟨valid, fun c mem => by simp [SwitchArm.Ascending, none' c mem]⟩

/-- **No queue pair waits for a link that nothing has paused**, if each pair has a tick to come. -/
theorem quiet_link {net : image.SimulationImage} {s : image.HostState} {l : image.HostPfcState}
    (free : ∀ c ∈ l.paused_by_controller.val, c.entries = []) (none' : ∀ w ∈ l.pause_parked.val, w.entries = [])
    (armed : ∀ g ∈ s.generators.val, ∀ r, g.kind = .Roce r → r.pacer_armed = true)
    (wound : ∀ g ∈ s.generators.val, ∀ q, g.kind = .Hpcc q → q.pacer_armed = true) :
    HostArm.LinkSound net s s.generators.val s.stages.deref l where
  sets c mem := by simp [SwitchArm.Ascending, free c mem]
  order w mem := by simp [none' w mem]
  stalled i g₀ r₀ g r cls _ _ _ _ at' kind c w here := by
    have := armed g (List.mem_of_getElem? at') r kind
    simp [none' w (List.mem_of_getElem? here), HostArm.Stalled, PfcControl.HostRole.ParkedWork, PfcControl.Grid.senderState,
      PfcControl.Grid.pacerFor, this]
  halted i g₀ q₀ g q cls _ _ _ at' kind c w here := by
    have := wound g (List.mem_of_getElem? at') q kind
    simp [none' w (List.mem_of_getElem? here), HostArm.Halted, HpccProof.senderOf, HpccProof.pacerOf, this]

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
/-- The sender of each receiver, and the checks of selective recovery. -/
macro "answered_premise" : command => `(
theorem recovery : OnSpec.Recovery compiled := by
  first
    | (apply OnSpec.Recovery.bare; look []; done)
    | (apply recovery_of
       · each []
         all_goals
           intro l has
           first
             | (cases has; done)
             | (cases has; look [Small.eight])
       · each []
         all_goals
           intro r kind
           cases kind
           rfl
       each []
       all_goals
         intro state has
         obtain rfl := Option.some.inj has
         repeat' with_reducible apply And.intro
         all_goals try each []
         all_goals first
           | exact ⟨_, ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, rfl⟩
           | (refine ⟨hosts[0], List.mem_cons_self, _, List.mem_cons_self, _, _, rfl, ⟨_, by compute; exact ⟨rfl, rfl⟩⟩, ?_⟩
              compute [no_bits, first_word, first_bit]))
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
       look [kindOf])
theorem answered : ∀ s ∈ compiled.host_states.val, ∀ row ∈ Edges.replies (HostArm.receiversOf s) s.roce_selective,
    ∃ t ∈ compiled.host_states.val, ∃ g ∈ t.generators.val, g.flow = row.1 ∧ ∀ f, HostArm.flowOf compiled g.flow = some f →
      ∃ bytes caused, validate.packets.reply (reads (replyBytes compiled)) g f () = ok (some (bytes, caused)) ∧ bytes.val ≤ row.2.val := by
  apply answered_of
  each [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded]
  all_goals
    look [replyBytes, HostArm.receiversOf, HostArm.recorded]
    try compute [reads, replyBytes, HostArm.receiversOf, HostArm.recorded])

set_option hygiene false in
/-- The premises about the senders and receivers. The term says whether the image runs HPCC. -/
macro "transport_premises" hpcc:term:max : command => `(
theorem flag : scalar.image_has_hpcc compiled = ok $hpcc := by compute [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
theorem heard : Heard compiled := by
  unfold Heard
  each [HostArm.receiversOf]
  all_goals
    try intro same'
    first
      | exact absurd same' (by decide)
      | exact ⟨0#u64, by compute⟩
      | (compute; done)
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
  constructor
  · look [kindOf]
  · apply echoes_of
    each []
    all_goals
      intro t kind
      first
        | (simp at kind; done)
        | (cases kind; look []; try compute)
  · look []
    try compute
  · each []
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
  · look []
  · look []
  · each [pfcOf]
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
  · each []
    all_goals
      intro l has
      first
        | (simp at has; done)
        | (cases has
           exact quiet_link (by look [Small.eight]) (by look [Small.eight]) (by look []) (by look []))
  · each []
    all_goals
      intro q kind
      first
        | (simp at kind; done)
        | (cases kind
           exact ⟨⟨2#u64, 1#u64, by compute⟩, ⟨2#usize, lit [], by compute⟩, by simp⟩)
theorem ticks : ∀ d ∈ compiled.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token $hpcc d.kind := by
  look [kindOf, HostArm.Token])

end DispatchProof.Accept
