import Proof.Accept.Facts
import Proof.Accept.Interpret
import Proof.Accept.Transports

/-! # The rows about TCP senders, packet kinds and PFC monitors, for one image

`sender_premises` proves them for the image `compiled` of the open namespace, from its theorem `asked`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start

/-- The controller index of `validate_pfc`, as the list of its insertions. -/
def gather : PfcControl.Validated.Declare (List PfcControl.Validated.Bit) := ⟨⟨fun _ _ => ok ()⟩, fun d k => ok ((), d ++ [k])⟩

def gathers : PfcControl.Validated.Declarations gather where
  member d x := x ∈ d
  insert d k t run x := by cases Start.same run; simp

open PfcControl in
/-- The declarations of a monitor always end. -/
theorem gathered (controlled : image.LinkDescriptor) (d : List PfcControl.Validated.Bit) (owner : event.NodeId) (m : image.PfcIngressState) (i : Usize) :
    ∃ d', validate.pfc.monitor_loop gather controlled d owner m i = ok d' := by
  rw [validate.pfc.monitor_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  · rename_i small
    obtain ⟨next, inc, succ⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have further := fun d => gathered controlled d owner m next
    simp only [Admission.index_slot _ i small, bind_ok, lift, inc, gather]
    split <;> simp only [bind_ok, uncurry] <;> exact further _
  · exact ⟨d, rfl⟩
termination_by 8 - i.val
decreasing_by scalar_tac

open DispatchProof.Small in
/-- No packet waits. -/
theorem count_quiet {T : Type} (inst : core.ops.function.Fn T event.PayloadId (Option (image.FlowDescriptor × image.PacketDescriptor)))
    (m : image.PfcIngressState) (p : T) (bytes : Std.Array U64 8#usize) :
    validate.pfc.count_waiting inst m (lit []) p bytes = ok (.Ok (), bytes) := by
  unfold validate.pfc.count_waiting
  rw [validate.pfc.count_waiting_loop.eq_def]
  simp [Slice.len, lit]

/-- The check of a monitor at a port where no packet waits. -/
def quiet (m : image.PfcIngressState) (controlled : image.LinkDescriptor) (delay : U64) : Result (core.result.Result Unit validate.pfc.IngressError) := do
  let line ← validate.pfc_line_rate_bytes controlled.rate_bps controlled.propagation_ns delay
  match line with
  | .Ok bytes => validate.pfc.validate_limits m m.max_frame_bytes bytes
  | .Err message => ok (.Err (.Arithmetic message))

/-- `Metered`, for an image in which no packet waits at a port with monitors. -/
theorem metered_of {im : Start.Image} (f : image.FlowDescriptor) (q : Packet) (each : ∀ s ∈ im.switch_states.val, ∀ port ∈ s.queues.val,
    ∀ p, DispatchProof.Completion.pfcOf port.pfc = some p → ∀ m ∈ p.ingresses.val,
      ∃ controlled ∈ im.links.val[m.controlled_link.val]?, ∃ reverse ∈ (im.channels.val[m.control_channel_index.val]?).bind (im.links.val[·.link.val]?),
        ∃ delay, m.occupancy_bytes.val = List.replicate 8 0#u64 ∧ controlled.id = m.controlled_link ∧ reverse.delay_ns 64#u64 = ok (.Ok delay) ∧ quiet m controlled delay = ok (.Ok ())) : Metered im := by
  intro s ms port mp p is m mm
  obtain ⟨controlled, _, reverse, _, delay, empty, id, time, run⟩ := each s ms port mp p is m mm
  obtain ⟨d, declared⟩ := gathered controlled [] controlled.target m 0#usize
  refine ⟨_, _, gather, reads fun _ => (f, q, none), gathers, (), ⟨fun _ => q, fun _ => f, fun _ => none⟩, DispatchProof.Small.lit [],
    DispatchProof.Small.lit [], controlled, reverse, delay, m.max_frame_bytes, controlled.target, [], d, id, time, by simp [DispatchProof.Small.lit], ?_⟩
  unfold quiet at run
  obtain ⟨line, one, run⟩ := Start.bound run
  cases line with
  | Err => cases Start.same run
  | Ok bytes =>
    have same : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 m.occupancy_bytes (Array.repeat 8#usize 0#u64) = ok false := by
      rw [PfcControl.Admission.compare_counters]
      simp only [ok.injEq, decide_eq_false_iff_not, not_not]
      exact empty.trans rfl
    dsimp only at run
    have first := count_quiet (validate.pfc.monitor.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionPairShared6FlowDescriptorShared7PacketDescriptor
      (reads fun _ : event.PayloadId => (f, q, (none : Option event.LinkId))) gather) m ((), m) (Array.repeat 8#usize 0#u64)
    unfold validate.pfc.monitor validate.pfc.validate_ingress
    simp only [uncurry, one, bind_ok, first, core.result.Result.Insts.CoreOpsTry.branch, same, Bool.false_eq_true, ↓reduceIte, run, declared]

/-- `Questioned`, from the facts that `Asked` states and the three calls about a TCP sender. -/
theorem questioned_of {im : Start.Image} (asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g)
    (sizes : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
      validate.tcp.positive_sizes t = ok true ∧ validate.tcp.one_mss t = ok true ∧ validate.tcp.controller t = ok (.Ok ())) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Questioned s.roce_selective g := by
  intro s ms g mg
  have asks := asked s ms g mg
  unfold Questioned
  cases kind : g.kind with
  | Tcp t =>
    obtain ⟨sized, mss, control⟩ := sizes s ms g mg t kind
    simp only [Asked, kind] at asks
    obtain ⟨left, times, sent, whole, status, timer, _⟩ := asks
    exact ⟨sized, times, mss, whole, control, left, sent, status, timer⟩
  | _ => exact asks

/-- `Streamed`, from the check of all packets of each TCP flow. -/
theorem streamed_of {im : Start.Image} (each : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ t, g.kind = .Tcp t →
    validate.tcp.sequences (TcpProof.Bank.Model.iterator Packet) t g.next_emission (im.initial_packets.val.filter fun q => decide (q.flow = g.flow)) =
      ok (.Ok ())) : Streamed im :=
  fun s ms g mg t kind => ⟨_, _, _, _, TcpProof.Bank.Model.reads _, fun q mq flow => List.mem_filter.mpr ⟨mq, by simpa using flow⟩, each s ms g mg t kind⟩

/-- The transport of the sender of a flow. -/
def transportOf (im : Start.Image) (flow : event.FlowId) : Option validate.senders.GeneratorTransport :=
  (senderOf im flow).bind fun p => match (validate.senders.GeneratorTransport.of p.1.kind p.2.isSome).match with
    | .ok t => some t
    | _ => none

/-- `Typed`, with the transport of each flow. -/
theorem typed_of {im : Start.Image} (each : ∀ q ∈ im.initial_packets.val, image.PacketKind.is_timer_token q.kind = ok false →
    validate.senders.carries q.kind (transportOf im q.flow) = ok true ∧
    (∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow → ∃ staged t,
      validate.senders.GeneratorTransport.of g.kind staged = ok t ∧ transportOf im q.flow = some t) ∧
    ((transportOf im q.flow).isSome → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow)) : Typed im :=
  fun q mq plain => ⟨_, each q mq plain⟩

set_option hygiene false in
/-- The returns of `Questioned`, `Streamed`, `Typed`, `Swifts` and `Metered`, and that no control frame is in flight. The argument proves `Asked` for each sender. -/
macro "sender_premises" asked:term:max : command => `(
theorem questioned : ∀ s ∈ compiled.host_states.val, ∀ g ∈ s.generators.val, Questioned s.roce_selective g := by
  apply questioned_of $asked
  each []
  all_goals
    intro t kind
    first
      | (simp at kind; done)
      | (cases kind; refine ⟨by compute, by compute, by compute⟩)
theorem streamed : Streamed compiled := by
  apply streamed_of
  each []
  all_goals
    intro t kind
    first
      | (simp at kind; done)
      | (cases kind; compute [TcpProof.Bank.Model.iterator])
theorem typed : Typed compiled := by
  apply typed_of
  look [transportOf, senderOf, staged, validate.senders.GeneratorTransport.of, validate.senders.carries, image.PacketKind.is_timer_token, Bool.exists_bool]
theorem calm : ∀ q ∈ compiled.initial_packets.val, ∀ h, HostArm.kindOf q.kind ≠ .pfc h := by look [HostArm.kindOf]
theorem swifts : Swifts compiled := by unfold Swifts; look [SwitchArm.dated]
theorem metered : Metered compiled := by
  apply metered_of flows[0] packets[0]
  each [pfcOf]
  all_goals
    intro p which
    first
      | (simp at which; done)
      | (cases which
         each []
         all_goals
           refine ⟨_, rfl, _, rfl, ?_⟩
           refine ⟨?delay, rfl, rfl, ?time, ?run⟩
           case time => (compute; try rfl)
           case run => unfold quiet; compute [Small.eight, Array.index_usize, array_val, mul_wide, sub_wide]; done))

end DispatchProof.Accept
