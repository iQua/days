import Proof.Trim.Ingress
import Proof.Queue.Observation
import Proof.PacketStore.Residency

/-! The shipped switch adapter, including the sender test, last hop and
resident writeback. The lookup premises name only the source, outgoing
link, flow and payload touched by this one arrival. -/

namespace TrimProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueRole

abbrev Store := packet_store.PacketStore ResidentPacket

def choice : trim.TrimOutcome → QueueAdmissionAction
  | .Queued => .Enqueue
  | .Marked => .Mark
  | .High => .High
  | .Trimmed _ => .Trim
  | .Dropped => .Drop

def cut (r : ResidentPacket) (d : RoceDataHeader) (last : Bool) (size : U64) : ResidentPacket :=
  { r with
    before_trim := if r.transmitters != 0#u64 then UScalar.cast .U32 r.descriptor.size_bytes else r.before_trim
    descriptor := { r.descriptor with
      size_bytes := size
      kind := .RoceTrimmed (QueueRecord.cutHeader d last) } }

def write (packets : Store) (back : Option ResidentPacket → Store)
    (r : ResidentPacket) (d : RoceDataHeader) (last : Bool) : trim.TrimOutcome → Store
  | .Trimmed n => back (some (cut r d last n))
  | _ => packets

/-- A cut changes the kind and possibly the size. The saved descriptor
and the shortened resident are compatible in either observation order. -/
theorem cut_copies (r : ResidentPacket) (d : RoceDataHeader) (last : Bool) (size : U64)
    (kind : r.descriptor.kind = .RoceData d) (short : size ≤ r.descriptor.size_bytes) :
    let x := (cut r d last size).descriptor
    x.ecn_marked = r.descriptor.ecn_marked ∧
      QueueRecord.Copies r.descriptor x ∧ QueueRecord.Copies x r.descriptor := by
  have whole : r.descriptor =
      { id := r.descriptor.id, flow := r.descriptor.flow, size_bytes := r.descriptor.size_bytes,
        ecn_marked := r.descriptor.ecn_marked, kind := .RoceData d } := by rw [← kind]
  refine ⟨rfl, ?_, ?_⟩
  · conv => lhs; rw [whole]
    exact QueueRecord.Copies.later r.descriptor.id r.descriptor.flow
      r.descriptor.size_bytes size r.descriptor.ecn_marked r.descriptor.ecn_marked last d short
  · conv => rhs; rw [whole]
    exact QueueRecord.Copies.earlier r.descriptor.id r.descriptor.flow
      r.descriptor.size_bytes size r.descriptor.ecn_marked r.descriptor.ecn_marked last d short

/-- When the upstream link has not completed yet, its one pending
completion reports the data descriptor. A subsequent completion reports
the shortened descriptor. Neither loses a mark. -/
theorem upstream_completion (r : ResidentPacket) (d : RoceDataHeader) (last : Bool) (size : U64)
    (kind : r.descriptor.kind = .RoceData d) (live : r.transmitters ≠ 0#u64)
    (positive : 0 < r.descriptor.size_bytes.val) (fits : r.descriptor.size_bytes.val < 2 ^ 32) :
    let x := cut r d last size
    StoreProof.sent (some x) x.descriptor = r.descriptor ∧
      ∀ z, (StoreProof.finished x z).descriptor = x.descriptor ∧
        StoreProof.sent (some (StoreProof.finished x z)) x.descriptor = x.descriptor := by
  intro x
  have full : x.before_trim.val = r.descriptor.size_bytes.val := by
    simp only [x, cut, bne_iff_ne]
    rw [ite_eq_left live, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fits]
  have nz : x.before_trim ≠ 0#u32 := by
    intro zero
    rw [zero] at full
    simp only [show (0#u32).val = 0 by rfl] at full
    omega
  have wide : UScalar.cast .U64 x.before_trim = r.descriptor.size_bytes := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, full, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, fun z => ⟨rfl, StoreProof.sent_plain _ rfl _⟩⟩
  unfold StoreProof.sent
  change (if x.before_trim = 0#u32 then x.descriptor else
      { x.descriptor with size_bytes := UScalar.cast .U64 x.before_trim, kind := .RoceData d }) = r.descriptor
  rw [ite_eq_right nz, wide, ← kind]
  rfl

set_option maxHeartbeats 1600000 in
/-- The complete RoCE data branch, for a selective sender or an ordinary
pair. No source lookup is charged unless the ordinary policy rejects the
data, and a cut at a transit hop never sets the last-hop flag. -/
theorem roce_arrival (img : SimulationImage) (queue : SwitchQueueState) (e : Event)
    (pkt : PacketDescriptor) (bytes slot : U64) (packets : Store)
    (q : trim.TrimQueueState) (p : TrimSpec.Port) (d : RoceDataHeader) (flow : FlowDescriptor)
    (nd : NodeDescriptor) (host : HostState) (sender : Option roce_selective.RoceSelectiveSenderState)
    (link : LinkId) (ld : LinkDescriptor) (resident : ResidentPacket)
    (back : Option ResidentPacket → Store) (count : Usize)
    (side : Option SackPort) (mode : queue.pfc = withTrim side q) (kind : pkt.kind = .RoceData d)
    (found : scalar.image_flow img pkt.flow = ok (.Ok flow))
    (source : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice NodeDescriptor)
        img.nodes (UScalar.cast .Usize flow.source) = ok nd)
    (state : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice HostState)
        img.host_states (UScalar.cast .Usize nd.state_slot) = ok host)
    (lookup : scalar.selective.find_sender host.roce_selective flow.id = ok sender)
    (edge : queue.egress_link = some link)
    (destination : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice LinkDescriptor)
        img.links (UScalar.cast .Usize link) = ok ld)
    (store : packet_store.PacketStore.get_mut
        ResidentPacket.Insts.Days_executorPacket_storeResident ResidentPacket.Insts.CoreMarkerCopy
        packets pkt.id = ok (some resident, back))
    (present : resident.descriptor = pkt)
    (held : Holds q p) (adm : Admitted queue.drop_mark)
    (len : alloc.collections.vec_deque.VecDeque.len queue.queue = ok count)
    (length : (UScalar.cast .U64 count).val = p.data.length)
    (depth : bytes.val = TrimSpec.bytesOf p.data)
    (short : (UScalar.cast .U64 count).val + 1 ≤ QueueSpec.maxWord) (room : p.trimmed + 1 < 2 ^ 64) :
    let last := decide (ld.target = flow.target)
    let x := packetView pkt (.data sender.isSome)
    let pol := policyOf queue.drop_mark queue.queue_capacity_packets
    let u := QueueSpec.variate img.seed.val e.target.val slot.val e.payload.val
    ∃ out q', scalar.queue.trim img queue e pkt bytes slot packets =
        ok (.Ok (choice out), { queue with pfc := withTrim side q' }, write packets back resident d last out) ∧
      TrimSpec.arrive (configOf q.config) pol last u p x (markPoint queue.drop_mark) =
        some (after (configOf q.config) last p x out) ∧
      Holds q' (after (configOf q.config) last p x out).1 ∧ q'.config = q.config ∧
      (∀ n, out = .Trimmed n → n.val = min pkt.size_bytes.val q.config.size_bytes.val) := by
  obtain ⟨put, readTrim, writeTrim⟩ := trim_mut_eq side q
  intro last x pol u
  obtain ⟨a, out, q', decision, joined, spec, held', config, size⟩ :=
    data_arrival queue.drop_mark adm queue.queue_capacity_packets (UScalar.cast .U64 count)
      bytes img.seed slot pkt e q p sender.isSome last held (by rw [kind]; rfl) length depth short room
  refine ⟨out, q', ?_, spec, held', config, size⟩
  cases a <;> simp only [offer, QueueProof.toAqm, EcnProof.action, QueueProof.answer, reduceCtorEq,
    ite_false, ite_true] at decision joined <;>
    simp only [scalar.queue.trim, mode, readTrim, found, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      kind, image.PacketKind.is_data, ite_true, len, lift, decision, uncurry, source, state, lookup,
      core.option.Option.is_some, joined] <;>
    cases out <;> simp only [choice, write, cut, last, edge, destination, NodeId.Insts.CoreCmpPartialEqNodeId.eq,
      store, uncurry, bind_ok, writeTrim, trim.trimmed_header, QueueRecord.cutHeader, present] <;>
    split <;> simp [*]

end TrimProof
