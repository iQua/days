import Proof.Dcqcn.Defs
import Proof.Source.Admit
import Proof.Pfc.ForecastContribution
import Proof.Pfc.ValidatedPayload
import Proof.Queue.TailDrop

/-! Late notifications at a cut. The reverse-route frame bound needs
markability. The receiver's payload count uses *all* outstanding data.
The immutable flow-index lookups are the caller's inventory, as in the
PFC forecast. See ASSUMPTIONS for their reviewed wiring. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open DcqcnHostSpec (DataBudget)
open PfcControl.Validated (host_fresh payload_valid)
open PfcControl.Validated.Forecast (packet_add)

/-- The egress opportunities of a resident packet. The route cursor is
first_selection, since a queue it has already entered cannot mark it
again. A policy lookup lists the queues belonging to that switch egress. -/
structure Inventory where
  resident : List PacketDescriptor
  first : PayloadId → ℕ
  queues : LinkId → List model.DropMarkPolicy

def mayMark : model.DropMarkPolicy → Bool
  | .TailDrop => false
  | .EcnRamp _ => true

def Inventory.live (i : Inventory) (f : FlowDescriptor) : Bool :=
  i.resident.any fun p => p.flow == f.id && SourceProof.isData p.kind &&
    (p.ecn_marked || (f.route.val.drop (i.first p.id)).any fun link => (i.queues link).any mayMark)

/-- CE can be present at the cut or acquired by an actual decision at
a remaining egress. The latter uses the extracted switch queue action. -/
def Marked (i : Inventory) (f : FlowDescriptor) (p : PacketDescriptor) : Prop :=
  p.ecn_marked ∨ ∃ link ∈ f.route.val.drop (i.first p.id), ∃ policy ∈ i.queues link,
    ∃ cap waiting depth seed event slot,
      scalar.queue.decide policy cap waiting depth p seed event slot = ok (.Ok .Mark)

theorem live_of_marked {i : Inventory} {f : FlowDescriptor} {p : PacketDescriptor}
    (member : p ∈ i.resident) (flow : p.flow = f.id) (data : p.kind = .Data)
    (ce : Marked i f p) : i.live f = true := by
  apply List.any_eq_true.mpr
  refine ⟨p, member, Bool.and_eq_true_iff.mpr ⟨by simp [flow, data, SourceProof.isData], ?_⟩⟩
  rcases ce with h | ⟨link, path, policy, queue, cap, waiting, depth, seed, e, slot, action⟩
  · simp [h]
  apply Bool.or_eq_true_iff.mpr
  refine Or.inr (List.any_eq_true.mpr ⟨link, path, List.any_eq_true.mpr ⟨policy, queue, ?_⟩⟩)
  cases policy
  · rw [scalar.queue.decide, TailDropProof.taildrop_action_refines] at action
    split_ifs at action <;> simp at action
  · rfl

/-- Even with zero new attempts the shipped frame forecast reserves
a full CNP on the reverse path for resident data that can arrive marked. -/
theorem resident_reply {T : Type} (ops : validate.pfc.forecast.Transport T) (t : T)
    {i : Inventory} {f : FlowDescriptor} {p : PacketDescriptor}
    {g : FlowGeneratorState} {d : DcqcnGenerator}
    (kind : g.kind = .Dcqcn d) (owner : g.flow = f.id)
    (lookup : ops.can_mark t g.flow = ok (i.live f))
    (member : p ∈ i.resident) (flow : p.flow = f.id) (data : p.kind = .Data)
    (ce : Marked i f p) :
    validate.pfc.forecast.sizes ops t f g 0#u64 = ok (0#u64, d.cnp_size_bytes) ∧
      validate.packet_route f (.DcqcnCnp ⟨p.id⟩) = ok (alloc.vec.Vec.deref f.reverse_route) := by
  rw [owner, live_of_marked member flow data ce] at lookup
  exact ⟨by simp [validate.pfc.forecast.sizes, kind, lookup], rfl⟩

/-- The two additions in future_work. The second one adds the entire
data count, including residents, to the feedback already in flight. -/
theorem future_replies {resident generated data feedback reply : U64}
    (hd : validate.add_packet_count resident generated = ok (.Ok (), data))
    (hr : validate.add_packet_count feedback data = ok (.Ok (), reply)) :
    reply.val = feedback.val + (DataBudget.mk resident.val generated.val).capacity := by
  rw [packet_add hr, packet_add hd]
  rfl

/-- A prefix at the receiver, indexed by arrivals of this flow and
sequence slots used by other traffic. Each notification is a successful
call of the extracted host step. The packet inventory and chronology are
unrestricted. -/
inductive Prefix (node : NodeId) (nodes : U64) (start : U64) : List PayloadId → ℕ → U64 → Prop
  | nil : Prefix node nodes start [] 0 start
  | other {seen : List PayloadId} {used : ℕ} {seq seq' : U64} (prev : Prefix node nodes start seen used seq)
      (charge : ℕ) (step : seq'.val = seq.val + charge) :
      Prefix node nodes start seen (used + charge) seq'
  | data {seen : List PayloadId} {used : ℕ} {seq seq' : U64} (prev : Prefix node nodes start seen used seq)
      (parent : Event) (pkt : PacketDescriptor) (plain : pkt.kind = .Data)
      (r r' : DcqcnReceiverState) (received sourced received' sourced' : U64)
      (busy : Option PayloadId) (pending pending' : Bool) (out : Option (PacketDescriptor × Bool))
      (step : scalar.dcqcn.notify node nodes parent pkt r received seq sourced busy pending =
        ok (.Ok out, r', received', seq', sourced', pending')) :
      Prefix node nodes start (pkt.id :: seen) used seq'

theorem Prefix.bounds {node : NodeId} {nodes start seq : U64} {seen : List PayloadId} {used : ℕ}
    (h : Prefix node nodes start seen used seq) :
    start.val ≤ seq.val ∧ seq.val ≤ start.val + used + seen.length := by
  induction h with
  | nil => simp
  | other => omega
  | @data seen used seq seq' prev parent pkt plain r r' received sourced received' sourced'
      busy pending pending' out step ih =>
    obtain ⟨res, post, rc, cursor, src, wake, run, ok⟩ :=
      notify_refines node nodes parent pkt r received seq sourced busy pending plain
    rw [step] at run
    simp only [Result.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    obtain ⟨-, -, -, counts, -⟩ := ok
    have delta := congrArg DcqcnHostSpec.Counters.sequence counts
    simp only [DcqcnHostSpec.Counters.arrive] at delta
    simp only [List.length_cons]
    split at delta <;> omega

/-- Immediately before each possible notification, the next sequence
slot can advance and the actual allocation is fresh. This includes a
frozen source with only resident data. Each arrival is charged to a
distinct payload in the cut or the subsequent sends. The checked
addition is the receiver's contribution to the host allocation sum. -/
theorem reserved_payload {node : NodeId} {nodes start consumed allocations : U64}
    {resident generated data others seq : U64} {owned : Slice (U64 × PayloadId)}
    {seen : List PayloadId} {used : ℕ} (valid : node.val < nodes.val)
    (hd : validate.add_packet_count resident generated = ok (.Ok (), data))
    (sum : U64.checked_add others data = some allocations)
    (admitRun : validate.pfc.reserve.payload node nodes start consumed allocations owned = ok (.Ok ()))
    (prior : Prefix node nodes start seen used seq) (elsewhere : used ≤ others.val)
    {current : PacketDescriptor} {atCut sent : List PayloadId}
    (count : atCut.length = resident.val) (bound : sent.length ≤ generated.val)
    (origin : current.id :: seen ⊆ atCut ++ sent)
    (unique : (current.id :: seen).Nodup) :
    ∃ id next, allocate_payload_id node nodes seq = ok (some id) ∧
      U64.checked_add seq 1#u64 = some next ∧ next.val = seq.val + 1 ∧
      id.val % nodes.val = node.val ∧ id.val / nodes.val = seq.val ∧
      ∀ old ∈ owned.val, old.1.val ≠ seq.val := by
  obtain ⟨lower, upper⟩ := prior.bounds
  have added := U64.checked_add_bv_spec others data
  rw [sum] at added
  have total := added.2.1
  rw [packet_add hd] at total
  have arrival := unique.length_le_of_subset origin
  rw [List.length_cons, List.length_append, count] at arrival
  have inside : seq.val - start.val < allocations.val := by omega
  obtain ⟨cursor, id, index, alloc, owner, slot, fresh⟩ := host_fresh admitRun valid _ inside
  have eq : cursor = seq := UScalar.eq_of_val_eq (by omega)
  subst cursor
  have room := ((payload_valid admitRun).2 _ inside).1
  have inc := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl, U64.max_eq] at inc
  cases e : U64.checked_add seq 1#u64 <;> rw [e] at inc
  · simp only at inc
    omega
  · exact ⟨id, _, alloc, rfl, inc.2.1, owner, slot, fresh⟩

end DcqcnProof
