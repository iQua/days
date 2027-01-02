import Proof.Pfc.ForecastPrefix
import Proof.Pfc.ForecastRegistry
import Proof.Pfc.ThresholdDelivery

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- Image acceptance supplies the logical controller and peer and
the physical reverse link taken by the shipped delivery routine. -/
theorem routed {L S P D C : Type} {links : LinkRead L} {sites : SiteRead S}
    {ports : PortRead P} {l : L} {s : S} {u : LinkId → P} {controllers : Insert D (LinkId × NodeId)}
    {lanes : Insert C Usize} {before after : D} {unused used : C}
    {owner : NodeId} {m : PfcIngressState} {channels : Slice RemoteChannel}
    {xs : List Ingress} {parent : Event} {request : Threshold.Request}
    (hw : Hardware links sites ports l s u)
    (run : Installed links sites ports controllers lanes l s u channels before unused xs after used)
    (here : (owner, m) ∈ xs) (source : parent.target = owner)
    (channel : request.channel = m.control_channel_index.val) :
    ∃ controlled c reverse, hw.descriptors.val[m.controlled_link.val]? = some controlled ∧
      channels.val[request.channel]? = some c ∧ hw.descriptors.val[c.link.val]? = some reverse ∧
      Threshold.Routed channels parent request ⟨TimeProof.link reverse, controlled.source.val⟩ := by
  induction run with
  | nil => contradiction
  | cons accepted _ ih =>
    rcases List.mem_cons.mp here with same | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨_, forward, _, _, _, c, back, lane, reverse, duration, timing, connection⟩ :=
        lane_accepted hw accepted
      rw [← channel] at lane
      obtain ⟨_, _, _, id, starts, stops, kind, _⟩ := of_decide_eq_true connection
      refine ⟨_, c, back, forward, lane, reverse,
        ⟨c, back, lane, ?_, ?_, stops, (UScalar.eq_equiv _ _).mpr id, rfl, ?_⟩⟩
      · cases event : c.event_kind <;>
          simp [reverseChannel, TimeProof.serviceChannel, event] at kind ⊢
      · rw [source]
        exact (UScalar.eq_equiv _ _).mpr starts
      · rw [duration]
        exact timing
    · exact ih later

/-- Payloads in the live store either came from the initial packet
table, or from successful ordinary allocations. Locally generated
switch payloads use the origin slots of earlier children. -/
def Provenance (initial : List PacketDescriptor) (owner : NodeId) (nodes next : U64)
    (i : Nat) (store : Threshold.Inventory) : Prop :=
  ∀ id, (store id).isSome →
    (∃ d ∈ initial, d.id.val = id) ∨
    ∃ source seq payload, source.val < nodes.val ∧
      PayloadId.from_node_sequence source nodes seq = ok (some payload) ∧ payload.val = id ∧
      (source = owner → ∃ j, j < i ∧ seq.val = next.val + j)

def bucket (initial : List PacketDescriptor) (owner nodes : Nat) : List Nat :=
  (initial.filter fun d => d.id.val % nodes == owner).map fun d => d.id.val / nodes

private theorem absent {initial : List PacketDescriptor} {owner : NodeId} {nodes next : U64}
    {i : Nat} {store : Threshold.Inventory} {owned : Slice U64}
    (existing : Provenance initial owner nodes next i store)
    (read : owned.val.map UScalar.val = bucket initial owner.val nodes.val)
    {id : PayloadId} {seq : U64} (index : seq.val = next.val + i)
    (source : id.val % nodes.val = owner.val) (decoded : id.val / nodes.val = seq.val)
    (outside : ∀ old ∈ owned.val, old.val ≠ seq.val) :
    (store id.val).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro held
  rcases existing _ held with imported | made
  · obtain ⟨d, member, same⟩ := imported
    have found : seq.val ∈ owned.val.map UScalar.val := by
      rw [read]
      exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, by simp [same, source]⟩, by
        rw [same, decoded]⟩
    obtain ⟨old, atSlot, eq⟩ := List.mem_map.mp found
    exact outside old atSlot eq
  · obtain ⟨s, k, v, valid, slot, value, prior⟩ := made
    obtain ⟨producer, position⟩ := EventProof.cursor_refines s nodes k v slot valid
    rw [value, source] at producer
    rw [value, decoded] at position
    obtain ⟨j, earlier, used⟩ := prior ((UScalar.eq_equiv _ _).mpr producer.symm)
    omega

/-- Instantiate the switch delivery precondition at a real origin
slot. Ordinary service and timer costs, elapsed time and the count of
earlier non-control events come from the execution prefix. The PFC
contributions follow from actual threshold requests, including this one.
The roster and history supply no payload or clock capacity verdict. -/
theorem Pass.can_issue {signals past : Signals} {a z : Origins} {b w : Charges} {xs : List Ingress}
    (pass : Pass signals a b xs z w) (valid : Healthy xs)
    {channels : Slice RemoteChannel} {charges : Slice ControlWork} {events : Slice Event}
    {stop service timers : U64} {base : Nat}
    (aligned : channels.val.length = charges.val.length)
    (slots : ∀ i, i < channels.val.length → charges.val[i]? = some (w i))
    (ordered : Chronological events.val)
    (clock : time channels charges events stop service timers = ok (.Ok ()))
    (start : base ≤ stop.val ∨ ∃ e ∈ events.val, base ≤ e.key.time_ns.val)
    {node : NodeDescriptor} {nodes next : U64} {maximum : Option U64}
    {owned : Slice U64} {transmissions emissions : U128}
    (cursor : origin node nodes next maximum owned (transmissions, emissions) (z node.id.val) =
      ok (.Ok ()))
    (switch : node.kind = .Switch) (nodeId : node.id.val < nodes.val)
    {parent : Event} {request : Threshold.Request} {port : Threshold.Lane}
    (target : parent.target = node.id)
    (route : Threshold.Routed channels parent request port)
    {m : PfcIngressState} (reverse : request.channel = m.control_channel_index.val)
    (extra : Prefix xs past signals (node.id, m))
    (elapsed : parent.key.time_ns.val ≤ base + service.val + spent past xs 0 channels.val + timers.val)
    {i : Nat}
    (prior : i ≤ 3 * transmissions.val + emissions.val + onIndex byNode past node.id.val xs)
    {initial : List PacketDescriptor} {store : Threshold.Inventory}
    (read : owned.val.map UScalar.val = bucket initial node.id.val nodes.val)
    (existing : Provenance initial node.id nodes next i store) :
    (Threshold.deliver request port parent.target.val nodes.val parent.key.time_ns.val (next.val + i)).canIssue
      (fun id => (store id).isSome) := by
  have capacity := pass.time_capacity valid aligned slots ordered clock start
  obtain ⟨c, back, location, _, _, _, _, descriptor, timing⟩ := route.route
  rw [reverse] at location
  have delay := extra.elapsed channels.val c location
  have duration : c.min_delay_ns.val = DaysExecutor.linkDelayNs port.reverse 64 := by
    have h := TimeProof.delay_ns_refines back 64#u64
    simp only [TimeProof.Refines, timing, show (64#u64).val = 64 from rfl] at h
    split_ifs at h <;> simp at h
    exact descriptor ▸ h
  have gain : onIndex byNode past node.id.val xs < onIndex byNode signals node.id.val xs :=
    extra.grows byNode
  obtain ⟨fits, seq, id, index, _, source, decoded, outside⟩ :=
    pass.switch_capacity valid cursor switch nodeId (by omega) i (by omega)
  have fresh := absent existing read index source decoded outside
  have identity : node.id.val + nodes.val * (next.val + i) = id.val := by
    rw [← index, ← decoded, ← source, Nat.mod_add_div]
  rw [target]
  change next.val + i + 1 ≤ maxWord ∧ node.id.val + nodes.val * (next.val + i) ≤ maxWord ∧
    (store (node.id.val + nodes.val * (next.val + i))).isSome = false ∧
    parent.key.time_ns.val + DaysExecutor.linkDelayNs port.reverse 64 ≤ maxWord
  rw [identity, ← duration, maxWord]
  have range : id.val < 2^64 := by scalar_tac
  exact ⟨by omega, by omega, fresh, by omega⟩

end PfcControl.Validated.Forecast
