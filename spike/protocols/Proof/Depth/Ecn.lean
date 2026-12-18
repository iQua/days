import Proof.Depth.Counter
import Proof.Ecn.Link

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.Semantics.Aqm
open LeanGuard.Days.LinkReplay (Queue Packets Monitor)
open private LeanGuard.Days.LinkReplay.admit from LeanGuard.Days.LinkReplay

/-- The two extracted descriptor records have the same fields in order.
    Their packet-kind field already shares a single extracted type. -/
def ecnPacket (p : ResidentPacket) : RustEcn.image.PacketDescriptor :=
  let d := p.descriptor
  ⟨d.id, d.flow, d.size_bytes, d.ecn_marked, d.kind⟩

/-- Compose derivation, the extracted ECN decision at the replay's slot
    zero and a FIFO rescan. The replay monitor allows admission testing.
    The non-drop counter check is the inline checked addition. -/
theorem ecn_fifo_refines (store : Store) (packets : Packets) (q : Queue)
    (xs : List Entry) (seed node total : U64) (line hop time rate : Nat) (m : Option Monitor)
    (policy : RustEcn.model.EcnRampPolicy) (r : ResidentPacket) (p : Packet)
    (waiting : q.waiting = positions xs) (fifo : q.scheduler = .fifo)
    (aligned : Aligned store packets xs)
    (prior : run (ids xs) store node 0#u64 = ok (.Ok total))
    (arrival : fetch store r.descriptor.id = ok (some r))
    (known : packets[r.descriptor.id.val]? = some p)
    (kind : p.kind = EcnProof.kindName r.descriptor.kind)
    (size : p.bytes = r.descriptor.size_bytes.val) (payload : p.payload = r.descriptor.id.val)
    (gate : m.any (fun x => x.xoff > 0 && x.occupancy + p.bytes > x.capacity) = false)
    (valid : (EcnProof.cfg policy).wellFormed) (ramp : q.ramp = some (EcnProof.cfg policy)) :
    depth packets xs 0 = .ok total.val ∧
    ∃ a next, RustEcn.scalar.ecn_ramp_action policy total (ecnPacket r)
        seed node 0#u64 r.descriptor.id = ok (EcnProof.admission a) ∧
      LeanGuard.Days.LinkReplay.admit packets q p seed.val line node.val hop time rate total.val m =
        .ok (next, a) ∧
      if a = .drop then next = q else
        let ys := xs ++ [(r.descriptor.id, hop)]
        next.waiting = positions ys ∧
        ∃ n, U64.checked_add total r.descriptor.size_bytes = some n ∧
          n.val = total.val + p.bytes ∧ run (ids ys) store node 0#u64 = ok (.Ok n) ∧
          depth packets ys 0 = .ok n.val := by
  refine ⟨(fold_iff store packets node 0#u64 total xs aligned).mp prior, ?_⟩
  obtain ⟨a, decision, replay⟩ :=
    EcnProof.link_replay_refines policy (ecnPacket r) seed node total packets q p
      line hop time rate m gate valid ramp kind size payload
  by_cases drop : a = .drop
  · subst a
    exact ⟨.drop, q, decision, replay, rfl⟩
  have accepted : LeanGuard.Days.LinkReplay.admit packets q p seed.val line node.val hop
      time rate total.val m = .ok ({q with waiting := q.waiting ++ [(p.payload, hop)]}, a) := by
    rw [replay]
    cases a <;> simp [EcnProof.finish, fifo] at drop ⊢ <;> rfl
  have fits : total.val + r.descriptor.size_bytes.val ≤ U64.max := by
    by_contra bad
    have over : queueByteSumRepresentable total.val p.bytes = false := by
      rw [size]
      rw [U64.max_eq] at bad
      simp [queueByteSumRepresentable, maxQueueBytes, bad]
    have reject : LeanGuard.Days.LinkReplay.admit packets q p seed.val line node.val hop
        time rate total.val m = .ok (q, .drop) := by
      simp only [LeanGuard.Days.LinkReplay.admit, gate, ramp, rampDecision,
        over, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      rfl
    rw [reject, Except.ok.injEq] at accepted
    exact drop (congrArg Prod.snd accepted.symm)
  refine ⟨a, _, decision, accepted, ?_⟩
  rw [ite_eq_right drop]
  have more : Aligned store packets (xs ++ [(r.descriptor.id, hop)]) := by
    simp only [Aligned, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true]
    exact ⟨aligned, some r, arrival, by simp [known, size]⟩
  have update := admission store packets node total r.descriptor.id r.descriptor.size_bytes hop
    xs [] p known size more (by simpa using prior)
  have spec := U64.checked_add_bv_spec total r.descriptor.size_bytes
  refine ⟨by simp [positions, waiting, payload], ?_⟩
  cases add : U64.checked_add total r.descriptor.size_bytes with
  | none => rw [add] at spec; omega
  | some n =>
    dsimp only at update
    rw [add] at update
    exact ⟨n, rfl, update.1, update.2, (fold_iff store packets node 0#u64 n _ more).mp update.2⟩

end DepthProof
