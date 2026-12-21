import Proof.Dcqcn.HostBudget
import Proof.Dcqcn.R2

/-! From the validator's image to a fresh payload ID at a particular
receiver. Other flows can run before and after this generator. Only the
frame property at this flow's slot is needed. -/

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open RateBounds (attempts maximum sends window)

/-- Every distinct data arrival can issue a CNP. The delivery premises
are inclusion and uniqueness of payload IDs, with drops allowed. The
unrelated uses of this host's sequence space must fit their own budget. -/
theorem reserved {initial ps : Table} {scheduled live : Membership}
    {g : FlowGeneratorState} {d : DcqcnGenerator} {stop generated : U64}
    {s : SourceSpec.Rate.Sender} {k : ℕ}
    {zeroData zeroFeedback data0 feedback0 a b x y xs : Counts}
    {rs : Receivers} {before after allocations : U64}
    {node : NodeId} {nodes start consumed seq : U64} {owned : Slice (U64 × PayloadId)}
    {seen sent : List PayloadId} {used : ℕ} {current : PacketDescriptor}
    (image : inventory.executable_resident_packets member member (append initial) initial
      scheduled live [] = ok ps.val)
    (dense : ∀ p ∈ ps.val, p.flow.val ≤ Usize.max)
    (empty : ∀ i, units zeroData i = 0 ∧ units zeroFeedback i = 0)
    (counts : inventory.resident_counts read ps.len ps zeroData zeroFeedback =
      ok (.Ok (), data0, feedback0))
    (earlier : units a g.flow.val = units data0 g.flow.val)
    (admitted : Admitted g d stop) (size : 0 < d.rate.packet_size_bytes.val)
    (moves : Paced (pace d.rate) d.controller.config.maximum_rate_bps.val
      (SourceProof.sender g d.rate) k s) (ticks : k ≤ window g (maximum d) stop)
    (generate : attempts g d stop = ok (.Ok (some generated)))
    (charge : inventory.replies g.flow generated a b = ok (.Ok (), x, y))
    (later : xs.val[g.flow.val]? = x.val[g.flow.val]?)
    (width : ∀ r ∈ rs.val, r.flow.val ≤ Usize.max)
    (receiver : g.flow.val ∈ flows rs.val)
    (host : inventory.cnp_allocations before rs xs = ok (some after))
    (remaining : after.val ≤ allocations.val)
    (valid : node.val < nodes.val)
    (reserve : pfc.reserve.payload node nodes start consumed allocations owned = ok (.Ok ()))
    (prior : Prefix node nodes start seen used seq)
    (elsewhere : used ≤ allocations.val - units xs g.flow.val)
    (emissions : sent.length = s.packets - g.packets_emitted.val)
    (origin : current.id :: seen ⊆ ids (residents initial scheduled live) g.flow.val true ++ sent)
    (unique : (current.id :: seen).Nodup) :
    ∃ id next, scalar.allocate_payload_id node nodes seq = ok (some id) ∧
      U64.checked_add seq 1#u64 = some next ∧ next.val = seq.val + 1 ∧
      id.val % nodes.val = node.val ∧ id.val / nodes.val = seq.val ∧
      ∀ old ∈ owned.val, old.1.val ≠ seq.val := by
  have key : g.flow.val ≤ Usize.max := by
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp receiver
    rw [← eq]
    exact width r mem
  obtain ⟨resident, _, total, _, cell, -, paid, -, hd, -⟩ := replies key charge
  have currentCell := later.trans paid
  obtain ⟨others, sum, other⟩ := host_slot width host receiver currentCell remaining
  have room : used ≤ others.val := by simpa [other, units, currentCell] using elsewhere
  have scanned := Result.ok.injEq.mp ((image_scan initial scheduled live).symm.trans image)
  have count := earlier.trans (resident_counts ps _ _ _ _ dense empty counts g.flow.val).1
  simp only [units, cell, Option.getD_some, cut, List.length_map] at count
  rw [scanned] at origin
  exact reserved_payload valid hd sum reserve prior room count.symm
    (emissions.trans_le (sends admitted size moves ticks generate)) origin unique

end DcqcnProof.Scan
