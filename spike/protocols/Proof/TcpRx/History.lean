import Proof.TcpRx.Step

namespace TcpRxProof

open Aeneas Aeneas.Std Result
open RustTcpRx.image RustTcpRx.scalar
open private Receiver Receiver.mk Receiver.frontier Receiver.ranges LeanGuard.Days.TcpWitness.insert
  from LeanGuard.Days.TcpWitness

private def received (r : Receiver) (i : Nat) : Prop :=
  Seen (Receiver.frontier r) (Receiver.ranges r).toList i

/-- Every byte of this transmitted segment has the same delivery status. -/
private def Whole (r : Receiver) (x : TcpReceiveRange) : Prop :=
  ∀ i j, (x.start.val ≤ i ∧ i < x.end.val) → (x.start.val ≤ j ∧ j < x.end.val) →
    received r i → received r j

private theorem preceding_hole {r : Receiver} {z : Span} (hr : Canonical r)
    (hz : z ∈ (Receiver.ranges r).toList) : ¬ received r (z.1 - 1) := by
  have hc := hr.1 z hz
  rintro (h | ⟨y, hy, h₁, h₂⟩)
  · omega
  · have := runs_gap hr hy hz (by omega)
    omega

private theorem whole_domain {r : Receiver} {x : TcpReceiveRange}
    (hr : Canonical r) (hw : Whole r x) (hnew : Receiver.frontier r < x.end.val) :
    Receiver.frontier r ≤ x.start.val ∧
    ∀ z ∈ (Receiver.ranges r).toList, x.start.val < z.1 → x.end.val ≤ z.1 := by
  constructor
  · by_contra! hlt
    have he := hw x.start.val (Receiver.frontier r) ⟨le_rfl, by omega⟩
      ⟨hlt.le, hnew⟩ (.inl hlt)
    have := covers_floor hr (he.resolve_left (Nat.lt_irrefl _))
    omega
  · intro z hz hlt
    by_contra! hend
    have hc := hr.1 z hz
    exact preceding_hole hr hz (hw z.1 (z.1 - 1) ⟨hlt.le, hend⟩ ⟨by omega, by omega⟩
      (.inr ⟨z, hz, le_rfl, hc.2⟩))

private theorem whole_add {r : Receiver} {x : TcpReceiveRange}
    (hr : Canonical r) (hw : Whole r x) (hx : x.start.val < x.end.val) :
    Accounts (LeanGuard.Days.TcpWitness.insert r x.start.val x.end.val)
      (Receiver.frontier r) (Receiver.ranges r) x.start.val x.end.val := by
  by_cases h : x.end.val ≤ Receiver.frontier r
  · rw [witness_ignore _ _ _ h]
    refine ⟨hr, ?_⟩
    intro i
    exact ⟨Or.inl, fun hseen => hseen.elim id (fun hi => .inl (hi.2.trans_le h))⟩
  · obtain ⟨ha, hs⟩ := whole_domain hr hw (by omega)
    exact witness_normalizes r _ _ hr ha hx hs

private theorem whole_preserved {r r' : Receiver} {x y : TcpReceiveRange}
    (hw : Whole r y)
    (h : Accounts r' (Receiver.frontier r) (Receiver.ranges r) x.start.val x.end.val)
    (hd : x = y ∨ x.end.val ≤ y.start.val ∨ y.end.val ≤ x.start.val) :
    Whole r' y := by
  intro i j hi hj hs
  apply (h.2 j).mpr
  rcases (h.2 i).mp hs with hseen | hnew
  · exact .inl (hw i j hi hj hseen)
  · rcases hd with rfl | hd | hd
    · exact .inr hj
    · omega
    · omega

private theorem history_aux (s : TcpReceiverState) (r : Receiver) (xs : List TcpReceiveRange)
    (h64 : U64.max ≤ Usize.max)
    (hf : s.next_expected_sequence.val = Receiver.frontier r)
    (hx : s.out_of_order.val.map span = (Receiver.ranges r).toList)
    (hr : Canonical r) (hw : ∀ x ∈ xs, Whole r x)
    (hp : ∀ x ∈ xs, x.start.val < x.end.val)
    (hd : xs.Pairwise (fun x y => x = y ∨ x.end.val ≤ y.start.val ∨ y.end.val ≤ x.start.val)) :
    let r' := xs.foldl (fun t x => LeanGuard.Days.TcpWitness.insert t x.start.val x.end.val) r
    ∃ out, xs.foldlM (fun t x => tcp_receive_range t x.start x.end) s = ok out ∧
      out.flow = s.flow ∧ out.ack_size_bytes = s.ack_size_bytes ∧
      out.next_expected_sequence.val = Receiver.frontier r' ∧
      out.out_of_order.val.map span = (Receiver.ranges r').toList ∧ Canonical r' ∧
      ∀ i, received r' i ↔ received r i ∨ Covers (xs.map span) i := by
  induction xs generalizing s r with
  | nil =>
    refine ⟨s, rfl, rfl, rfl, hf, hx, hr, ?_⟩
    simp [Covers]
  | cons x xs ih =>
    obtain ⟨hwx, hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hpx, hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hdx, hd⟩ := List.pairwise_cons.mp hd
    have hspace := canonical_space s h64 (by rw [hf, hx]; exact hr)
    obtain ⟨mid, em, mf, ma, ef, ex, _⟩ := receive_range_refines s r x.start x.end hf hx
      (fun hn => by
        obtain ⟨ha, hs⟩ := whole_domain hr hwx hn
        exact ⟨hr, ha, hpx, hs, hspace⟩)
    have hstep := whole_add hr hwx hpx
    obtain ⟨out, eo, ofl, oa, ofr, ox, oruns, oc⟩ := ih mid _ ef ex hstep.1
      (fun y hy => whole_preserved (hw y hy) hstep (hdx y hy)) hp hd
    refine ⟨out, ?_, ofl.trans mf, oa.trans ma, ofr, ox, oruns, ?_⟩
    · rw [List.foldlM_cons, em]
      simpa using eo
    · intro i
      rw [List.foldl_cons, oc]
      simp only [received, hstep.2, List.map_cons, covers_cons, span, or_assoc]

/-- Arbitrary reordering, loss, and exact retransmissions of disjoint,
    positive-length segments. From an empty receiver these conditions alone
    imply the one-step domain at every prefix on a 64-bit target. -/
theorem receive_history_refines (s : TcpReceiverState) (xs : List TcpReceiveRange)
    (h64 : U64.max ≤ Usize.max) (hf : s.next_expected_sequence.val = 0)
    (hx : s.out_of_order.val = [])
    (hp : ∀ x ∈ xs, x.start.val < x.end.val)
    (hd : xs.Pairwise (fun x y => x = y ∨ x.end.val ≤ y.start.val ∨ y.end.val ≤ x.start.val)) :
    let r := xs.foldl (fun t x => LeanGuard.Days.TcpWitness.insert t x.start.val x.end.val)
      (Receiver.mk 0 ∅)
    ∃ out, xs.foldlM (fun t x => tcp_receive_range t x.start x.end) s = ok out ∧
      out.flow = s.flow ∧ out.ack_size_bytes = s.ack_size_bytes ∧
      out.next_expected_sequence.val = Receiver.frontier r ∧
      out.out_of_order.val.map span = (Receiver.ranges r).toList ∧ Canonical r ∧
      ∀ i, Seen out.next_expected_sequence.val (out.out_of_order.val.map span) i ↔
        Covers (xs.map span) i := by
  have init : Canonical (Receiver.mk 0 ∅) := by
    change Runs 1 []
    simp [Runs]
  have empty : ∀ i, ¬received (Receiver.mk 0 ∅) i := by
    intro i
    change ¬ Seen 0 [] i
    simp [Seen, Covers]
  obtain ⟨out, eo, flow, ack, front, ranges, hr, hc⟩ := history_aux s (Receiver.mk 0 ∅) xs
    h64 hf (by rw [hx]; rfl) init (fun _ _ i _ _ _ hi => (empty i hi).elim) hp hd
  refine ⟨out, eo, flow, ack, front, ranges, hr, ?_⟩
  intro i
  rw [front, ranges]
  simpa only [empty, false_or] using! hc i

end TcpRxProof
