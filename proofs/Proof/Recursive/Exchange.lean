import Proof.Recursive.Layout
import Proof.Collective.DependencySpec
import Proof.Collective.Expand

/-! Lower the independent edge model into the common stage specification.
The emitted intervals lie in the bit-reversed buffer. Rank, length and byte
position are computed entirely by the extracted word operations. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (recursivePosition)
open RecursiveProof (depth_bound shift_one shr_val shr_val64 offset_eq widen)

variable {p : Profile} {e : Edge} {k r j : U32} {S : U64}

def stage (p : Profile) (e : Edge) : CollectiveSpec.Stage :=
  ⟨recursivePosition e, e.target p, (e.chunk p).1, (e.chunk p).2,
    match e.waits p with
    | none => .entry
    | some (a,b) => .previous (recursivePosition a) (recursivePosition b) (b.chunk p).2⟩

theorem position_refines (e : Edge) (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ pos, scenario.compile.recursive.position e.gather r j = ok pos ∧
      PosIs pos (recursivePosition e) := by
  cases g : e.gather <;>
    simp [scenario.compile.recursive.position, PosIs, recursivePosition, g, hr, hj, phaseOf]

theorem key_refines (stamp : Stamp) (e : Edge) (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ key, scenario.compile.recursive.key stamp e.gather r j = ok key ∧
      KeyIs stamp key (recursivePosition e) := by
  obtain ⟨pos, eq, spec⟩ := position_refines e hr hj
  exact ⟨_, by simp only [scenario.compile.recursive.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, eq, bind_ok], pos, rfl, spec⟩

/-- Reverse the stride order only in the gather. Both subtractions and
the increment preceding the length shift are in range. -/
theorem exchange_refines (hf : p.fits = true) (he : e ∈ edges p)
    (hk : k.val = p.depth) (ht : S.val = p.total)
    (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ peer bytes, scenario.compile.recursive.exchange k S e.gather r j = ok (peer, bytes) ∧
      peer.val = e.target p ∧ bytes.val = (e.chunk p).2 := by
  obtain ⟨_, _, lo, hi⟩ := mem_edges.mp he
  have depth : ∃ d, (if e.gather then k - j else j - 1#u32) = ok d ∧ d.val = e.depth p := by
    unfold Edge.depth
    split
    · obtain ⟨d, eq, val, _⟩ := success (U32.sub_spec (x := k) (y := j) (by scalar_tac))
      exact ⟨d, eq, by rw [val, hk, hj]⟩
    · obtain ⟨d, eq, val, _⟩ := success (U32.sub_spec (x := j) (y := 1#u32) (by scalar_tac))
      exact ⟨d, eq, by rw [val, hj]; rfl⟩
  obtain ⟨d, sub, hd⟩ := depth
  have lt := depth_lt he
  have bound := depth_bound hf
  obtain ⟨scale, sh, hs⟩ := shift_one d (by omega)
  obtain ⟨d1, add, hd1⟩ := success (U32.add_spec (x := d) (y := 1#u32) (by scalar_tac))
  have next : d1.val = e.depth p + 1 := by rw [hd1, hd]; rfl
  obtain ⟨bytes, len, hb⟩ := shr_val64 S d1 (by omega)
  refine ⟨r ^^^ scale, bytes, ?_, ?_, ?_⟩
  · simp only [scenario.compile.recursive.exchange, sub, sh, lift, add, len, bind_ok]
  · rw [UScalar.val_xor, hs, hr, hd, Edge.target, peer_xor]
  · rw [hb, next, ht, chunk_bytes_eq_total_div he hf]

/-- Only the slot prefix used by the current exchange matters. The
scatter sends the other half and the gather sends the sender's half. -/
theorem offset_refines (hf : p.fits = true) (he : e ∈ edges p)
    (hk : k.val = p.depth) (hj : j.val = e.step) {slot : U32} {bytes : U64}
    (hs : slot.val = rev p.depth e.rank) (hb : bytes.val = (e.chunk p).2) :
    ∃ off, scenario.compile.recursive.offset k e.gather j slot bytes = ok off ∧
      off.val = (e.chunk p).1 := by
  obtain ⟨_, _, lo, hi⟩ := mem_edges.mp he
  have skip : ∃ n, (if e.gather then j - 1#u32 else k - j) = ok n ∧
      n.val = p.depth - e.depth p - 1 := by
    unfold Edge.depth
    split
    · obtain ⟨n, eq, val, _⟩ := success (U32.sub_spec (x := j) (y := 1#u32) (by scalar_tac))
      exact ⟨n, eq, by rw [val, hj]; change e.step - 1 = _; omega⟩
    · obtain ⟨n, eq, val, _⟩ := success (U32.sub_spec (x := k) (y := j) (by scalar_tac))
      exact ⟨n, eq, by rw [val, hk, hj]; omega⟩
  obtain ⟨n, sub, hn⟩ := skip
  have bound := depth_bound hf
  obtain ⟨half, shift, hh⟩ := shr_val slot n (by omega)
  let send := if e.gather then half else half ^^^ 1#u32
  have product : (UScalar.cast .U64 send).val * bytes.val = (e.chunk p).1 := by
    rw [widen, hb, chunk_bytes_eq_total_div he hf, offset_eq he hf]
    unfold send
    split <;> simp only [UScalar.val_xor, hh, hs, hn]
    rfl
  have room : (e.chunk p).1 ≤ U64.max := by
    have := (chunk_bounds hf he).2
    have := ((fits_iff p).mp hf).2.2.2.2.1
    rw [U64.max_eq]; omega
  obtain ⟨off, mul, ho⟩ := success (U64.mul_spec (x := UScalar.cast .U64 send)
    (y := bytes) (by rw [product]; exact room))
  refine ⟨off, ?_, ho.trans product⟩
  simp only [scenario.compile.recursive.offset, sub, shift, bind_ok, lift]
  unfold send at mul
  split <;> rename_i h <;> simp [h] at mul ⊢ <;> exact mul

end RecursiveCompiler
