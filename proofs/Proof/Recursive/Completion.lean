import Proof.Recursive.Ranks
import Proof.Collective.Follow

/-! Completing a named recursive group at a host. The entry walk inserts
the last send and the opposite receipt independently. A repeated receipt
in a dependency diamond never increments the byte counter twice. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open RecursiveProof (Slots algorithm)
open DependencySpec (Group recursivePosition sentAt receivedAt recursiveSentAt recursiveReceivedAt)

private theorem key_at (ord : String → U64) (nm : String) (n : U32)
    (e : Edge) {r j : U32} (hr : r.val = e.rank) (hj : j.val = e.step) :
    scenario.compile.recursive.key ⟨ord nm, 0#u64, ord nm, n⟩ e.gather r j =
      ok (toR ord (.stage nm (recursivePosition e))) := by
  cases g : e.gather <;>
    simp [scenario.compile.recursive.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, scenario.compile.recursive.position,
      toR, recursivePosition, g, phaseOf, ← hr, ← hj, u32_of_val] <;> rfl

theorem completion_spec {q : Group} {C : CollectiveSpec.Collective} {key : CollectiveProof.Key}
    {p : Profile} {k : U32} {v : Slots} {S : U64} (h : Shape p key k v)
    (ha : C.algorithm = .recursive p.op) (hs : key.traffic.termination = .Bytes S)
    (hn : C.n = p.ranks) (ht : S.val = p.total) (hc : C.total = p.total) :
    RecursiveCompletion q C key p.op := by
  have prof : (⟨p.op, C.n, C.total⟩ : Profile) = p := by rw [hn, hc]
  refine ⟨by rw [prof]; exact h.fits, ?_⟩
  intro many ord P inj r hr own d st w rel good roomL roomI
  have positive : 0 < p.depth := by
    by_contra h0
    have eq := ranks_eq h.fits
    rw [Nat.eq_zero_of_not_pos h0, pow_zero] at eq
    omega
  let e : Edge := ⟨p.op != .reduceScatter, r.val, p.depth⟩
  have he : e ∈ edges p := by
    refine mem_edges.mpr ⟨?_, by simpa [e, hn] using hr, positive, Nat.le_refl _⟩
    cases op : p.op <;> simp [e, op, Op.phases]
  let sent : DKey := .stage q.name (recursivePosition e)
  let recv : DKey := .stage q.name (recursivePosition (e.opposite p))
  have lastEq : last p r.val = some (e, e.opposite p) := by
    rw [last, ite_eq_right positive.ne']
  have outEq : sentAt q.name C r.val = [sent] := by
    simp only [sentAt, ha, recursiveSentAt, prof, lastEq, sent]
  have inEq : receivedAt q.name C r.val = [(recv, ((e.opposite p).chunk p).2)] := by
    simp only [receivedAt, ha, recursiveReceivedAt, prof, lastEq, recv]
  have known := own.1 sent (by rw [outEq]; exact List.mem_cons_self)
  have known' := own.2 recv (by rw [inEq]; exact List.mem_cons_self)
  obtain ⟨peer, bytes, exch, atPeer, size⟩ :=
    exchange_refines h.fits he h.depth ht (r := r) rfl h.depth
  have same : bytes.val = ((e.opposite p).chunk p).2 := by
    rw [size, chunk_bytes_eq_total_div he h.fits,
      chunk_bytes_eq_total_div (opposite_mem h.fits he) h.fits]; rfl
  let n := UScalar.cast .U32 key.flow_count
  have sendKey := key_at ord q.name n e (r := r) rfl h.depth
  have recvKey := key_at ord q.name n (e.opposite p) atPeer h.depth
  change scenario.compile.recursive.key _ e.gather peer k = ok (toR ord recv) at recvKey
  obtain ⟨_, list, insert, _, items⟩ :=
    insert_toR inj w.1 st.1 rel.1 good.1 sent known d roomL
  have rel' : Rel ord (insL d st.1 sent, st.2) (list, w.2) := ⟨items, rel.2⟩
  have good' : StOk P (insL d st.1 sent, st.2) :=
    ⟨foldL_ok d [sent] st.1 good.1 (by simpa using known), good.2⟩
  obtain ⟨res, added, result⟩ :=
    inbound_one inj _ _ rel' good' recv known' bytes d roomI
  rw [outEq, inEq, ← same]
  refine ⟨res, ?_, result⟩
  have total : ∀ a, scenario.compile.stages.total_bytes { key with algorithm := a } = ok S :=
    fun _ => total_bytes_eq _ _ hs
  obtain ⟨l, i, b⟩ := w
  change scenario.compile.recursive.key _ e.gather r k = ok (toR ord sent) at sendKey
  unfold n at sendKey recvKey
  simp only [e] at exch sendKey recvKey
  cases op : p.op <;>
    simp only [op, show (Op.allReduce != Op.reduceScatter) = true from rfl,
      show (Op.reduceScatter != Op.reduceScatter) = false from rfl,
      show (Op.allGather != Op.reduceScatter) = true from rfl] at exch sendKey recvKey <;>
    simp only [scenario.compile.recursive.completion, h.plan, lift, bind_ok, uncurry_apply_pair,
      h.op, op, algorithm, total, show decide (¬false = true) = true from rfl,
      show decide (¬True) = false from rfl, exch, sendKey, recvKey, insert] <;>
    exact added

end RecursiveCompiler
