import Proof.Hierarchy.Ranks
import Proof.Collective.Follow

/-! Completing a named hierarchy group at a host. The entry walk inserts
the last send and its incoming receipt independently. A repeated receipt
in a dependency diamond never increments the byte counter twice. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open DependencySpec (Group hierarchyPosition sentAt receivedAt hierarchyProfile hierarchyStride
  hierarchySentAt hierarchyReceivedAt)

variable {p : Profile} {grid : Grid} {stride : U32}

private theorem key_at (h : Geometry p grid stride) (ord : String → U64) (nm : String)
    (n : U32) (e : Edge) {r j : U32} (hr : r.val = e.rank) (hj : j.val = e.step) :
    scenario.compile.hierarchy.key ⟨ord nm, 0#u64, ord nm, n⟩ grid e.gather r j =
      ok (toR ord (.stage nm (hierarchyPosition p stride.val e))) := by
  cases g : e.gather <;>
    simp [scenario.compile.hierarchy.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, scenario.compile.hierarchy.position,
      toR, hierarchyPosition, g, phaseOf, ← hr, ← hj, ← h.channel, u32_of_val]

theorem completion_spec {q : Group} {C : CollectiveSpec.Collective} {key : Key}
    {S : U64} (h : Shape p key grid stride)
    (ha : C.algorithm = .hierarchy) (hs : key.traffic.termination = .Bytes S)
    (hn : C.n = p.ranks) (ht : S.val = p.total) (hc : C.total = p.total)
    (hd : C.pairs = dimensions p stride.val) : HierarchyCompletion q C key := by
  have prof : hierarchyProfile C = p := by unfold hierarchyProfile; rw [hd,hc]; rfl
  have width : hierarchyStride C = stride.val := by unfold hierarchyStride; rw [hd]; rfl
  refine ⟨by rw [prof]; exact h.fits, by rw [prof,hn], ?_, ?_⟩
  · rw [prof,width,← h.channel]
    simpa using grid.channel.hBounds
  intro many ord P inj r hr own d st w rel good roomL roomI
  have positive : 0 < p.steps := by
    by_contra! h0
    obtain ⟨g,s⟩ := (singleton h.fits).mp (Nat.eq_zero_of_le_zero h0)
    simp [hn,Profile.ranks,g,s] at many
  let e : Edge := ⟨true, r.val, p.steps⟩
  have he : e ∈ edges p := mem_edges.mpr ⟨hn ▸ hr, positive, Nat.le_refl _⟩
  let sent : DKey := .stage q.name (hierarchyPosition p stride.val e)
  let recv : DKey := .stage q.name (hierarchyPosition p stride.val (e.incoming p))
  have lastEq : last p r.val = some (e, e.incoming p) := by
    rw [last, ite_eq_right positive.ne']
  have outEq : sentAt q.name C r.val = [sent] := by
    simp only [sentAt, ha, hierarchySentAt, prof, width, lastEq, sent]
  have inEq : receivedAt q.name C r.val = [(recv, ((e.incoming p).chunk p).2)] := by
    simp only [receivedAt, ha, hierarchyReceivedAt, prof, width, lastEq, recv]
  have known := own.1 sent (by rw [outEq]; exact List.mem_cons_self)
  have known' := own.2 recv (by rw [inEq]; exact List.mem_cons_self)
  obtain ⟨_, peer, bytes, exch, _, atPeer, size⟩ :=
    ring_refines h.toGeometry he (r := r) rfl ht
  have axis := axis_refines h.toGeometry e h.steps
  let n := UScalar.cast .U32 key.flow_count
  have sendKey := key_at h.toGeometry ord q.name n e (r := r) rfl h.steps
  have recvKey := key_at h.toGeometry ord q.name n (e.incoming p) atPeer h.steps
  change scenario.compile.hierarchy.key _ grid true peer grid.steps = ok (toR ord recv) at recvKey
  obtain ⟨_, list, insert, _, items⟩ :=
    insert_toR inj w.1 st.1 rel.1 good.1 sent known d roomL
  have rel' : Rel ord (insL d st.1 sent, st.2) (list, w.2) := ⟨items, rel.2⟩
  have good' : StOk P (insL d st.1 sent, st.2) :=
    ⟨foldL_ok d [sent] st.1 good.1 (by simpa using known), good.2⟩
  obtain ⟨res, added, result⟩ :=
    inbound_one inj _ _ rel' good' recv known' bytes d roomI
  rw [outEq, inEq, incoming_bytes, ← size]
  refine ⟨res, ?_, result⟩
  obtain ⟨l, i, b⟩ := w
  change scenario.compile.hierarchy.key _ grid true r grid.steps = ok (toR ord sent) at sendKey
  unfold n at sendKey recvKey
  simp only [e] at axis exch
  simp only [scenario.compile.hierarchy.completion, h.plan, lift, bind_ok, uncurry_apply_pair,
    axis, total_bytes_eq key S hs, exch, sendKey, recvKey, insert]
  exact added

end HierarchyCompiler
