import Proof.Trees.Activation

/-! Relate the byte counter to the sizes of the flows in the identity table,
including the inherited entries of an all-to-all rank with no sends. -/

namespace TreeProof
open Aeneas Aeneas.Std Protocols RustEndpoints CollectiveProof TreeSpec
open DependencySpec (Plan Group Inbound)

/-- A named parent uses duplicate ordinal zero. A fresh stamp distinguishes
its receipts from the current stripe's children, even for an anonymous group.
The shared ID table is injective on the keys it covers. -/
theorem accounted {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hw : ExactEntries P depth ord q p ent) (cover : Covers P depth ord q p stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (parent : ∀ host k n, Inbound P q host (k,n) →
      (ord (keyGroup k), 0#u64) ≠ (stamp.collective, stamp.duplicate_ordinal) ∧
      total (idf (toR ord k)) = n)
    (stripe : ∀ f ∈ edges p, total (idf (stageKey stamp p f)) = (f.stripe p).2)
    (hv : p.Valid) (hf : p.fits = true) (he : e ∈ edges p) :
    Accounted idf total (requiredKeys P depth ord q stamp p e) (gateDemand P depth q p e) := by
  let r := e.source p
  have hr := (endpoints hv he).1
  let host := q.hosts[r]!
  let st := entryModel P depth q host
  have waits := (hw r hr).2.waits q rfl
  have ok : StOk P st := mFollow_ok hG hP _ [] q.after false q host ([],[]) (by simp [StOk])
  have inside := fun f h => (waits_decrease hv he (f := f) h).1
  constructor
  · have all : ∀ k ∈ requiredKeys P depth ord q stamp p e, known k := by
      intro k hk
      rcases List.mem_append.mp hk with hg | hg
      · split at hg
        · exact (cover.2 r hr).2 _ (List.mem_append_right _ hg)
        · cases hg
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
        exact cover.1 _ (inside f hf)
    apply List.Nodup.map_on (fun a ha b hb => unique a b (all a ha) (all b hb))
    unfold requiredKeys
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · split
      · exact List.Nodup.map_on (fun a ha b hb =>
          keyOk_inj hG.ordInj hP.unique a b (ok.2 a ha) (ok.2 b hb)) waits.inbound_nodup
      · exact .nil
    · exact List.Nodup.map_on (fun f a g b => stageKey_injective hv hf (inside f a) (inside g b))
        (unique_waits p e)
    · intro a ha b hb same
      split at ha
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨k',n⟩,mem,rfl⟩ := List.mem_map.mp hk
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
        apply (parent host k' n ((waits.inbound_mem _).mp mem)).1
        cases k' <;> simp [toR,stageKey,keyGroup] at same ⊢
        exact ⟨same.1,same.2.1⟩
      · cases ha
  · have sizes : (st.2.map (fun x => total (idf (toR ord x.1)))) = st.2.map Prod.snd := by
      apply List.map_congr_left
      rintro ⟨k,n⟩ mem
      exact (parent host k n ((waits.inbound_mem _).mp mem)).2
    have current : (e.waits p).map (fun f => total (idf (stageKey stamp p f))) =
        (e.waits p).map (fun _ => (e.stripe p).2) := by
      apply List.map_congr_left
      intro f mem
      have ch := (waits_decrease hv he mem).2.1
      rw [stripe _ (inside f mem)]
      simp [Edge.stripe,ch]
    dsimp only [st, host, r] at sizes
    unfold requiredKeys gateDemand
    split <;> simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append,
      current, sizes, List.map_const', List.sum_replicate_nat, List.map_nil, List.sum_nil, isum]

open Result RustTrees StageRelease

/-- Re-import the same resolved record, including the two cursor advances,
the checked branch and the counters used at arbitrary later cuts. -/
def Rechecked {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (idf : SKey → Nat) (total : Nat → Nat) (room : JoinTable → Prop)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (ent : Entries)
    (channels : U32) (pair : alloc.vec.Vec trees.Branch)
    (hosts : Slice (Option event.NodeId)) (mask : Slice Bool) (hostAt : Nat → U64)
    (e : Edge) (f : Flow) : Prop :=
  ∀ j, room j →
    ∃ s w ident deps out mid row, f.collective = some s ∧
      WaitsFor stamp p ent () e (.Ok w) ∧
      scenario.compile.identities.record II ids s none j = ok (.Ok (ident,deps),out) ∧
      Stored idf p stamp e w j out ident deps ∧
      Scanned deps.local j.val.length mid ∧ Scanned deps.inbound mid out.val.length ∧
      validate.trees.row (forImport ident) channels pair.slice hosts mask
        (hostAt (e.target p)) (decide (e.child ∉ p.heads)) = ok (some row) ∧
      importedEdge p (forImport ident) = e ∧ ImportedRow p e row ∧
      (∀ count external, validate.trees.join row.branch ident.rank row.down count external =
        ok (decide (count.val = (e.waits p).length ∧ (e.entry p = true ∨ external = false)))) ∧
      ∀ suffix, let t := fvals out.val ++ suffix
        Counted t (progress deps deps.local_completed deps.inbound_bytes_received)
          (fun _ => false) (fun _ => 0) total ∧
        ∀ done received finished frontier,
          Counted t (progress deps done received) finished frontier total →
          ((progress deps done received).prerequisites_complete = ok true ↔
            (∀ k ∈ requiredLocal P depth ord q p e, finished (idf k) = true) ∧
            (∀ k ∈ requiredKeys P depth ord q stamp p e, frontier (idf k) = total (idf k)))

/-- Apply to the successful branch of conformance in any order of recording.
The choice of predicate on the preceding join table is arbitrary. -/
theorem recheck {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {idf : SKey → Nat} {total : Nat → Nat} {room : JoinTable → Prop}
    {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group} {p : Profile}
    {stamp : Stamp} {ent : Entries} {S : U64} {key : Key} {channels : U32}
    {pair : alloc.vec.Vec trees.Branch} {hosts : Slice (Option event.NodeId)}
    {mask : Slice Bool} {hostAt : Nat → U64} {es : List Edge} {fs : List Flow}
    (hv : p.Valid) (hf : p.fits = true) (hc : channels.val = p.channels)
    (idx : ImportIndex p pair hosts mask hostAt) (sub : es ⊆ edges p)
    (hw : ExactEntries P depth ord q p ent)
    (sizes : ∀ e ∈ edges p, Accounted idf total (requiredKeys P depth ord q stamp p e)
      (gateDemand P depth q p e))
    (run : List.Forall₂ (fun e f => Emitted p key S stamp ent e f ∧
      ∀ j, room j → Recorded II ids idf p stamp ent e f j) es fs) :
    List.Forall₂ (Rechecked II ids idf total room P depth ord q p stamp ent
      channels pair hosts mask hostAt) es fs := by
  induction run with
  | nil => exact .nil
  | @cons e f _ _ first _ ih =>
    refine .cons ?_ (ih (List.cons_subset.mp sub).2)
    intro j bound
    have he := (List.cons_subset.mp sub).1
    obtain ⟨s,w,ident,deps,out,hs,hwf,hr,stored⟩ := first.2 j bound
    obtain ⟨mid,a,b⟩ := stored_cursors stored
    obtain ⟨_,eq,row,checked,valid,join⟩ := stored_import hv hf he stored hc idx
    exact ⟨s,w,ident,deps,out,mid,row,hs,hwf,hr,stored,a,b,checked,eq,valid,join, fun suffix =>
      ⟨counted_initial hv he hw hwf stored suffix (sizes _ he),
        fun _ _ _ _ cut => release_spec hv he hw hwf stored suffix cut⟩⟩

end TreeProof
