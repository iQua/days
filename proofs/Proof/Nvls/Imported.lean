import Proof.Nvls.Recheck
import Proof.Nvls.Source

/-!
Read a checked record through the actual resolved ID table. Recovering the
two predecessor runs after later appends gives the external waits at the
physical host and exactly the required internal positions. Only the
wire's C4 lane split is supplied separately.
-/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof NvlsSpec
open DependencySpec (Group Plan)
open NvlsProof (SourceRow IndexedRow Kind word32 word64 stageOf requiredWaits)
open TreeProof (JoinTable toRun)
open StageRelease (members)
open RecursiveCompiler (Reads Dependencies)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {ent : Entries} {e : Action}
    {key : Key} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}
    {j out : JoinTable} {d : Dependencies} {w : Waits}

def assigned (p : Profile) (a : Rail) (stamp : Stamp) (idf : SKey → Nat) (e : Action) :=
  idf (stageKey p a stamp e)

noncomputable def entryIds (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (idf : SKey → Nat) (host : Nat) : NvlsProof.Waits :=
  let st := entryModel P depth q host
  ((st.1.map (toR ord)).map idf,((st.2.map Prod.fst).map (toR ord)).map idf,isum st.2)

def loadRow (f : Flow) (kind : Kind) (d : Dependencies) (table : List Nat)
    (lane lead : U64) : IndexedRow :=
  ⟨kind,f.source,f.target,members table (toRun d.local),members table (toRun d.inbound),
    d.inbound_predecessor_bytes.val,lane,lead⟩

/-- Both constructors bind the projected role to the typed result at the
same input and output cursors used by the two resolved runs. -/
def ReadRole (II : scenario.compile.identities.Ids T) (ids : T) (f : Flow)
    (j out : JoinTable) (d : Dependencies) (kind : Kind) : Prop :=
  (∃ c, f.compute = some c ∧ TimerWritten II ids c j out d ∧
    kind = .timer c.compute_id c.rank c.group_size c.duration_ns) ∨
  (∃ s i, f.collective = some s ∧
    scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧ kind = .wire (forImport i))

theorem Written.read_role (run : Written II ids p a stamp e f w j out d) :
    ∃ kind, ReadRole II ids f j out d kind ∧
      kind = if e.isTimer then .timer (word64 (timerId stamp.collective_id.val e.index))
        0#u32 1#u32 (word64 (p.duration a e.index))
      else .wire (stageOf p stamp.collective_id (word32 a.width) e) := by
  unfold Written at run
  split at run
  · next timer =>
    obtain ⟨c,hc,write,role,_⟩ := run
    rw [ite_eq_left timer]
    exact ⟨_,.inl ⟨c,hc,write,rfl⟩,role⟩
  · next wire =>
    obtain ⟨s,i,hs,write,role,_⟩ := run
    rw [ite_eq_right wire]
    exact ⟨_,.inr ⟨s,i,hs,write,rfl⟩,congrArg Kind.wire role⟩

theorem local_distinct (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (hw : Exact P depth ord q p ent) (cover : Covers P depth ord q p a stamp known limit)
    (unique : ∀ x y, known x → known y → idf x = idf y → x = y) (he : e ∈ p.actions) :
    ((required P depth ord q p a stamp e).1.map idf).Nodup := by
  have hr := (action_bounds hw.valid he).1
  let host := q.hosts[e.source p]!
  let st := entryModel P depth q host
  have ok : StOk P st := mFollow_ok hG hP _ [] q.after false q host ([],[]) (by simp [StOk])
  have waits := (hw.model _ hr).2.waits q rfl
  have knownLocal : ∀ k ∈ st.1.map (toR ord), known k :=
    fun k hk => (cover.entry _ hr).2 k (List.mem_append_left _ hk)
  have nd : ((st.1.map (toR ord)).map idf).Nodup := by
    apply List.Nodup.map_on (fun x hx y hy => unique x y (knownLocal x hx) (knownLocal y hy))
    exact List.Nodup.map_on (fun x hx y hy =>
      keyOk_inj hG.ordInj hP.unique x y (ok.1 x hx) (ok.1 y hy)) waits.local_nodup
  cases e <;> simp only [required,Action.entry,Action.localWaits,Bool.false_eq_true,
    ↓reduceIte,List.map_nil,List.append_nil,List.nil_append,List.map_cons]
  · exact nd
  · exact nd
  · simp

theorem required_ids (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (a : Rail) (stamp : Stamp) (idf : SKey → Nat) (e : Action) :
    let keys := required P depth ord q p a stamp e
    requiredWaits p (assigned p a stamp idf) e
      (entryIds P depth ord q idf q.hosts[e.source p]!) =
      (keys.1.map idf,keys.2.map idf,demand P depth q p e) := by
  simp only [requiredWaits,required,entryIds,demand]
  split <;> simp only [List.map_append,List.map_nil,List.map_map,Function.comp_def] <;> rfl

private theorem ascending_perm {xs ys : List Nat} (read : FlowSpec.Ascending xs ys)
    (nd : xs.Nodup) : ys.Perm xs :=
  (List.perm_ext_iff_of_nodup read.1.nodup nd).mpr read.2

private theorem value_at (host : ulist key.sources.val = q.hosts) {r : Nat}
    (bound : r < key.sources.length) :
    key.sources.val[r]!.val = q.hosts.getD r 0 := by
  rw [← host,ulist,List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map,
    List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]

theorem CheckedRecord.source (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p a key stamp S) (hosts : ulist key.sources.val = q.hosts)
    (hw : Exact P depth ord q p ent) (he : e ∈ p.actions)
    (hf : Emitted p a key S stamp ent e f)
    (cover : Covers P depth ord q p a stamp known limit)
    (unique : ∀ x y, known x → known y → idf x = idf y → x = y)
    (sizes : Sizes P depth ord q p a stamp idf total)
    (lane lead : U64) (service : e.isTimer = false → 0 < lane.val ∧ 0 < lead.val ∧
      lane.val + lead.val = a.service (p.range e.index).2)
    (check : CheckedRecord II ids idf total P depth ord q p a stamp e f w j) :
    ∃ d out kind, ReadRole II ids f j out d kind ∧
      ∀ suffix, SourceRow p a q.hosts (entryIds P depth ord q idf) (assigned p a stamp idf)
        stamp.collective_id (word32 a.width) e (loadRow f kind d (fvals out.val ++ suffix) lane lead) := by
  obtain ⟨d,out,_,written,_,_,_,activation⟩ := check
  obtain ⟨kind,record,role⟩ := written.read_role
  obtain ⟨left,right,_⟩ := hf.fields
  obtain ⟨src,dst⟩ := action_bounds h.valid he
  have source : f.source.val = q.hosts.getD (e.source p) 0 := by
    rw [left,value_at hosts (by rwa [h.sources])]
  have target : f.target.val = q.hosts.getD (e.target p) 0 := by
    rw [right,value_at hosts (by rwa [h.sources])]
  have actual : f.source.val = q.hosts[e.source p]! := by
    have lt : e.source p < q.hosts.length := by
      rw [← hosts,ulist,List.length_map]
      change e.source p < key.sources.length
      rwa [h.sources]
    simp [source,List.getD_eq_getElem?_getD,lt]
  have loc := local_distinct hG hP hw cover unique he
  have inc := (accounted hG hP hw cover unique sizes h.toShape he).1
  refine ⟨d,out,kind,record,fun suffix => ⟨source,target,role,service,?_⟩⟩
  have read := (activation suffix).1
  simp only [loadRow,actual,required_ids]
  exact ⟨ascending_perm read.1 loc,ascending_perm read.2.1 inc,read.2.2⟩

end NvlsCompiler
