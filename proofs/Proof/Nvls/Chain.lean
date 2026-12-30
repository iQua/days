import Proof.Nvls.Recheck
import Proof.Nvls.ReadBack
import Proof.Nvls.Timers

/-! Record every action in the order that fixes its flow ID. Computations
and notifications take different Rust paths. Both produce exactly the
typed rows used by the imported image, even after later groups have
appended their join words. -/

namespace NvlsGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec NvlsCompiler CollectiveProof
open NvlsWitness (p a hosts enter captured observed projected)
open CollectiveWitness (w64)
open RecursiveCompiler (Stored Dependencies flowKey ascending_unique)
open RecursiveGroups (transport backing backing_eq)
open TreeProof (JoinTable Scanned toRun)
open StageRelease (members)

section

variable {ent : Entries} {e : Action} {f : Flow} {w : Waits}
    {j out : JoinTable} {d : Dependencies}

def AtIndex (e : Action) (f : Flow) (j out : JoinTable) (d : Dependencies) : Prop :=
  let n := idFn (stageKey p a stamp e)
  let x := observed.read n
  captured.rows[n]? = some (projected n x) ∧ f.source = x.source ∧ f.target = x.target ∧
    f.priority.val = 0 ∧ transport f.traffic.kind = (if e.isTimer then 2 else 0) ∧
    f.traffic.packet_size_bytes.val = (if e.isTimer then 0 else a.mtu) ∧
    f.traffic.termination = .Bytes (NvlsProof.word64 (e.bytes p)) ∧
    ((∃ c, f.compute = some c ∧ TimerWritten ids () c j out d ∧
        NvlsProof.Kind.timer c.compute_id c.rank c.group_size c.duration_ns = x.kind) ∨
     (∃ s i, f.collective = some s ∧
        scenario.compile.identities.record ids () s none j = ok (.Ok (i,d),out) ∧
        NvlsProof.Kind.wire (forImport i) = x.kind)) ∧
    d.inbound_predecessor_bytes.val = x.required ∧ d.inbound_bytes_received.val = 0 ∧
    d.local_completed.val = 0 ∧
    ∀ suffix, let t := fvals out.val ++ suffix
      members t (toRun d.local) = x.acks ∧ members t (toRun d.inbound) = x.inbound

private theorem source_at (r : Nat) (hr : r < p.ranks) :
    key.sources.val[r]!.val = hosts.getD r 0 := by
  have src : ulist key.sources.val = hosts := coll_ok.hosts
  rw [← hosts_length,← src,ulist,List.length_map] at hr
  rw [← src,ulist,List.getD_eq_getElem _ _ (by simpa using hr),List.getElem_map,
    List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]

theorem at_index (he : e ∈ p.actions) (emit : Emitted p a key (w64 p.total) stamp ent e f)
    (run : Written ids () p a stamp e f w j out d) (stored : Stored idFn w j out d)
    (read : ∀ suffix, let t := fvals out.val ++ suffix
      let gate := NvlsWitness.waits p e (enter (hosts.getD (e.source p) 0))
      members t (toRun d.local) = gate.1 ∧ members t (toRun d.inbound) = gate.2.1 ∧
        d.inbound_predecessor_bytes.val = gate.2.2) : AtIndex e f j out d := by
  obtain ⟨src,dst,prio,kind,pkt,size⟩ := emit.fields
  have range := action_bounds shape.valid he
  have row := NvlsWitness.observed_rows e he
  have ix := (NvlsWitness.faithful (id_lt (known_stage e he))).1
  rw [ids_stage _ he] at ix
  unfold AtIndex
  rw [ids_stage _ he]
  refine ⟨ix,?_,?_,?_,?_,?_,size,?_,?_,stored.2.1,stored.2.2.1,?_⟩
  · exact UScalar.eq_of_val_eq (by rw [src,source_at _ range.1]; exact row.source.symm)
  · exact UScalar.eq_of_val_eq (by rw [dst,source_at _ range.2]; exact row.target.symm)
  · rw [prio]; split <;> rfl
  · rw [kind]; split <;> rfl
  · rw [pkt]; split <;> rfl
  · have role := row.role
    unfold Written at run
    split at run
    · next timer =>
      obtain ⟨c,hc,okc,id,_⟩ := run
      rw [ite_eq_left timer] at role
      exact .inl ⟨c,hc,okc,id.trans role.symm⟩
    · next wire =>
      obtain ⟨s,i,hs,call,id,_⟩ := run
      rw [ite_eq_right wire] at role
      exact .inr ⟨s,i,hs,call,(congrArg NvlsProof.Kind.wire id).trans role.symm⟩
  · change _ = (observed.row e).required
    rw [NvlsWitness.indexed_read he]
    exact (read []).2.2
  · intro suffix
    change _ = (observed.row e).acks ∧ _ = (observed.row e).inbound
    rw [NvlsWitness.indexed_read he]
    exact ⟨(read suffix).1,(read suffix).2.1⟩

theorem covered : Covers P depth ordOf group p a stamp known 1 := by
  have first : ∀ h ∈ group.hosts, let w := entryModel P depth group h
      w.1.length = 1 ∧ w.2 = [] := by decide +kernel
  refine ⟨known_stage,?_,?_⟩
  · intro r hr
    have lt : r < group.hosts.length := hr
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    have facts := first _ (List.getElem_mem lt)
    exact ⟨by simp [facts.1,facts.2], entries_known _ List.mem_cons_self _ (List.getElem_mem lt)⟩
  · intro r hr
    have lt : r < group.hosts.length := hr
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    simp [(first _ (List.getElem_mem lt)).2]

theorem sizes : Sizes P depth ordOf group p a stamp idFn total := by
  constructor
  · intro e he
    rw [ids_stage e he, total, NvlsWitness.table e he, Option.map_some, Option.getD_some]
    simp only [NvlsWitness.stage,NvlsWitness.carrier,Action.bytes]
    split <;> rfl
  · intro r hr
    have lt : r < group.hosts.length := hr
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    exact bytes _ List.mem_cons_self _ (List.getElem_mem lt)

theorem prerequisites (he : e ∈ p.actions) :
    let gate := NvlsWitness.waits p e (enter (hosts.getD (e.source p) 0))
    let keys := required P depth ordOf group p a stamp e
    FlowSpec.Ascending (keys.1.map idFn) gate.1 ∧
    FlowSpec.Ascending (keys.2.map idFn) gate.2.1 ∧ demand P depth group p e = gate.2.2 := by
  have raw : ∀ e ∈ p.actions, let keys := required P depth ordOf group p a stamp e
      (keys.1.map idFn, keys.2.map idFn, demand P depth group p e) =
        NvlsWitness.waits p e (enter (hosts.getD (e.source p) 0)) := by decide +kernel
  have eq := raw e he
  obtain ⟨inside,ix⟩ := List.getElem?_eq_some_iff.mp (NvlsWitness.table e he)
  have sorted := NvlsWitness.ordered _ (List.getElem_mem inside)
  rw [ix] at sorted
  dsimp only at eq ⊢
  refine ⟨⟨sorted.1,fun _ => ?_⟩,⟨sorted.2,fun _ => ?_⟩,?_⟩ <;> rw [← eq]

def words (e : Action) := NvlsWitness.rowWords (NvlsWitness.stage p a hosts enter e)

private theorem backing_words (xs : List Nat) : backing xs = NvlsWitness.storedWords xs := by
  match xs with
  | [] | [_] | _::_::_ => rfl

theorem appended (he : e ∈ p.actions) (hw : Exact P depth ordOf group p ent)
    (wait : WaitsFor p a stamp ent e w) (stored : Stored idFn w j out d) :
    fvals out.val = fvals j.val ++ words e ∧ out.val.length ≤ j.val.length + 5 := by
  have bound := (bound_waits he hw covered wait).2.1
  change _ ≤ 5 at bound
  obtain ⟨_,_,_,mid,l,i⟩ := stored
  obtain ⟨h1,h2,_⟩ := required_keys hw he wait
  obtain ⟨loc,ins,_⟩ := prerequisites he
  rw [← h1] at loc
  rw [← h2] at ins
  have eq : fvals out.val = fvals j.val ++ words e := by
    rw [backing_eq i ins,backing_eq l loc,List.append_assoc,backing_words,backing_words]
    rfl
  have sl := stored_length l
  have si := stored_length i
  simp only [fvals,List.length_map] at sl si
  exact ⟨eq,by omega⟩

def RecordedRow (e : Action) (f : Flow) (j out : JoinTable) : Prop :=
  let k := stageKey p a stamp e
  known k ∧ ids.id () k = ok (idOf k) ∧ f.key = flowKey k ∧
    ∃ (d : Dependencies) (mid : Nat), Scanned d.local j.val.length mid ∧
      Scanned d.inbound mid out.val.length ∧ AtIndex e f j out d

end

inductive Chain : List Action → List Flow → JoinTable → JoinTable → Prop
  | nil (j) : Chain [] [] j j
  | cons {e f es fs j mid out} (record : RecordedRow e f j mid) (tail : Chain es fs mid out) :
      Chain (e::es) (f::fs) j out

theorem chained {ent : Entries} (hw : Exact P depth ordOf group p ent) {es : List Action} {fs : List Flow}
    (hs : List.Forall₂ (Compiled P depth ordOf group p a key (w64 p.total) stamp ent) es fs)
    (j : JoinTable) (room : j.val.length + es.length * 5 ≤ U32.max) :
    ∃ out, Chain es fs j out ∧ fvals out.val = fvals j.val ++ es.flatMap words := by
  induction hs generalizing j with
  | nil => exact ⟨j,.nil j,by simp⟩
  | @cons e f es fs pair _ ih =>
    obtain ⟨he,emit,res⟩ := pair
    rw [List.length_cons] at room
    have cap : j.val.length + (1 + p.ranks) ≤ U32.max := by
      change j.val.length + (1 + 4) ≤ U32.max
      omega
    have unique : ∀ a b, known a → known b → idFn a = idFn b → a = b :=
      fun _ _ ha hb => id_inj ha hb
    obtain ⟨w,wait,d,mid,cursor,run,stored,l,r,check⟩ :=
      res.fits ids_ok covered unique sizes j cap
    obtain ⟨added,size⟩ := appended he hw wait stored
    obtain ⟨out,tail,last⟩ := ih mid (by omega)
    have inside := known_stage e he
    refine ⟨out,.cons ?_ tail,by rw [last,added,List.flatMap_cons,List.append_assoc]⟩
    refine ⟨inside,by simp [ids, show stageKey p a stamp e ∈ canonical from inside],
      emit.key_eq_flow,d,cursor,l,r,at_index he emit run stored ?_⟩
    intro suffix
    obtain ⟨loc,inc,amt⟩ := prerequisites he
    obtain ⟨hl,hi,hb⟩ := (check suffix).1
    exact ⟨ascending_unique hl loc,ascending_unique hi inc,hb.trans amt⟩

end NvlsGroups
