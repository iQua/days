import Proof.Recursive.Observation

/-! Execute each record with the vector left by its predecessor. Record
the exact appended words. Later rows can read the resulting complete
table because each earlier record allows an arbitrary extension. -/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (Group)
open RecursiveCompiler
open TreeProof (JoinTable Scanned)
open RecursiveWitness (Row captured stageOf waits flowId)

variable {q : Group} {p : Profile} {stamp : Stamp} {fabric : Bool} {base : Nat}
    {entry : Nat → RecursiveWitness.Waits} {key : Key} {k : U32}
    {v : RecursiveProof.Slots} {S : U64} {e : Edge} {ent : Entries} {f : Flow}

def backing : List Nat → List Nat
  | [] | [_] => []
  | xs => xs

theorem backing_eq {input pre post xs : List Nat} {pred : FlowSpec.Pred}
    (h : FlowSpec.Stored input pre pred post) (order : FlowSpec.Ascending input xs) :
    post = pre ++ backing xs := by
  obtain ⟨ys,valid,stored⟩ := h
  rw [← ascending_unique valid order]
  match ys with
  | [] | [_] => simpa [backing] using stored.2
  | _::_::_ => exact stored.2

def joinWords (p : Profile) (hosts : List Nat) (base : Nat) (entry : Nat → RecursiveWitness.Waits)
    (e : Edge) : List Nat :=
  let w := waits p base e (entry (hosts.getD e.rank 0))
  backing w.1 ++ backing w.2.1

theorem words (a : Observed q p stamp fabric base entry) (hf : p.fits = true) (he : e ∈ edges p)
    (hw : Exact P depth ordOf q p ent) {w : Waits} (wait : WaitsAre stamp ent (stage p e) w)
    {j out : JoinTable} {d : Dependencies} (stored : Stored idFn w j out d) :
    fvals out.val = fvals j.val ++ joinWords p q.hosts base entry e ∧
      out.val.length ≤ j.val.length + 3 := by
  have len := (bound_waits hf he hw a.cover wait).2.1
  obtain ⟨_,_,_,mid,l,i⟩ := stored
  obtain ⟨h1,h2,_⟩ := required_keys hw he wait
  obtain ⟨loc,ins,_⟩ := a.prerequisites hf he
  rw [← h1] at loc
  rw [← h2] at ins
  constructor
  · rw [backing_eq i ins,backing_eq l loc,List.append_assoc]
    rfl
  · have x := stored_length l
    have y := stored_length i
    simp only [fvals,List.length_map] at x y
    omega

def RecordedRow (x : RecursiveWitness.Capture) (p : Profile) (stamp : Stamp)
    (e : Edge) (f : Flow) (j out : JoinTable) : Prop :=
  let n := idFn (stageKey stamp e)
  known (stageKey stamp e) ∧ ids.id () (stageKey stamp e) = ok (idOf (stageKey stamp e)) ∧
    f.key = flowKey (stageKey stamp e) ∧
    ∃ s i d mid, f.collective = some s ∧
      scenario.compile.identities.record ids () s none j = ok (.Ok (i,d),out) ∧
      forImport i = stageOf p stamp.collective_id e ∧
      Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
      ∀ suffix, x.rows[n]? = some (rowOf n f i d (fvals out.val ++ suffix))

inductive Chain (x : RecursiveWitness.Capture) (p : Profile) (stamp : Stamp) :
    List Edge → List Flow → JoinTable → JoinTable → Prop
  | nil (j) : Chain x p stamp [] [] j j
  | cons {e f es fs j mid out}
      (record : RecordedRow x p stamp e f j mid)
      (tail : Chain x p stamp es fs mid out) :
      Chain x p stamp (e::es) (f::fs) j out

theorem chained (a : Observed q p stamp fabric base entry)
    (star : Star q key fabric) (h : Setup p key k v stamp S)
    (hw : Exact P depth ordOf q p ent) {es : List Edge} {fs : List Flow}
    (hs : List.Forall₂ (Compiled P depth ordOf q p key S k v stamp ent) es fs)
    (j : JoinTable) (room : j.val.length + es.length * 3 ≤ U32.max) :
    ∃ out, Chain captured p stamp es fs j out ∧
      fvals out.val = fvals j.val ++ es.flatMap (joinWords p q.hosts base entry) := by
  induction hs generalizing j with
  | nil => exact ⟨j,.nil j,by simp⟩
  | @cons e f es fs pair _ ih =>
    obtain ⟨he,emit,res⟩ := pair
    have unique : ∀ a b, known a → known b → idFn a = idFn b → a = b :=
      fun _ _ ha hb => id_inj ha hb
    rw [List.length_cons] at room
    obtain ⟨s,w,hs,wait,_,_,i,d,mid,cursor,call,eq,stored,l,r,_,check⟩ :=
      res.fits ids_ok a.cover unique a.sizes j (by omega)
    obtain ⟨size,le⟩ := words a h.fits he hw wait stored
    obtain ⟨out,tail,last⟩ := ih mid (by omega)
    have inside := a.current e he
    refine ⟨out,.cons ?_ tail,?_⟩
    · exact ⟨inside,by simp [ids, show stageKey stamp e ∈ canonical from inside],
        emit.key_eq_flow,s,i,d,cursor,hs,call,eq,l,r,
        fun suffix => observed_row a star h he emit eq stored (check suffix).1⟩
    · rw [last,size,List.flatMap_cons,List.append_assoc]

end RecursiveGroups
