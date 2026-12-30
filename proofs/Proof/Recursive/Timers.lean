import Proof.Recursive.Inputs
import Proof.Recursive.Ids
import Proof.Recursive.Activation

/-!
The compute blocks append to the exchange prefix. At each new index, connect
the expanded flow, its resolved identity and the two observed wait lists.
-/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64)
open RecursiveWitness (Capture captured TimerTable begin_table middle_table out_table)

open private follow_clean from Proof.Trees.Conformance
open TreeProof (JoinTable CompactEntry)

/-- The entry relation describes keys as lists. Retain its additional
representation invariant while passing through the extracted timer loop. -/
private def CleanSince (cut : Nat) (v : Flows) : Prop :=
  ∀ j, cut ≤ j → ∀ f, v.val[j]? = some f → ∀ s, f.compute = some s →
    CompactEntry (s.local, s.inbound, s.inbound_predecessor_bytes)

private theorem compact_loop (table : scenario.compile.entries.Groups DependencySpec.Plan)
    (P : DependencySpec.Plan) (ck : scenario.compile.ComputeKey)
    (R : scenario.compile.entries.AfterRanks) (id : U64) (gs : U32) (cut : Nat)
    (small : ck.hosts.val.length ≤ 8) (rank : U32) (a b : Flows) (clean : CleanSince cut a)
    (run : scenario.compile.entries.compute_loop table a P ck.hosts ck.duration_ns id gs
      ck.after R rank = ok (.Ok b)) : CleanSince cut b := by
  rw [scenario.compile.entries.compute_loop.eq_def] at run
  simp only [lift,bind_ok] at run
  split at run
  · rename_i inRange
    have hv : (UScalar.cast .Usize rank).val = rank.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
    have lt : rank.val < ck.hosts.val.length := by simpa [hv] using inRange
    obtain ⟨host,_,run⟩ := bind_eq_ok run
    obtain ⟨res,entry,run⟩ := bind_eq_ok run
    cases res with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok w =>
      have compact : CompactEntry w := by
        simp only [scenario.compile.entries.entry,lift,bind_ok] at entry
        obtain ⟨names,_,entry⟩ := bind_eq_ok entry
        exact follow_clean table P _ _ _ (.None,.None,0#u64)
          (by simp [CompactEntry,keysOf]) w entry
      obtain ⟨l,i,n⟩ := w
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        scenario.compile.entries.timer,uncurry_apply_pair] at run
      obtain ⟨next,push,run⟩ := bind_eq_ok run
      obtain ⟨r,hr,rv⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by scalar_tac))
      simp only [hr,bind_ok] at run
      have more : CleanSince cut next := by
        intro j hj f hf s hs
        rw [push_inv _ _ _ push] at hf
        by_cases old : j < a.val.length
        · rw [List.getElem?_append_left old] at hf
          exact clean j hj f hf s hs
        · have atEnd : j = a.val.length := by
            have := (List.getElem?_eq_some_iff.mp hf).choose
            simp only [List.length_append,List.length_singleton] at this
            omega
          subst j
          rw [List.getElem?_append_right le_rfl,Nat.sub_self] at hf
          cases hf
          cases hs
          exact compact
      exact compact_loop table P ck R id gs cut small r next b more run
  · cases core.result.Result.Ok.inj (Result.ok_injective run)
    exact clean
termination_by 8 - rank.val
decreasing_by simp at rv; omega

private theorem compact_call {table : scenario.compile.entries.Groups DependencySpec.Plan}
    {P : DependencySpec.Plan} {ck : scenario.compile.ComputeKey} {id : U64} {a b : Flows}
    (run : scenario.compile.entries.compute table a P ck id = ok (.Ok b))
    (small : ck.hosts.val.length ≤ 8) : CleanSince a.val.length b := by
  simp only [scenario.compile.entries.compute,lift,bind_ok] at run
  obtain ⟨R,_,run⟩ := bind_eq_ok run
  refine compact_loop table P ck R _ _ _ small _ _ _ ?_ run
  intro j hj f hf
  rw [List.getElem?_eq_none hj] at hf
  cases hf

/-- The actual resolver returns the observed IDs inline and leaves the
entire join vector in place. -/
def InlineFor (ids : scenario.compile.identities.Ids Unit) (ks : PKeys) (xs : List Nat) : Prop :=
  ∀ j : JoinTable, j.val.length ≤ 32 → ∃ p,
    scenario.compile.identities.resolve ids () ks j = ok (.Ok p, j) ∧
    match p with
    | .None => xs = []
    | .One id => xs = [id.val]
    | .Join .. => False

abbrev Inline := InlineFor ids

private theorem inline_of_short {ids : scenario.compile.identities.Ids Unit}
    {known : SKey → Prop} {idFn : SKey → Nat} (ids_ok : IdsOk ids () known idFn)
    {ks : PKeys} {xs : List Nat}
    (compact : keysOf ks = [] → ks = .None) (hk : ∀ k ∈ keysOf ks, known k)
    (short : (keysOf ks).length ≤ 1) (norm : FlowSpec.Ascending ((keysOf ks).map idFn) xs) :
    InlineFor ids ks xs := by
  intro j cap
  have keys : predKeys ks = keysOf ks := by cases ks <;> rfl
  have many : ∀ v, ks = .Many v → v.val ≠ [] := by
    intro v hv empty
    subst ks
    cases compact empty
  have := CollectiveWitness.usize_ge
  obtain ⟨r,out,run,store,success⟩ := resolve_spec ids () ids_ok ks
    (by rw [keys]; exact hk) many j (by rw [keys]; omega)
  obtain ⟨p,rfl⟩ := success (by scalar_tac) (by rw [keys]; scalar_tac)
  obtain ⟨ys,asc,repr⟩ := store p rfl
  rw [keys] at asc
  cases RecursiveCompiler.ascending_unique asc norm
  have n : xs.length ≤ 1 := by
    have nd : xs.Nodup := asc.1.imp (fun h => Nat.ne_of_lt h)
    have sub : xs ⊆ (keysOf ks).map idFn := fun x hx => (asc.2 x).mp hx
    have len := nd.length_le_of_subset sub
    exact len.trans (by simpa using short)
  have eq : fvals out.val = fvals j.val := by
    match xs with
    | [] | [_] => exact repr.2
    | _ :: _ :: _ => simp at n
  have unchanged : out = j := alloc.vec.Vec.ext _ _
    ((List.map_inj_right (f := fun i : U64 => i.val) (fun _ _ => UScalar.eq_of_val_eq)).mp eq)
  subst out
  refine ⟨p,run,?_⟩
  match xs with
  | [] => cases p <;> simp [predOf] at repr ⊢
  | [_] => cases p <;> simp [predOf] at repr ⊢; exact repr.symm
  | _ :: _ :: _ => simp at n

private theorem short_entries : ∀ q ∈ [beginGroup,middleGroup,outGroup], ∀ h ∈ q.hosts,
    (entryModel P depth q h).1.length ≤ 1 ∧ (entryModel P depth q h).2.length ≤ 1 := by
  decide +kernel

private theorem produced {ck : scenario.compile.ComputeKey} {id : U64} {gs : U32}
    {ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow}
    {i : Nat} {xs : List Flow} {res} (run : ComputeRuns ck id gs ent i xs res) :
    ∀ ys, res = .Ok ys →
      (∀ j < xs.length, ys[j]? = xs[j]?) ∧
      ∀ r (hr : r < ck.hosts.val.length), i ≤ r → ∃ w, ent r = .Ok w ∧
        ys[xs.length + (r-i)]? = some (computeFlow ck id gs (u32 r) ck.hosts.val[r] w) := by
  induction run with
  | done h =>
    intro ys eq
    cases eq
    exact ⟨fun _ _ => rfl, fun r hr lo => by omega⟩
  | err => intro ys eq; cases eq
  | @step i xs w res hr entry _ ih =>
    intro ys eq
    obtain ⟨pre, more⟩ := ih ys eq
    constructor
    · intro j hj
      rw [pre j (by simp; omega), List.getElem?_append_left hj]
    · intro r rr lo
      by_cases hit : i = r
      · subst r
        refine ⟨w,entry,?_⟩
        simp only [Nat.sub_self, Nat.add_zero]
        rw [pre _ (by simp), List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      · obtain ⟨v,ev,hv⟩ := more r rr (by omega)
        refine ⟨v,ev,?_⟩
        simp only [List.length_append, List.length_singleton] at hv
        rwa [show xs.length + (r-i) = xs.length + 1 + (r-(i+1)) by omega]

/-- The outputs on both sides of a single timer call, indexed by the
identity actually looked up for that rank. -/
structure TimerRun (x : Capture) (q : Group) (ns base : Nat)
    (entry : Nat → RecursiveWitness.Waits) (before after : Flows) : Prop where
  initial : before.val.length = base
  call : Computed q ns before after
  size : after.val.length = base + 8
  retained : ∀ j < before.val.length, after.val[j]? = before.val[j]?
  lookup : ∀ r host, q.hosts[r]? = some host →
    let k : SKey := .Compute (ordOf q.name) (u32 r)
    let row := RecursiveWitness.timer q.hosts (ordOf q.name).val ns base entry r host
    known k ∧ ids.id () k = ok (idOf k) ∧ idFn k = base + r ∧
      x.rows[idFn k]? = some row ∧
      ∃ w, after.val[idFn k]? = some (computeFlow (timer q ns) (ordOf q.name)
          (u32 q.hosts.length) (u32 r) (w64 host) w) ∧
        (∀ a ∈ keysOf w.1 ++ keysOf w.2.1, known a) ∧
        FlowSpec.Ascending ((keysOf w.1).map idFn) row.acks ∧
        FlowSpec.Ascending ((keysOf w.2.1).map idFn) row.inbound ∧
        Inline w.1 row.acks ∧ Inline w.2.1 row.inbound ∧
        w.2.2.val = row.progress.headD 0 ∧
        TreeProof.Accounted idFn
          (fun n => ((x.rows[n]?).map fun z => z.carrier.getD 1 0).getD 0)
          (keysOf w.2.1) w.2.2.val

private theorem append {q : Group} {ns base : Nat} {entry : Nat → RecursiveWitness.Waits}
    {before : Flows} (mem : q ∈ [beginGroup,middleGroup,outGroup])
    (initial : before.val.length = base) (cap : base ≤ 112)
    (key : ∀ r < q.hosts.length, known (.Compute (ordOf q.name) (u32 r)))
    (index : ∀ r < q.hosts.length, idFn (.Compute (ordOf q.name) (u32 r)) = base + r)
    (all : ∀ h ∈ q.hosts, ∀ k ∈ (entryModel P depth q h).1.map (toR ordOf) ++
        ((entryModel P depth q h).2.map Prod.fst).map (toR ordOf), known k)
    (wait : ∀ h ∈ q.hosts, let w := entryModel P depth q h
      FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (entry h).1 ∧
      FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (entry h).2.1 ∧
      isum w.2 = (entry h).2.2)
    (bytes : ∀ h ∈ q.hosts, ∀ kn ∈ (entryModel P depth q h).2,
      total (idFn (toR ordOf kn.1)) = kn.2)
    (lookup : TimerTable captured.rows q.hosts (ordOf q.name).val ns base entry) :
    ∃ after, TimerRun captured q ns base entry before after := by
  obtain ⟨after,call,size⟩ := compute mem ns before (by omega)
  have ⟨ent,out,computeRun,run⟩ := call
  obtain ⟨pre, more⟩ := produced run after.val rfl
  refine ⟨after, initial, call, by omega, pre, ?_⟩
  intro r host h
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp h
  have hk := key r hr
  have ix := index r hr
  have hh := List.mem_of_getElem? h
  have hosts : (timer q ns).hosts.val = q.hosts.map w64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  obtain ⟨w,entw,hw⟩ := more r (by rw [hosts,List.length_map]; exact hr) (Nat.zero_le _)
  have typed := (out r hr).1
  rw [entw,List.getElem!_eq_getElem?_getD,h,Option.getD_some] at typed
  obtain ⟨loc,inc,sz⟩ := TreeProof.out_ok typed
  obtain ⟨ack,inb,demand⟩ := wait host hh
  obtain ⟨s,t⟩ := short_entries q mem host hh
  simp only [Nat.sub_zero, initial, hosts, List.getElem_map,eq] at hw
  have small : (timer q ns).hosts.val.length ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact Nat.le_refl 8
  have compact : CompactEntry w := compact_call computeRun small (base + r) (by omega) _ hw _ rfl
  have covered : ∀ k ∈ keysOf w.1 ++ keysOf w.2.1, known k := by rw [loc,inc]; exact all host hh
  rw [← loc] at ack
  rw [← inc] at inb
  refine ⟨hk, ?_, ix, ?_, w, ?_, covered, ack, inb, ?_, ?_, sz.trans demand, ?_⟩
  · simp [ids, show scenario.compile.StageKey.Compute (ordOf q.name) (u32 r) ∈ canonical from hk]
  · rw [ix]; exact lookup r host h
  · rw [ix]; exact hw
  · exact inline_of_short ids_ok compact.1 (fun k h => covered k (List.mem_append_left _ h))
      (by rw [loc,List.length_map]; exact s) ack
  · exact inline_of_short ids_ok compact.2 (fun k h => covered k (List.mem_append_right _ h))
      (by rw [inc,List.length_map,List.length_map]; exact t) inb
  · rw [inc,sz]
    constructor
    · generalize (entryModel P depth q host).2 = ls at t ⊢
      match ls with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => simp at t
    · simp only [List.map_map, Function.comp_def, isum]
      exact congrArg List.sum (List.map_congr_left (bytes host hh))

/-- A chain of three real calls on the same vector, retaining the
incoming prefix and each earlier timer block. -/
structure Timed (x : Capture) (before : Flows) : Prop where
  initial : before.val.length = 96
  calls : ∃ a b c,
    TimerRun x beginGroup 2000 96 beginEntry before a ∧
    TimerRun x middleGroup 1000 104 middleEntry a b ∧
    TimerRun x outGroup 1500 112 outEntry b c ∧
    c.val.length = 120 ∧ (∀ j < before.val.length, c.val[j]? = before.val[j]?)

theorem timed (before : Flows) (h : before.val.length = 96) : Timed captured before := by
  obtain ⟨a,ha⟩ := append (q := beginGroup) (ns := 2000) (entry := beginEntry)
    (by simp) h (by decide) begin_known begin_ids begin_entries_known begin_waits begin_bytes begin_table
  obtain ⟨b,hb⟩ := append (q := middleGroup) (ns := 1000) (entry := middleEntry)
    (base := 104) (by simp) ha.size (by decide) middle_known middle_ids middle_entries_known
    middle_waits middle_bytes middle_table
  obtain ⟨c,hc⟩ := append (q := outGroup) (ns := 1500) (entry := outEntry)
    (base := 112) (by simp) hb.size (by decide) out_known out_ids out_entries_known
    out_waits out_bytes out_table
  refine ⟨h,a,b,c,ha,hb,hc,hc.size,?_⟩
  intro j hj
  rw [hc.retained j (by rw [hb.size]; omega), hb.retained j (by rw [ha.size]; omega),
    ha.retained j hj]

end RecursiveGroups
