import Proof.Pfc.ValidatedObserve

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.control

variable {T A : Type} {ops : Timeline T} (db : Tables ops)
  {lookup : Arrival A} {ctx : A} {src dst : T}

def available (first : U64) (s : T) (n : NodeId) : U64 :=
  (db.busy s n).getD first

def Chronological (events : List Event) : Prop :=
  events.Pairwise fun a b => a.key.time_ns.val ≤ b.key.time_ns.val

private theorem advance (r : Routes) (e : Event) (xs : List Event) (first : U64)
    (finish : ∀ n, db.busy dst n =
      if EventProof.kind e.kind = .txComplete ∧ n = e.target
      then some e.key.time_ns else db.busy src n)
    (owner : NodeId) (h : (available db first src owner).val ≤ e.key.time_ns.val) :
    free (available db first src owner).val owner.val ((e :: xs).map r.row) =
      free (available db first dst owner).val owner.val (xs.map r.row) := by
  have same : e.target.val = owner.val ↔ owner = e.target := by
    rw [UScalar.eq_equiv, eq_comm]
  unfold available at *
  simp only [free, List.map_cons, List.filter_cons, Routes.row, EventProof.wire,
    Bool.and_eq_true, beq_iff_eq, same, finish]
  split <;> simp [EventProof.key, max_eq_right h]

/-- Every occurrence in the pending event list, including a duplicate
time/size pair, reaches the M9 fold exactly once. A completion records
the end of the service already occupying the port. -/
theorem collected (r : Routes) (k : Key) (first : U64) (events : Slice Event)
    (reads : ∀ e ∈ events.val, r.reads lookup ctx e)
    (sorted : Chronological events.val) (i : Usize) {src : T} {w : Window}
    (cell : db.slot src k = some w)
    (early : ∀ n e, e ∈ events.val.drop i.val → (available db first src n).val ≤ e.key.time_ns.val)
    (run : check_loop1 lookup ops events ctx src i = ok dst) :
    (∀ n, (available db first dst n).val =
      free (available db first src n).val n.val ((events.val.drop i.val).map r.row)) ∧
    ∃ v, db.slot dst k = some v ∧
      (samples r k (events.val.drop i.val)).foldlM (fun a x => a.arrival x.1 x.2) w = ok v := by
  rw [check_loop1] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  · rename_i more
    obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    let e := events.val[i.val]
    let tail := events.val.drop next.val
    have decomp : events.val.drop i.val = e :: tail := by
      rw [List.drop_eq_getElem_cons more, show tail = events.val.drop (i.val + 1) by rw [← succ]]
    have chronological : Chronological (e :: tail) := by
      rw [← decomp]
      exact List.Pairwise.drop sorted
    have row := at_index (xs := events) (i := i) (List.getElem?_eq_getElem more)
    simp only [row, bind_ok] at run
    obtain ⟨mid, update, run⟩ := bound run
    simp only [inc, bind_ok] at run
    obtain ⟨finish, v, updated, consumed⟩ :=
      observed db r k e w (reads e (List.getElem_mem more)) cell update
    rw [decomp] at early ⊢
    have before : ∀ n x, x ∈ tail → (available db first mid n).val ≤ x.key.time_ns.val := by
      intro n x hx
      unfold available
      rw [finish]
      split
      · exact (List.pairwise_cons.mp chronological).1 x hx
      · exact early n x (.tail _ hx)
    obtain ⟨endTimes, final, entry, processed⟩ := collected r k first events reads sorted next
      updated before run
    refine ⟨?_, final, entry, ?_⟩
    · intro n
      rw [advance db r _ _ _ finish n (early n e (.head _))]
      exact endTimes n
    · simp only [samples, List.filter_cons]
      split
      · rename_i hit
        rw [ite_eq_left hit] at consumed
        simp only [List.map_cons, List.foldlM_cons, consumed, bind_tc_ok]
        exact processed
      · rename_i miss
        rw [ite_eq_right miss] at consumed
        rw [ok.injEq.mp consumed]
        exact processed
  · rename_i stop
    rw [← ok.injEq.mp run, List.drop_eq_nil_of_le (Nat.le_of_not_lt stop)]
    exact ⟨fun _ => rfl, w, cell, rfl⟩
termination_by events.val.length - i.val
decreasing_by omega

/-- Success of the full ordered sweep entails success on each present
window, including those after the first entry in the sparse map. -/
theorem evaluated (first : U64) (links : Slice LinkDescriptor) (k : Key)
    (controlled : LinkDescriptor) (w : Window)
    (link : links.val[k.2.1.val]? = some controlled)
    {src : T} (cell : db.slot src k = some w)
    (run : check_loop2 ops src links first = ok (none, dst)) :
    w.ordered controlled (available db first src k.1)
      (available db first src controlled.source) = ok true := by
  rw [check_loop2] at run
  obtain ⟨⟨maybe, next⟩, pop, run⟩ := bound run
  cases maybe with
  | none => simp [db.popEmpty _ _ pop] at cell
  | some pair =>
    obtain ⟨⟨n, l, p⟩, window⟩ := pair
    obtain ⟨found, decrease, busy, keep⟩ := db.pop _ _ _ _ pop
    simp only [uncurry, lift, bind_ok] at run
    obtain ⟨forward, readLink, run⟩ := bound run
    obtain ⟨down, atDown, run⟩ := bound run
    obtain ⟨up, atUp, run⟩ := bound run
    obtain ⟨passes, verdict, run⟩ := bound run
    split at run
    · rename_i yes
      by_cases equal : k = (n, l, p)
      · subst k
        have : window = w := Option.some.inj (found.symm.trans cell)
        subst window
        have same := read readLink
        have inRange := (List.getElem?_eq_some_iff.mp link).choose
        change l.val < links.val.length at inRange
        rw [widen_link l (by scalar_tac)] at same
        have : forward = controlled := Option.some.inj (same.symm.trans link)
        subst forward
        rw [db.completion _ _ _ atDown, db.completion _ _ _ atUp, busy, yes] at verdict
        have unwrap (x : Option U64) : core.option.Option.unwrap_or x first = x.getD first := by
          cases x <;> rfl
        simpa only [available, unwrap] using verdict
      · have checked := evaluated first links k controlled w link
          ((keep k equal).trans cell) run
        simpa only [available, busy] using checked
    · simp at run
termination_by db.size src
decreasing_by assumption

end PfcControl.Validated
