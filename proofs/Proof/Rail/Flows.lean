import Proof.Rail.Message

/-! Every flow of a workload in order: routed flows take ports and get both routes, the others
get none. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

/-- The flows as the router reads them: a count, a routed flag and the endpoints. -/
structure View {F : Type} (FI : scenario.compile.routes.Flows F) (flows : F) (n : Usize)
    (rt : Nat → Bool) (ep : Nat → U64 × U64) : Prop where
  count : FI.count flows = ok n
  routed : ∀ i : Usize, i.val < n.val → FI.routed flows i = ok (rt i.val)
  source : ∀ i : Usize, i.val < n.val → FI.source flows i = ok (ep i.val).1
  target : ∀ i : Usize, i.val < n.val → FI.target flows i = ok (ep i.val).2

/-- The specification's input: each flow's endpoints if it crosses the fabric. -/
def messages (n : Nat) (rt : Nat → Bool) (ep : Nat → U64 × U64) : List (Option (Nat × Nat)) :=
  (List.range n).map fun i => if rt i then some ((ep i).1.val, (ep i).2.val) else none

private theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

private theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

private theorem residual {T : Type} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame scenario.compile.routes.Refusal) (.Err .Endpoint) =
      ok (.Err .Endpoint) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

private theorem messages_drop (n : Nat) (rt : Nat → Bool) (ep : Nat → U64 × U64) (i : Nat)
    (hi : i < n) :
    (messages n rt ep).drop i =
      (if rt i then some ((ep i).1.val, (ep i).2.val) else none) :: (messages n rt ep).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [messages]; omega)]
  simp [messages]

/-- A sink that accepts the routes of every flow index below `n` (the shipped slice has one
descriptor per flow). -/
def Accepts {R I : Type} (RI : scenario.compile.routes.Routed R I) (n : Usize) : Prop :=
  ∀ r i a b, i.val < n.val → ∃ r', RI.set r i a b = ok r'

/-- Hand routes to the sink in order. -/
def run {R I : Type} (RI : scenario.compile.routes.Routed R I) :
    R → List (Usize × alloc.vec.Vec I × alloc.vec.Vec I) → Result R
  | r, [] => ok r
  | r, (i, a, b) :: rest => do
    let r' ← RI.set r i a b
    run RI r' rest

/-- The routed flows of a sequence starting at flow `start`, with their specified links. -/
def routedCalls (start : Nat) :
    List (Option (Nat × Nat)) → List (List (Node × Node) × List (Node × Node)) →
      List (Nat × (List (Node × Node) × List (Node × Node)))
  | some _ :: ms, r :: rs => (start, r) :: routedCalls (start + 1) ms rs
  | none :: ms, _ :: rs => routedCalls (start + 1) ms rs
  | _, _ => []

/-- A call to the sink: its flow index and the links of its two routes. -/
def Call {I : Type} (id : scenario.ids.LinkKey → I) (c : Usize × alloc.vec.Vec I × alloc.vec.Vec I)
    (s : Nat × (List (Node × Node) × List (Node × Node))) : Prop :=
  c.1.val = s.1 ∧ Emits id c.2 s.2

theorem loop_refines {F O L R I : Type} (FI : scenario.compile.routes.Flows F)
    (OI : scenario.compile.routes.Ordinals O) (LI : scenario.compile.routes.Links L I)
    (RI : scenario.compile.routes.Routed R I)
    {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (flows : F) (n : Usize)
    (hr : Accepts RI n) (rt : Nat → Bool) (ep : Nat → U64 × U64) (hv : View FI flows n rt ep)
    (read : O → U64 → U64 → U64) (ht : Table OI read) (links : L) (id : scenario.ids.LinkKey → I)
    (hl : Lookup LI links id (Wired f)) (index : Usize) (hi : index.val ≤ n.val) (routed : R) (o : O)
    (T : Counts) (hT : Holds read o T) :
    match f.routes T ((messages n.val rt ep).drop index.val) with
    | some (rs, T') => ∃ calls o' r', scenario.compile.routes.simai_loop FI OI LI RI flows o links
        routed p n index = ok (.Ok (), o', r') ∧ run RI routed calls = ok r' ∧ Holds read o' T' ∧
        List.Forall₂ (Call id) calls (routedCalls index.val ((messages n.val rt ep).drop index.val) rs)
    | none => ∃ o' r', scenario.compile.routes.simai_loop FI OI LI RI flows o links routed p n
        index = ok (.Err .Endpoint, o', r') := by
  rw [scenario.compile.routes.simai_loop.eq_def]
  by_cases lt : index.val < n.val
  · have lt' : index < n := by scalar_tac
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := n.hBounds; scalar_tac))
    simp at i1v
    have dec : n.val - i1.val < n.val - index.val := by omega
    rw [messages_drop _ _ _ _ lt, ← i1v]
    have r := hv.routed index lt
    cases hrt : rt index.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Fabric.routes]
      have ih := loop_refines FI OI LI RI h flows n hr rt ep hv read ht links id hl i1 (by omega)
        routed o T hT
      cases hrest : f.routes T ((messages n.val rt ep).drop i1.val) with
      | none =>
        rw [hrest] at ih
        obtain ⟨o', r', run⟩ := ih
        refine ⟨o', r', ?_⟩
        simp only [lt', ↓reduceIte, r, hrt, Bool.false_eq_true, bind_ok, hi1, run]
      | some res =>
        obtain ⟨rs, T'⟩ := res
        rw [hrest] at ih
        obtain ⟨calls, o', r', loop, hrun, hT', fw⟩ := ih
        refine ⟨calls, o', r', ?_, hrun, hT', ?_⟩
        · simp only [lt', ↓reduceIte, r, hrt, Bool.false_eq_true, bind_ok, hi1, loop]
        · simp only [routedCalls]
          rw [i1v] at fw ⊢
          exact fw
    | true =>
      simp only [↓reduceIte, Fabric.routes]
      have e := hv.source index lt
      have e2 := hv.target index lt
      have msg := message_refines OI LI h read ht o T hT links id hl (ep index.val).1
        (ep index.val).2
      split at msg
      · rename_i inside
        simp only [inside, and_self, ↓reduceIte]
        obtain ⟨⟨a, b⟩, o1, hm, hT1, em⟩ := msg
        obtain ⟨r1, hr1⟩ := hr routed index a b lt
        have ih := loop_refines FI OI LI RI h flows n hr rt ep hv read ht links id hl i1 (by omega)
          r1 o1 _ hT1
        cases hrest : f.routes (T.bump ((ep index.val).1.val, (ep index.val).2.val))
            ((messages n.val rt ep).drop i1.val) with
        | none =>
          rw [hrest] at ih
          obtain ⟨o', r', run⟩ := ih
          refine ⟨o', r', ?_⟩
          simp [lt', r, hrt, e, e2, hm, branch_ok, hr1, hi1, run]
        | some res =>
          obtain ⟨rs, T'⟩ := res
          rw [hrest] at ih
          obtain ⟨calls, o', r', loop, hrun, hT', fw⟩ := ih
          refine ⟨(index, a, b) :: calls, o', r', ?_, ?_, hT', ?_⟩
          · simp [lt', r, hrt, e, e2, hm, branch_ok, hr1, hi1, loop]
          · simp only [run, hr1, bind_ok, hrun]
          · simp only [routedCalls]
            rw [i1v] at fw ⊢
            exact List.Forall₂.cons ⟨rfl, em⟩ fw
      · rename_i outside
        simp only [outside, ↓reduceIte]
        refine ⟨o, routed, ?_⟩
        simp [lt', r, hrt, e, e2, msg, branch_err, residual]
  · have ge : ¬ index < n := by scalar_tac
    have eq : index.val = n.val := by omega
    have drop : (messages n.val rt ep).drop index.val = [] := by
      rw [eq]; simp [messages]
    rw [drop]
    simp only [Fabric.routes]
    refine ⟨[], o, routed, by simp only [ge, ↓reduceIte], rfl, hT, ?_⟩
    simp [routedCalls]
termination_by n.val - index.val
decreasing_by all_goals exact dec

/-- Off the rail fabric the SimAI policy is refused, and no port is taken. -/
theorem simai_not_rail {F O L R I : Type} (FI : scenario.compile.routes.Flows F)
    (OI : scenario.compile.routes.Ordinals O) (LI : scenario.compile.routes.Links L I)
    (RI : scenario.compile.routes.Routed R I) (profile : topos.build.TopologyProfile)
    (hp : ∀ p, profile ≠ .Rail p) (flows : F) (o : O) (links : L) (routed : R) :
    scenario.compile.routes.simai FI OI LI RI profile flows o links routed =
      ok (.Err .NotRail, o, routed) := by
  cases profile with
  | Rail p => exact absurd rfl (hp p)
  | _ => rfl

/-- On an admitted rail fabric, the SimAI routes of a whole workload: each routed flow, in
order, hands the sink exactly the specification's links, or the workload is refused when a
routed endpoint is not a GPU. The port counts continue from `T` and end at the specification's
counts. -/
theorem simai_rail {F O L R I : Type} (FI : scenario.compile.routes.Flows F)
    (OI : scenario.compile.routes.Ordinals O) (LI : scenario.compile.routes.Links L I)
    (RI : scenario.compile.routes.Routed R I)
    {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f) (flows : F) (n : Usize)
    (hr : Accepts RI n) (rt : Nat → Bool) (ep : Nat → U64 × U64) (hv : View FI flows n rt ep)
    (read : O → U64 → U64 → U64) (ht : Table OI read) (o : O) (T : Counts) (hT : Holds read o T)
    (links : L) (id : scenario.ids.LinkKey → I) (hl : Lookup LI links id (Wired f)) (routed : R) :
    match f.routes T (messages n.val rt ep) with
    | some (rs, T') => ∃ calls o' r', scenario.compile.routes.simai FI OI LI RI (.Rail p) flows o
        links routed = ok (.Ok (), o', r') ∧ run RI routed calls = ok r' ∧ Holds read o' T' ∧
        List.Forall₂ (Call id) calls (routedCalls 0 (messages n.val rt ep) rs)
    | none => ∃ o' r', scenario.compile.routes.simai FI OI LI RI (.Rail p) flows o links routed =
        ok (.Err .Endpoint, o', r') := by
  have loop := loop_refines FI OI LI RI h flows n hr rt ep hv read ht links id hl 0#usize
    (by simp) routed o T hT
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at loop
  have red : scenario.compile.routes.simai FI OI LI RI (.Rail p) flows o links routed =
      scenario.compile.routes.simai_loop FI OI LI RI flows o links routed p n 0#usize := by
    simp [scenario.compile.routes.simai, hv.count]
  rw [red]
  exact loop

end RailProof
