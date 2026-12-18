import Proof.EcmpRoute.Image

namespace EcmpRouteProof
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private VerifiedFabric VerifiedFabric.hostLp VerifiedFabric.linkByEndpoints
  ExpectedHop ExpectedHop.mk ExpectedHop.linkId ExpectedHop.senderLp ExpectedHop.remoteTargetLp
  materializeHops materializeHops.pairs from LeanGuard.Days.EcmpEventLog

def declaredLink (f : VerifiedFabric) (e : Edge) : Option LinkDecl :=
  (VerifiedFabric.linkByEndpoints f).get? e

def routeIds (hops : Array ExpectedHop) : List Nat := hops.toList.map ExpectedHop.linkId

def renderedHop (links : Array LinkDecl) (dstLp i : Nat) : ExpectedHop :=
  if h : i < links.size then
    let cur := links[i]
    let next := if hn : i + 1 < links.size then links[i + 1].sendingLp else dstLp
    ExpectedHop.mk cur.linkId cur.sendingLp next
  else ExpectedHop.mk 0 0 0

theorem render_ids (links : Array LinkDecl) (dstLp : Nat) :
    ((List.range links.size).map (renderedHop links dstLp)).map ExpectedHop.linkId =
      links.toList.map LinkDecl.linkId := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have bound : i < links.size := by simpa using hj
  simp [renderedHop, bound]

private theorem option_bind {α β : Type} (x : Except String α) (f : α → Except String β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by
  cases x <;> rfl

private theorem collect {α β : Type} (xs : List α) (init : Array β)
    (step : α → Array β → Except String (ForInStep (Array β))) (read : α → Option β)
    (hf : ∀ x ∈ xs, ∀ acc, (step x acc).toOption =
      (read x).map (fun y => .yield (acc.push y))) :
    (forIn xs init step).toOption =
      (xs.mapM read).map (fun ys => (init.toList ++ ys).toArray) := by
  induction xs generalizing init with
  | nil => simp [Except.toOption, Pure.pure, Except.pure]
  | cons x xs ih =>
    rw [List.forIn_cons, option_bind, hf x List.mem_cons_self, List.mapM_cons]
    cases h : read x with
    | none => simp
    | some b =>
      have rest := ih (init.push b) (fun y mem => hf y (List.mem_cons_of_mem x mem))
      simp only [Option.map_some, Option.bind_some, rest]
      cases xs.mapM read <;> simp

private theorem collect_range {β : Type} (n : Nat) (init : Array β)
    (step : Nat → Array β → Except String (ForInStep (Array β))) (read : Nat → β)
    (hf : ∀ i, i < n → ∀ acc, step i acc = .ok (.yield (acc.push (read i)))) :
    (forIn (List.range n) init step).toOption =
      some ((init.toList ++ (List.range n).map read).toArray) := by
  have lift (xs : List Nat) : xs.mapM (fun i => some (read i)) = some (xs.map read) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, ih]
  rw [collect _ _ step (fun i => some (read i)), lift]
  · rfl
  · intro x mem acc
    rw [hf x (List.mem_range.mp mem)]
    rfl

theorem materialize (f : VerifiedFabric) (src dst : Nat) (switches : List Nat)
    (lp : Nat) (target : (VerifiedFabric.hostLp f).get? dst = some lp) :
    (materializeHops f src dst switches).toOption =
      ((materializeHops.pairs ([.host src] ++ switches.map Endpoint.switch ++ [.host dst])).mapM
        (declaredLink f)).map (fun links =>
          ((List.range links.length).map (renderedHop links.toArray lp)).toArray) := by
  simp only [materializeHops, option_bind]
  rw [collect _ _ _ (declaredLink f)]
  · cases lookup : (materializeHops.pairs
        ([.host src] ++ switches.map Endpoint.switch ++ [.host dst])).mapM (declaredLink f) with
    | none => rfl
    | some links =>
      simp only [Option.map_some, Option.bind_some, List.nil_append, target,
        option_bind]
      rw [collect_range _ _ _ (renderedHop links.toArray lp)]
      · simp [Except.toOption, Pure.pure, Except.pure]
      · intro i hi acc
        simp at hi
        simp [hi, renderedHop, Pure.pure, Except.pure]
  · rintro ⟨u,v⟩ _ acc
    unfold declaredLink
    cases (VerifiedFabric.linkByEndpoints f).get? (u, v) <;> rfl

theorem materialized_ids (f : VerifiedFabric) (src dst : Nat) (switches : List Nat)
    (lp : Nat) (target : (VerifiedFabric.hostLp f).get? dst = some lp) :
    (materializeHops f src dst switches).toOption.map routeIds =
      ((materializeHops.pairs ([.host src] ++ switches.map Endpoint.switch ++ [.host dst])).mapM
        (declaredLink f)).map (List.map LinkDecl.linkId) := by
  rw [materialize f src dst switches lp target]
  cases (materializeHops.pairs
      ([.host src] ++ switches.map Endpoint.switch ++ [.host dst])).mapM (declaredLink f) with
  | none => rfl
  | some links =>
    simpa [routeIds] using congrArg some (render_ids links.toArray lp)

end EcmpRouteProof
