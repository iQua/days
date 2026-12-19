import Proof.Pfc.SwitchBalance

/-! Lift a single threshold update to the table. Both the address and
the priority are part of the frame condition. -/

namespace PfcControl.Switch

open Aeneas.Std RustTime.event RustTime.image SwitchRole
open LeanGuard.Days.LinkReplay (Monitor)

def cell (ms : Meters) (link : Option LinkId) (p : Usize) (h : p.val < 8) : Option Monitor :=
  Threshold.selected (lookup ms link) p h

def Healthy (ms : Meters) (q : List Traffic) : Prop :=
  ∀ link p h, ∀ m ∈ cell ms (some link) p h,
    Threshold.Valid m ∧ (m.xoff ≠ 0 → m.occupancy = waitingBytes q link.val p.val)

structure Pressure (ms ms' : Meters) (link : Option LinkId) (p : Usize)
    (h : p.val < 8) (actual : Threshold.Signals) (u : Threshold.Update) : Prop where
  write : ms'.val = replaced ms link (lookup ms' link)
  output : Threshold.Output (lookup ms link) (lookup ms' link) p h actual u
  other : ∀ l, link ≠ l → lookup ms' l = lookup ms l

variable {ms ms' : Meters} {link : Option LinkId} {p : Usize} {h : p.val < 8}
  {actual : Threshold.Signals} {u : Threshold.Update} {q : List Traffic}

theorem Healthy.valid (good : Healthy ms q) (l : Option LinkId) (p : Usize) (h : p.val < 8) :
    ∀ m ∈ cell ms l p h, Threshold.Valid m := by
  cases l with
  | some l => exact fun m hm => (good l p h m hm).1
  | none =>
    intro m hm
    cases eq : lookup ms none with
    | none => simp [cell, Threshold.selected, eq] at hm
    | some i => cases (lookup_link (x := i) eq).2

private theorem read_after {entry : Option PfcIngressState}
    (write : ms'.val = replaced ms link entry)
    (output : Threshold.Output (lookup ms link) entry p h actual u) (other : Option LinkId) :
    lookup ms' other = if link = other then entry else lookup ms other := by
  have changed := output.write
  cases recEq : u.record with
  | none =>
    rw [recEq] at changed
    change entry = lookup ms link at changed
    obtain ⟨back, _, same, effect⟩ := monitor_refines ms link
    rw [changed, ← effect, same] at write
    rw [show ms' = ms by rw [Slice.eq_iff]; exact write, changed]
    split <;> simp_all only
  | some _ =>
    rw [recEq] at changed
    obtain ⟨x, d, g, before, after⟩ := changed
    cases pos : address ms link with
    | none => simp [lookup, pos] at before
    | some j =>
      obtain ⟨bound, source⟩ := located pos
      have value : ms.val[j] = x := by
        simpa [lookup, pos, List.getElem?_eq_getElem bound] using before
      subst x
      simp only [replaced, pos, after] at write
      have keys : (ms'.val.map (fun i => i.controlled_link.val)) =
          ms.val.map (fun i => i.controlled_link.val) := by
        rw [write, List.map_set]
        have eq := List.set_getElem_self («as» := ms.val.map (fun i => i.controlled_link.val))
          (i := j) (by simpa using bound)
        rw [List.getElem_map] at eq
        exact eq
      have stable : address ms' other = address ms other := by simp only [address, keys]
      rw [lookup, stable, write, after]
      split
      · rename_i same
        rw [← same, pos]
        simp [bound]
      · rename_i diff
        cases alt : address ms other with
        | none => simp [lookup, alt]
        | some k =>
          have ne : j ≠ k := by
            rintro rfl
            exact diff (source.trans (located alt).choose_spec.symm)
          simp [lookup, alt, List.getElem?_set_ne ne]

theorem Pressure.of_write {entry : Option PfcIngressState}
    (write : ms'.val = replaced ms link entry)
    (output : Threshold.Output (lookup ms link) entry p h actual u) :
    Pressure ms ms' link p h actual u := by
  have read := read_after write output
  have eq : lookup ms' link = entry := by simpa using read link
  exact ⟨by rwa [eq], by rwa [eq], fun l ne => by simpa [ne] using read l⟩

theorem Pressure.elsewhere (update : Pressure ms ms' link p h actual u)
    (l : Option LinkId) (r : Usize) (bound : r.val < 8)
    (diff : link ≠ l ∨ p.val ≠ r.val) :
    cell ms' l r bound = cell ms l r bound := by
  by_cases same : link = l
  · subst l
    have distinct := diff.resolve_left (not_not.mpr rfl)
    have changed := update.output.write
    cases recEq : u.record with
    | none =>
      rw [recEq] at changed
      change lookup ms' link = lookup ms link at changed
      rw [cell, changed]; rfl
    | some _ =>
      rw [recEq] at changed
      obtain ⟨x, d, g, before, after⟩ := changed
      simp only [cell, after, before, Threshold.selected, Option.map_some, Threshold.monitor,
        Array.set_val_eq, List.getElem_set_ne distinct]
  · rw [cell, update.other _ same]; rfl

def Change (before after : Option Monitor) (added removed : Nat) : Prop :=
  ∀ m ∈ after, m.xoff ≠ 0 → ∃ old ∈ before, old.xoff ≠ 0 ∧
    m.occupancy + removed = old.occupancy + added

variable {x : Traffic} {q' : List Traffic} {a b : Nat}

theorem Pressure.preserve (step : Pressure ms ms' link p h actual u)
    (good : Healthy ms q) (balance : Delta q q' x a b)
    (source : x.incoming = link.map UScalar.val) (priority : x.priority = p.val)
    (amount : Change (cell ms link p h) u.state a b) : Healthy ms' q' := by
  intro l r bound m mem
  have bytes := balance.class_bytes l.val r.val
  rw [matchesClass, source, priority] at bytes
  by_cases matchLane : link = some l ∧ p.val = r.val
  · obtain ⟨rfl, eq⟩ := matchLane
    obtain rfl := UScalar.eq_of_val_eq eq
    simp only [Option.map_some, beq_self_eq_true, Bool.and_true, ite_true] at bytes
    rw [cell, step.output.state] at mem
    refine ⟨step.output.valid m mem, fun on => ?_⟩
    obtain ⟨old, present, enabled, charge⟩ := amount m mem on
    rw [(good l p h old present).2 enabled] at charge
    omega
  · have distinct : link.map UScalar.val = some l.val → p.val ≠ r.val := by
      intro eq same
      cases link with
      | none => contradiction
      | some k => exact matchLane ⟨congrArg some (UScalar.eq_of_val_eq (Option.some.inj eq)), same⟩
    rw [step.elsewhere _ _ _ (not_and_or.mp matchLane)] at mem
    have away : ¬(link.map UScalar.val = some l.val ∧ p.val = r.val) :=
      fun hit => distinct hit.1 hit.2
    simp only [Bool.and_eq_true, beq_iff_eq, ite_eq_right away, Nat.add_zero] at bytes
    rw [bytes]
    exact good l r bound m mem

theorem arrival_charge {ε : Type} {t : Threshold.Trigger} {prior : Option Monitor}
    {policy : Except ε LeanGuard.Days.Semantics.Aqm.Action} {res : Threshold.Arrival}
    (step : Threshold.arrive t prior policy = .ok res) :
    Change prior res.update.state (if admitted res then t.bytes else 0) 0 := by
  unfold Threshold.arrive at step
  split at step
  · cases step
    exact fun m hm hon => ⟨m, hm, hon, rfl⟩
  cases policy with
  | error => cases step
  | ok action =>
    cases step
    cases prior with
    | none => exact fun _ hm => by cases hm
    | some old =>
      by_cases off : old.xoff = 0
      · simp [Change, off]
      cases action <;> simp [admitted, Threshold.change, off, Change]

theorem drain_charge {t : Threshold.Trigger} {prior : Option Monitor}
    (step : Threshold.drain t prior = some u) :
    Change prior u.state 0 t.bytes := by
  cases prior with
  | none => cases step; exact fun _ hm => by cases hm
  | some old =>
    simp only [Threshold.drain] at step
    split at step
    · cases step
      simp_all [Change]
    split at step
    · cases step
      simp only [Change, Threshold.change, Option.mem_def, Option.some.injEq]
      rintro _ rfl on
      exact ⟨_, rfl, on, Nat.sub_add_cancel (by assumption)⟩
    contradiction

end PfcControl.Switch
