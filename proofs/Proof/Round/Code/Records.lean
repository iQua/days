import Proof.Round.Shipped
import Proof.Round.Code.Small

/-! # The records of an outbox go into the batches

At the end of the turns of an LP, `place_telemetry` puts each record of the outbox into the batch for the owner of its LP. The messages of these
records are in the batches already (`Filled.loaded`). -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)

variable {p : cpu.StaticPlacement}

/-- Worker `i` owns the LP that the record goes to. -/
def Goes (p : cpu.StaticPlacement) (i : Nat) (m : scalar.hpcc.OutboundHpccInt) : Prop := ∃ o t, cpu.rounds.owner_of p m.target = ok (.Ok (o, t)) ∧ o.val = i

noncomputable instance (i : Nat) : DecidablePred (Goes p i) := fun _ => Classical.propDecidable _

/-- The batches of `o'` are those of `o`, each with the records `ms` for its owner. -/
structure Loaded (p : cpu.StaticPlacement) (ms : List scalar.hpcc.OutboundHpccInt) (o o' : cpu.rounds.Outgoing) : Prop where
  len : o'.batches.val.length = o.batches.val.length
  batch : ∀ i b', o'.batches.val[i]? = some b' → ∃ b, o.batches.val[i]? = some b ∧ b'.envelopes = b.envelopes ∧ RoundProof.sprayed b' = RoundProof.sprayed b ∧
    (telemetry b').Perm (telemetry b ++ ms.filter fun m => Goes p i m)
  spare : o'.spare = o.spare
  least : o'.least_ns = o.least_ns

/-- **`place_telemetry` empties the outbox into the batches.** -/
theorem placed_telemetry : ∀ {b : cpu.rounds.Buffers} {o o' : cpu.rounds.Outgoing} {cs ts v}, cpu.rounds.place_telemetry_loop b p o = ok (.Ok (), cs, ts, v, o') →
    cs = b.children ∧ ts = b.superseded ∧ v.val = [] ∧ Loaded p b.hpcc.val o o' := by
  intro b
  generalize size : b.hpcc.val.length = k
  induction k generalizing b with
  | zero =>
    intro o o' cs ts v run
    rw [cpu.rounds.place_telemetry_loop.eq_def] at run
    obtain ⟨⟨q, u⟩, pop, run⟩ := bound run
    cases q with
    | some t => rw [popped pop] at size; simp at size
    | none =>
      cases same run
      obtain ⟨a, b'⟩ := popped_none pop
      exact ⟨rfl, rfl, b', rfl, fun i b here => ⟨b, here, rfl, rfl, by rw [a]; simp⟩, rfl, rfl⟩
  | succ k ih =>
    intro o o' cs ts v run
    rw [cpu.rounds.place_telemetry_loop.eq_def] at run
    obtain ⟨⟨q, u⟩, pop, run⟩ := bound run
    cases q with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some m =>
    have split := popped pop
    obtain ⟨r, own, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok t =>
    obtain ⟨i, slot⟩ := t
    cases same branch
    obtain ⟨⟨sd, back⟩, make, run⟩ := bound run
    obtain ⟨v₁, push, run⟩ := bound run
    dsimp only at run
    obtain ⟨b₁, here, spray, hpcc, back⟩ := side_is make
    obtain ⟨batches, spare, least⟩ := back { sd with hpcc := v₁ }
    obtain ⟨a, d, nil, L⟩ := ih (b := { b with hpcc := u }) (by rw [split] at size; simpa using size) run
    refine ⟨a, d, nil, L.len.trans (by rw [batches]; simp), fun j b' at' => ?_, L.spare.trans spare, L.least.trans least⟩
    obtain ⟨b₂, there, env, choices, records⟩ := L.batch j b' at'
    have inside := (List.getElem?_eq_some_iff.mp here).1
    rw [batches] at there
    rw [split, List.filter_append]
    by_cases mine : i.val = j
    · subst mine
      rw [List.getElem?_set_self inside] at there
      cases there
      refine ⟨b₁, here, env, choices.trans (by unfold RoundProof.sprayed; exact spray), records.trans ?_⟩
      rw [List.filter_cons_of_pos (by simpa using ⟨i, slot, own, rfl⟩), List.filter_nil]
      have : telemetry { b₁ with side := some { sd with hpcc := v₁ } } = telemetry b₁ ++ [m] := by
        change v₁.val = _
        rw [push_is push, hpcc]; rfl
      rw [this, List.append_assoc]
      exact List.perm_append_comm.append_left _
    · rw [List.getElem?_set_ne mine] at there
      refine ⟨b₂, there, env, choices, records.trans ?_⟩
      rw [List.filter_cons_of_neg (by
        rintro no
        obtain ⟨o₁, t₁, own', eq⟩ := of_decide_eq_true no
        cases same (own.symm.trans own'); exact mine eq), List.filter_nil, List.append_nil]

end RoundCode
