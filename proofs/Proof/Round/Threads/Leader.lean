import Proof.Round.Threads.Worker0
import Proof.Round.Threads.Worker1

/-! # The coordinator runs

Lean evaluates `coordinate` for the replies of the two workers: two rounds, and the end. In each round the reply of worker 1 comes first. -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

set_option maxHeartbeats 40000000

abbrev Reply := cpu.rounds.Reply (cpu.CpuLp Lists.L Lists.L)

/-- What the coordinator will receive, what it sent and what it received. -/
structure Desk where
  comes : List Reply
  told : List (Usize × cpu.rounds.Command)
  took : List Reply

/-- The channels of the coordinator, with a clock that stands still. -/
def desk : cpu.rounds.CoordinatorLinks Desk (cpu.CpuLp Lists.L Lists.L) where
  command t w a := ok (true, { t with told := t.told ++ [(w, a)] })
  next t := match t.comes with
    | [] => ok (none, t)
    | a :: l => ok (some a, { t with comes := l, took := t.took ++ [a] })
  now t := ok (0#u64, t)
  completed t _ _ _ := ok t

noncomputable def replies₂ : List Reply := [.Finished report₁, .Finished report₀]
noncomputable def replies₁ : List Reply := .Round reply₃ :: .Round reply₁ :: replies₂
noncomputable def replies₀ : List Reply := .Round reply₂ :: .Round reply₀ :: replies₁
/-- All replies, in the order in which they come. -/
noncomputable abbrev replies : List Reply := .Ready 0#usize (some 13000#u64) :: .Ready 1#usize (some 13000#u64) :: replies₀

/-- The coordinator before the first reply. -/
def leads : cpu.rounds.Coordinator (cpu.CpuLp Lists.L Lists.L) :=
  ⟨v [none, none], v [0#u64, 0#u64], v [false, false], 0#u64, none, 0#u64, 0#u64, v [],
    ⟨0#u64, 0#u128, 0#u128, 0#u128, 0#u64, 0#usize, 0#u64, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128⟩⟩

/-! ## The loop of the coordinator, one round at a time -/

variable {k₀ k₁ k₂ : cpu.rounds.Coordinator (cpu.CpuLp Lists.L Lists.L)} {u₀ u₁ u₂ : Desk} {delay : Option U64} {stop : U128}

/-- The coordinator makes a round. -/
theorem commands {first h : U64} {far : U128} {result} (next : cpu.next_horizon (alloc.vec.Vec.deref k₀.least_ns) delay stop = ok (some (first, far))) (is : UScalar.cast .U64 far = h)
    (run : cpu.rounds.command_round desk k₀ u₀ first h = ok (.Ok (), k₁, u₁)) (rest : cpu.rounds.command_rounds_loop desk k₁ u₁ delay stop = ok result) :
    cpu.rounds.command_rounds_loop desk k₀ u₀ delay stop = ok result := by
  rw [cpu.rounds.command_rounds_loop.eq_def]
  apply run_bind next
  refine run_bind (a := h) (congrArg ok is) ?_
  apply run_bind run
  refine run_bind (a := .Continue ()) rfl ?_
  exact rest

/-- The coordinator makes no further round. -/
theorem ceases (next : cpu.next_horizon (alloc.vec.Vec.deref k₀.least_ns) delay stop = ok none) : cpu.rounds.command_rounds_loop desk k₀ u₀ delay stop = ok (.Ok (), k₀, u₀) := by
  rw [cpu.rounds.command_rounds_loop.eq_def]
  exact run_bind next rfl

/-- The coordinator takes the first replies, makes its rounds, and ends the workers. -/
theorem leads_all {k₃ k₄ : cpu.rounds.Coordinator (cpu.CpuLp Lists.L Lists.L)} {u₃ u₄ : Desk} (opens : cpu.rounds.take_replies desk k₀ u₀ = ok (.Ok (), k₁, u₁))
    (rounds : cpu.rounds.command_rounds_loop desk k₁ u₁ delay stop = ok (.Ok (), k₂, u₂)) (ends : cpu.rounds.command_all desk k₂ u₂ none = ok (.Ok (), k₃, u₃))
    (closes : cpu.rounds.take_replies desk k₃ u₃ = ok (.Ok (), k₄, u₄)) : cpu.rounds.coordinate desk k₀ u₀ delay stop = ok (.Ok (), k₄, u₄) := by
  unfold cpu.rounds.coordinate
  apply run_bind opens
  refine run_bind (a := .Continue ()) rfl ?_
  refine run_bind (p := cpu.rounds.command_rounds desk k₁ u₁ delay stop) rounds ?_
  refine run_bind (a := .Continue ()) rfl ?_
  apply run_bind ends
  refine run_bind (a := .Continue ()) rfl ?_
  exact closes

/-! ## The run -/

theorem seen (a b : Option U64) : (alloc.vec.Vec.deref ⟨lit [a, b]⟩).val = [a, b] := (Slice.from_val _ _).trans (vlit _ rfl)

/-- The horizon of a round, for a least delay of 500 ns and the stop time 13,599 ns. -/
theorem horizon (a b first : U64) (far : U128) (before : first.val < 13600) (least : (a.val = first.val ∧ first.val ≤ b.val) ∨ (b.val = first.val ∧ first.val ≤ a.val))
    (is : far.val = min 13600 (first.val + 500)) : cpu.next_horizon (alloc.vec.Vec.deref ⟨lit [some a, some b]⟩) (some 500#u64) 13600#u128 = ok (some (first, far)) := by
  obtain ⟨r, run, over, goes⟩ := HorizonProof.next_horizon_refines (alloc.vec.Vec.deref ⟨lit [some a, some b]⟩) (some 500#u64) 13600#u128
  rw [run]
  rw [seen] at over goes
  cases r with
  | none =>
    have := over.mp rfl first (by rcases least with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [← UScalar.eq_of_val_eq h])
    exact absurd this (by simpa using before)
  | some p =>
    obtain ⟨f, h⟩ := p
    obtain ⟨⟨mem, le⟩, hor⟩ := goes f h rfl
    have one := le first (by rcases least with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [← UScalar.eq_of_val_eq h])
    have two : first.val ≤ f.val := by
      simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> omega
    have same : f = first := UScalar.eq_of_val_eq (by omega)
    subst same
    have : h = far := UScalar.eq_of_val_eq (by rw [hor, is]; simp [HorizonProof.horizonFrom]; omega)
    rw [this]

/-- No round starts at 14,000 ns. -/
theorem no_horizon : cpu.next_horizon (alloc.vec.Vec.deref ⟨lit [some 14000#u64, some 14000#u64]⟩) (some 500#u64) 13600#u128 = ok none := by
  obtain ⟨r, run, over, _⟩ := HorizonProof.next_horizon_refines (alloc.vec.Vec.deref ⟨lit [some 14000#u64, some 14000#u64]⟩) (some 500#u64) 13600#u128
  rw [run, over.mpr]
  intro t mem
  rw [seen] at mem
  simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false, or_self] at mem
  subst mem
  decide

value led₀ := cpu.rounds.take_replies desk leads ⟨.Ready 0#usize (some 13000#u64) :: .Ready 1#usize (some 13000#u64) :: replies₀, [], []⟩ by runs [desk, leads]
value beat₀ := cpu.rounds.command_round desk led₀.2.1 led₀.2.2 13000#u64 13500#u64 by runs [desk, bit₀, bit₁, led₀, replies₀, reply₀, reply₂]
value beat₁ := cpu.rounds.command_round desk beat₀.2.1 beat₀.2.2 13500#u64 13600#u64 by runs [desk, bit₀, bit₁, beat₀, replies₁, reply₁, reply₃]
value done₀ := cpu.rounds.command_all desk beat₁.2.1 beat₁.2.2 none by runs [desk, beat₁]
value done₁ := cpu.rounds.take_replies desk done₀.2.1 done₀.2.2 by runs [desk, done₀, replies₂, report₀, report₁]

set_option maxRecDepth 100000 in
/-- **The coordinator runs**: it makes two rounds. -/
theorem runs₂ : cpu.rounds.coordinate desk leads ⟨replies, [], []⟩ (some 500#u64) 13600#u128 = ok (.Ok (), done₁.2.1, done₁.2.2) :=
  leads_all led₀_eq (commands (horizon 13000#u64 13000#u64 13000#u64 13500#u128 (by decide) (.inl ⟨rfl, by decide⟩) rfl) (by rfl) beat₀_eq (commands (horizon 14000#u64 13500#u64 13500#u64 13600#u128 (by decide) (.inr ⟨rfl, by decide⟩) rfl) (by rfl) beat₁_eq (ceases no_horizon))) done₀_eq done₁_eq

end ThreadCase
