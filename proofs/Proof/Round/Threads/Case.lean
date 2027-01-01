import Proof.Round.Threads.Leader
import Proof.Round.Threads.Open

/-! # The theorem about the threads has a case

`threads_case` meets all premises of `ThreadCode.threads` with the histories of two workers and of the coordinator. Lean evaluates each thread: [Worker0.lean](Worker0.lean),
[Worker1.lean](Worker1.lean) and [Leader.lean](Leader.lean). -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

abbrev Leader := cpu.rounds.Coordinator (cpu.CpuLp Lists.L Lists.L)

/-- What each thread heard, sent and said. -/
noncomputable def heard₀ : Worker.History Lists.L Lists.L := ⟨comes₀, take₃.2.2.out, [.Ready 0#usize (some 13000#u64), .Round reply₀, .Round reply₁, .Finished report₀]⟩
noncomputable def heard₁ : Worker.History Lists.L Lists.L := ⟨comes₁, take₇.2.2.out, [.Ready 1#usize (some 13000#u64), .Round reply₂, .Round reply₃, .Finished report₁]⟩
noncomputable def led : Coordinator.History Lists.L Lists.L := ⟨done₁.2.2.told, replies⟩

/-- A choice for each of the two workers. -/
def each {A : Type} (a b : A) (w : Fin (2#usize : Usize).val) : A := if w.val = 0 then a else b

theorem both {P : Fin (2#usize : Usize).val → Prop} (a : P ⟨0, by decide⟩) (b : P ⟨1, by decide⟩) (w) : P w := by
  obtain ⟨w, h⟩ := w
  have h' : w < 2 := h
  rcases w with _ | _ | w
  · exact a
  · exact b
  · omega

/-- The state of each LP at the start, and its events. -/
def seats (n : Node) : Seat :=
  if n.id.val = 2 then ⟨ThreadCase.switch₂, [project lists.marks ThreadCase.leaves₂]⟩ else if n.id.val = 3 then ⟨RoundCase.switch₃, [leaves₃, lands₃].map (project lists.marks)⟩
  else ⟨RoundCase.host₁, []⟩

theorem hears : Hears wires (·.out) (·.said) (·.heard) where
  now run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  started run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  ran run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  send run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  reply run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  emptied run := by cases Completion.same run; exact ⟨vec_val _ (by simp), rfl, rfl, rfl⟩
  next {t m t'} run := by
    obtain ⟨comes, heard, out, said⟩ := t
    cases comes with
    | nil => cases Completion.same run
    | cons a l => cases Completion.same run; exact ⟨rfl, rfl, rfl⟩
  now' run := by cases Completion.same run; rfl
  started' run := by cases Completion.same run; rfl
  ran' run := by cases Completion.same run; rfl
  send' run := by cases Completion.same run; rfl
  reply' run := by cases Completion.same run; rfl
  emptied' run := by cases Completion.same run; rfl

theorem leading : Leads desk (·.told) (·.took) where
  command run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  next {t r t'} run := by
    obtain ⟨comes, told, took⟩ := t
    cases comes with
    | nil => cases Completion.same run
    | cons a l => cases Completion.same run; exact ⟨rfl, rfl⟩
  now run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  completed run := by cases Completion.same run; exact ⟨rfl, rfl⟩

theorem placed₀ : Placed lists owners 0#usize (v lps₀) seats (fun _ _ => False) := by
  intro s lp at'
  rw [vlit _ rfl] at at'
  obtain ⟨n, is⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
  rw [is] at at'
  rcases n with _ | _ | n
  · cases UScalar.eq_of_val_eq (show s.val = (0#usize).val from is)
    cases at'
    exact ⟨by runs [owners, n₂], rfl, listed_is (by simp [Ordered]) (by simp [ThreadCase.leaves₂, project, wire, kind]), fun q => ⟨nofun, nofun⟩⟩
  · cases UScalar.eq_of_val_eq (show s.val = (1#usize).val from is)
    cases at'
    exact ⟨by runs [owners, n₁], rfl, listed_is (l := []) (by simp [Ordered]) (by simp), fun q => ⟨nofun, nofun⟩⟩
  · simp [lps₀] at at'

theorem placed₁ : Placed lists owners 1#usize (v lps₁) seats (fun _ _ => False) := by
  intro s lp at'
  rw [vlit _ rfl] at at'
  obtain ⟨n, is⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
  rw [is] at at'
  rcases n with _ | n
  · cases UScalar.eq_of_val_eq (show s.val = (0#usize).val from is)
    cases at'
    exact ⟨by runs [owners, n₃], rfl, listed_is (by unfold Ordered; decide) (by simp [leaves₃, lands₃, project, wire, kind]), fun q => ⟨nofun, nofun⟩⟩
  · simp [lps₁] at at'

section
attribute [local congr] lazy

private theorem plain_ports : workerPorts pairs = ok false := by
  have ports : scalar.port_options pairs = ok false := by
    compute [pairs, net, LocalCase.ticks, p₀, p₁, LocalCase.host, vec_val, slice_val', core.slice.Slice.first,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.as_deref]
  unfold workerPorts
  rw [ports, bind_ok, spray_is]; rfl

end

theorem thread₀ : Worker.Thread lists owners false false wires (·.out) (·.said) (·.heard) 2#usize 0#usize (v lps₀) heard₀ take₃.2.1 :=
  ⟨false, began₀, least₀.2, some 13000#u64, ⟨comes₀, [], [], []⟩, take₃.2.2, by
    rw [vlit _ rfl]
    simp only [lps₀, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> exact plain_ports,
    opened₀_eq, least₀_eq, rfl, rfl, rfl, runs₀, rfl⟩

theorem thread₁ : Worker.Thread lists owners false false wires (·.out) (·.said) (·.heard) 2#usize 1#usize (v lps₁) heard₁ take₇.2.1 :=
  ⟨false, began₁, least₁.2, some 13000#u64, ⟨comes₁, [], [], []⟩, take₇.2.2, by
    rw [vlit _ rfl]
    simp only [lps₁, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact plain_ports,
    opened₁_eq, least₁_eq, rfl, rfl, rfl, runs₁, rfl⟩

theorem thread₂ : Coordinator.Thread desk (·.told) (·.took) 2#usize (some 500#u64) 13600#u128 led done₁.2.1 :=
  ⟨leads, ⟨replies, [], []⟩, done₁.2.2, vlit _ rfl, vlit _ rfl, vlit _ rfl, rfl, vlit _ rfl, rfl, rfl, runs₂, rfl⟩

/-- The channels deliver what the threads sent. The batch of worker 1 arrives at worker 0 before the first command. -/
theorem delivered : Delivered 2#usize (each heard₀ heard₁) led where
  commands := both ⟨[], rfl⟩ ⟨[], rfl⟩
  batches := both ⟨[(⟨1, by decide⟩, batch₁)], rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩ ⟨[(⟨0, by decide⟩, batch₀)], rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩
  replies := ⟨List.zip ([0, 1, 1, 0, 1, 0, 1, 0].map fun k => if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) replies, rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩

/-- **The premises of `ThreadCode.threads` have a case**: two workers and a coordinator, two rounds, and one message in each direction. Worker 0 takes the batch of
    worker 1 before the command for the round in which worker 1 sent it. The theorem gives the rounds. -/
theorem threads_case : ∃ z : Node → Seat, Rounds lists.marks false false [n₂, n₁, n₃] (fun _ _ => False) (some 500#u64) 13600#u128 seats z ∧
    Holds lists owners take₃.2.1 z (fun _ _ => False) ∧ Holds lists owners take₇.2.1 z (fun _ _ => False) ∧ done₁.2.1.lps.val.Perm (take₃.2.1.lps.val ++ take₇.2.1.lps.val) ∧
    done₁.2.1.round = 2#u64 ∧ heard₀.heard.head? = some (.Batch batch₁) ∧ heard₁.batches = [batch₀] := by
  obtain ⟨z, rounds, holds, all, _⟩ := ThreadCode.threads (c := lists) (p := owners) (HPCC := false) (S := false) wires (·.out) (·.said) (·.heard) desk (·.told) (·.took)
    (n := 2#usize) (lps := each (v lps₀) (v lps₁)) (nodes := [n₂, n₁, n₃]) (h := each heard₀ heard₁) (ends := each take₃.2.1 take₇.2.1)
    pushes hears leading (by scalar_tac) (both placed₀ placed₁) (by
      refine List.Perm.of_eq ?_
      change _ = (v lps₀).val.map (·.node) ++ ((v lps₁).val.map (·.node) ++ [])
      rw [vlit _ rfl, vlit _ rfl]; rfl) (fun no => nomatch no)
    (PORTS := false) (by intro n _; unfold seats; split <;> first | exact plain_ports | split <;> exact plain_ports)
    (both thread₀ thread₁) thread₂ delivered
  refine ⟨z, rounds, holds ⟨0, by decide⟩, holds ⟨1, by decide⟩, ?_, rfl, rfl, rfl⟩
  have : (List.finRange (2#usize : Usize).val).flatMap (fun w => (each take₃.2.1 take₇.2.1 w).lps.val) = take₃.2.1.lps.val ++ (take₇.2.1.lps.val ++ []) := rfl
  rw [this, List.append_nil] at all
  exact all

end ThreadCase
