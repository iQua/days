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

literal said₀ := take₃.2.2.said
literal said₁ := take₇.2.2.said
/-- What each worker reports at its end. -/
def ends₀ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L) := ⟨0#usize, take₃.2.1.lps, { take₃.2.1.counters with envelopes := take₃.2.1.outgoing.envelopes }⟩
def ends₁ : cpu.rounds.Report (cpu.CpuLp Lists.L Lists.L) := ⟨1#usize, take₇.2.1.lps, { take₇.2.1.counters with envelopes := take₇.2.1.outgoing.envelopes }⟩
def silent : cpu.rounds.RoundReply := ⟨0#u32, 0#u32, 0#u64, none, .Inline 0#u64, 0#u64⟩
literal reply₀ := match said₀ with | a :: _ => a | _ => silent
literal reply₁ := match said₀ with | _ :: a :: _ => a | _ => silent
literal reply₂ := match said₁ with | a :: _ => a | _ => silent
literal reply₃ := match said₁ with | _ :: a :: _ => a | _ => silent

def replies : List Reply := [.Ready 0#usize least₀.1, .Ready 1#usize least₁.1, .Round reply₂, .Round reply₀, .Round reply₃, .Round reply₁, .Finished ends₁, .Finished ends₀]

/-- The coordinator before the first reply. -/
def leads : cpu.rounds.Coordinator (cpu.CpuLp Lists.L Lists.L) :=
  ⟨v [none, none], v [0#u64, 0#u64], v [false, false], 0#u64, none, 0#u64, 0#u64, v [],
    ⟨0#u64, 0#u128, 0#u128, 0#u128, 0#u64, 0#usize, 0#u64, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128⟩⟩

value led₀ := cpu.rounds.coordinate desk leads ⟨replies, [], []⟩ (some 500#u64) 13600#u128 by
  runs [desk, leads, replies, least₀, least₁, reply₀, reply₁, reply₂, reply₃, ends₀, ends₁]

end ThreadCase
