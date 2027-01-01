import Proof.Round.Threads.Open
import Proof.Round.Code.Case

/-! # Two workers and a coordinator, for a concrete run

The switches of [Case.lean](../Case.lean), and host 1. Worker 0 has switch 2 and host 1, and worker 1 has switch 3. Each switch has transmitted a packet at
13,000 ns, and starts the next one: packet 13 goes from worker 0 to worker 1, and packet 12 from worker 1 to worker 0. Packet 11 reaches switch 3 at 13,500 ns, in the second
round. The least delay of a channel is 500 ns, and the run stops at 13,600 ns. -/

namespace ThreadCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase RoundCase
open LocalProof hiding vec slice

/-- What a thread received, sent and said, and the messages that it will receive. -/
structure Wire where
  comes : List cpu.rounds.Inbound
  heard : List cpu.rounds.Inbound
  out : List (Usize × cpu.rounds.Batch)
  said : List cpu.rounds.RoundReply

/-- The channels of a worker, with a clock that stands still. -/
def wires : cpu.rounds.WorkerLinks Wire where
  next t := match t.comes with
    | [] => ok (none, t)
    | a :: l => ok (some a, { t with comes := l, heard := t.heard ++ [a] })
  send t o b := ok (true, { t with out := t.out ++ [(o, b)] })
  reply t r := ok (true, { t with said := t.said ++ [r] })
  emptied t b := ok ({ b with envelopes := vec [] }, t)
  now t := ok (0#u64, t)
  started t _ := ok t
  ran t _ _ _ _ := ok (.Ok (), t)

/-- Node 1 is the second LP of worker 0, node 2 its first one, and node 3 is the LP of worker 1. -/
def owners : cpu.StaticPlacement := ⟨v [0#usize, 0#usize, 0#usize, 1#usize], v [2#usize, 1#usize, 0#usize, 0#usize]⟩

/-- Packet 13 waits behind packet 11 at switch 2. -/
def follows : scalar.ResidentPacket := ⟨⟨13#u64, 0#u64, 1000#u64, false, .Data⟩, none, 0#u64, 0#u32, false⟩
def switch₂ : scalar.TransitionState := { state .Full (some n₂) .Empty [port 1#u64 11#u64 [13#u64]] [vec [1000#u64]] [crossing 1#u64 none, follows] (by decide) (by decide) (by decide) with image := pairs }

/-- Switch 2 has transmitted packet 11. -/
def leaves₂ : Raw := ⟨⟨13000#u64, 1#u16, 2#u64, 3#u64⟩, 2#u64, .TxComplete, 11#u64⟩

def lps₀ : List (cpu.CpuLp Lists.L Lists.L) := [⟨0#usize, n₂, switch₂, ⟨[leaves₂], []⟩, ⟨[]⟩⟩, ⟨1#usize, n₁, host₁, ⟨[], []⟩, ⟨[]⟩⟩]
def lps₁ : List (cpu.CpuLp Lists.L Lists.L) := [⟨2#usize, n₃, switch₃, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩]

open Lean Elab Command Term Meta in
/-- `value f := e by tac` runs the program `e` with the tactic `tac`. It defines `f` as the value that `e` returns, and proves `f_eq : e = ok f`. -/
elab "value " f:ident " := " e:term " by " tac:tacticSeq : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermAndSynthesize e none)
  let ty ← whnfR (← inferType e)
  let some α := ty.getAppArgs[0]? | throwError "not a program"
  let value ← mkFreshExprMVar (some α)
  let ok' (v : Expr) := mkApp2 (mkConst ``Aeneas.Std.Result.ok ty.getAppFn.constLevels!) α v
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e (ok' value))
  let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  unless rest.isEmpty do throwError "{rest}"
  let v ← instantiateMVars value
  if v.hasExprMVar then throwError "the value has a hole{indentExpr v}"
  let value' := (← getCurrNamespace) ++ f.getId
  addDecl (.defnDecl (mkDefinitionValEx value' [] α v .abbrev .safe [value']))
  enableRealizationsForConst value'
  let equation := value'.appendAfter "_eq"
  addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk equation [] (← mkEq e (ok' (mkConst value')))) (← instantiateMVars goal) [equation]))
  logInfo m!"{f.getId} is{indentExpr v}"


/-- A vector of equal elements. -/
theorem copies {A : Type} (c : core.clone.Clone A) (a : A) (n : Usize) (l : List A) (small : Nat.ble l.length 4294967295 = true) (same : c.clone a = ok a) (is : l = List.replicate n.val a) :
    alloc.vec.from_elem_global c a n = ok (v l) := by
  obtain ⟨w, run, val, _⟩ := HorizonProof.success (alloc.vec.from_elem_global_spec c a n same)
  rw [run]
  exact congrArg ok (alloc.vec.Vec.eq_iff _ _ |>.mpr (by rw [val, ← is]; exact (vlit l small).symm))
theorem copies₁ : alloc.vec.from_elem_global core.clone.CloneU64 0#u64 2#usize = ok (v [0#u64, 0#u64]) := copies _ _ _ _ rfl rfl rfl
theorem copies₂ : alloc.vec.from_elem_global core.clone.CloneBool false 2#usize = ok (v [false, false]) := copies _ _ _ _ rfl rfl rfl
theorem copies₃ : alloc.vec.from_elem_global core.clone.CloneUsize core.num.Usize.MAX 2#usize = ok (v [core.num.Usize.MAX, core.num.Usize.MAX]) := copies _ _ _ _ rfl rfl rfl
theorem copy₁ : alloc.vec.from_elem_global core.clone.CloneU64 0#u64 1#usize = ok (v [0#u64]) := copies _ _ _ _ rfl rfl rfl
theorem copy₂ : alloc.vec.from_elem_global core.clone.CloneBool false 1#usize = ok (v [false]) := copies _ _ _ _ rfl rfl rfl
theorem copy₃ : alloc.vec.from_elem_global core.clone.CloneUsize core.num.Usize.MAX 1#usize = ok (v [core.num.Usize.MAX]) := copies _ _ _ _ rfl rfl rfl
/-- An LP that is not in the heap has the greatest number as its place. -/
theorem far (x : Usize) : (core.num.Usize.MAX < x) = False := by
  refine eq_false fun less => ?_
  have : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  scalar_tac

/-! The tables of the image. The image itself stays folded. -/

theorem nodes_is : pairs.nodes = vec LocalCase.nodes := rfl
theorem links_is : pairs.links = vec LocalCase.links := rfl
theorem flows_is : pairs.flows = vec LocalCase.flows := rfl
theorem spray_is : pairs.spray = none := rfl
theorem hosts_is : pairs.host_states = vec [ticks, p₁] := rfl

/-- Packet 12, which switch 3 sends to host 1 in the first round. -/
def batch₁ : cpu.rounds.Batch := ⟨0#u64, v [mail'], none⟩
/-- Packet 13, which switch 2 sends to switch 3 in the first round. -/
def mail₀ : cpu.RemoteEnvelope := ⟨⟨⟨14000#u64, 0#u16, 2#u64, 7#u64⟩, 3#u64, .RemoteArrival, 13#u64⟩, ⟨13#u64, 0#u64, 1000#u64, false, .Data⟩⟩
def batch₀ : cpu.rounds.Batch := ⟨0#u64, v [mail₀], none⟩

/-- The batch of worker 1 comes before the first command of worker 0. -/
def comes₀ : List cpu.rounds.Inbound := [.Batch batch₁, .Command (.Run 13500#u64 0#u64), .Command (.Run 13600#u64 1#u64), .Command (.Finish 0#u64)]
/-- The batch of worker 0 comes after the first round of worker 1. -/
def comes₁ : List cpu.rounds.Inbound := [.Command (.Run 13500#u64 0#u64), .Batch batch₀, .Command (.Run 13600#u64 1#u64), .Command (.Finish 0#u64)]


scoped notation "process" => cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false lists.store.heap lists.store.map lists.search.ops

scoped macro "steps" "[" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [$more,*, lists, wires, owners, follows, port, flying, crossing, behind,
    Accept.containers, Lists.store, Lists.heap, Lists.timers, Lists.search, Lists.drain, Lists.same, FelProof.Live.place, RoundCase.first, EventKey.lexLE, EventProof.key,
    state, nodes_is, links_is, flows_is, spray_is, hosts_is, LocalCase.nodes, LocalCase.links, LocalCase.flows, LocalCase.host, n₀, n₁, n₂, n₃, RoundCase.empty, RoundCase.idle, RoundCase.switch₃, ThreadCase.switch₂, leaves₂, mail', comes₀, batch₁,
    copies₁, copies₂, copies₃, child 0#usize 0 1 rfl rfl rfl, child 1#usize 2 3 rfl rfl rfl, far])


theorem other (n : ℕ) (small : Nat.ble n 4294967294 = true) : (Std.Usize.max = n) = False := by
  have := Nat.le_of_ble_eq_true small
  have : n + 1 ≤ Usize.max := of_eq_true (LocalCase.within (n + 1) (Nat.ble_eq_true_of_le (by omega)))
  exact eq_false (by omega)

/-- The first worker in a set of workers. -/
theorem bit₀ : (⟨BitVec.setWidth 32 (BitVec.ctz 1#64)⟩ : U32) = 0#u32 := by
  have : BitVec.setWidth 32 (BitVec.ctz 1#64) = 0#32 := by decide +kernel
  rw [this]; rfl
theorem bit₁ : (⟨BitVec.setWidth 32 (BitVec.ctz 2#64)⟩ : U32) = 1#u32 := by
  have : BitVec.setWidth 32 (BitVec.ctz 2#64) = 1#32 := by decide +kernel
  rw [this]; rfl

/-- Entry `i` of a list goes back after a change. -/
theorem back₀ {A : Type} (a b : A) (l : List A) (h : Nat.ble (a :: l).length 4294967295 = true) : (lit (a :: l)).set_opt 0#usize (some b) = lit (b :: l) := by
  have small : (b :: l).length ≤ Usize.max := by have := lit_val (a :: l) h; have := (lit (a :: l)).property; simp_all
  rw [Slice.set_opt, ← from_lit _ small]; congr 1; rw [lit_val _ h]; rfl
theorem back₁ {A : Type} (a b c : A) (l : List A) (h : Nat.ble (a :: c :: l).length 4294967295 = true) : (lit (a :: c :: l)).set_opt 1#usize (some b) = lit (a :: b :: l) := by
  have small : (a :: b :: l).length ≤ Usize.max := by have := lit_val (a :: c :: l) h; have := (lit (a :: c :: l)).property; simp_all
  rw [Slice.set_opt, ← from_lit _ small]; congr 1; rw [lit_val _ h]; rfl

/-- The calls of a worker that do not look at the state of an LP. -/
scoped macro "outside" "[" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [$more,*, back₀, back₁, other, child 0#usize 0 1 rfl rfl rfl, child 1#usize 2 3 rfl rfl rfl, far, lists, wires, owners, comes₀, comes₁, batch₀, batch₁, mail', mail₀, flies', leaves₃',
    copies₁, copies₂, copies₃, copy₁, copy₂, copy₃, n₀, n₁, n₂, n₃, RoundCase.empty, RoundCase.idle, Accept.containers, Lists.store, Lists.heap, Lists.timers])

/-- A round in which one LP has events before the horizon. `run` is the call for this LP, and `hosts` says that it is a switch. -/
scoped syntax "round" term:max term:max "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| round $run $hosts [$more,*]) => `(tactic| (
    unfold cpu.rounds.run_round
    apply run_bind
    · outside [$more,*]
    apply run_bind
    · outside [$more,*]
    apply run_bind
    · outside [$more,*]
    dsimp only
    apply run_bind
    · outside [$more,*]
    apply run_bind
    · rw [cpu.rounds.run_processes, cpu.rounds.run_processes_loop.eq_def]
      apply run_bind
      · outside [$more,*]
      apply run_bind
      · unfold cpu.rounds.run_first
        apply run_bind
        · outside [$more,*]
        simp only [Bool.false_eq_true, ite_false]
        apply run_bind
        · runs [$hosts:term, $more,*]
        simp only [Bool.false_eq_true, ite_false]
        apply run_bind
        · exact $run
        outside [$more,*]
      outside [$more,*]
    outside [$more,*]))

/-! ## The loop of a worker, one turn at a time -/

section
variable {HPCC S PORTS : Bool} {w w₁ w₂ last : cpu.rounds.Worker Lists.L Lists.L} {t t₁ t₂ t' : Wire} {p : cpu.StaticPlacement} {n : U64} {a : cpu.rounds.Inbound} {l : List cpu.rounds.Inbound}
local notation "loop" => cpu.rounds.work_loop HPCC S PORTS lists.store.heap lists.store.map lists.search.ops wires

/-- The worker takes a message. -/
theorem takes (quiet : cpu.rounds.ready w.command w.merged = ok (.Ok none)) (next : t.comes = a :: l)
    (run : cpu.rounds.take HPCC S PORTS lists.store.heap lists.store.map lists.search.ops wires w a p { t with comes := l, heard := t.heard ++ [a] } = ok (.Ok (), w₁, t₁))
    (rest : loop w₁ p t₁ = ok (.Ok (), last, t')) : loop w p t = ok (.Ok (), last, t') := by
  rw [cpu.rounds.work_loop.eq_def]
  apply run_bind quiet
  refine run_bind (a := .Continue none) rfl ?_
  refine run_bind (a := (some a, { t with comes := l, heard := t.heard ++ [a] })) (by unfold wires; simp only [next]) ?_
  apply run_bind run
  refine run_bind (a := .Continue ()) rfl ?_
  exact rest

/-- The worker runs a round. -/
theorem turns {h : U64} (due : cpu.rounds.ready w.command w.merged = ok (.Ok (some (.Run h n))))
    (run : cpu.rounds.run_round HPCC S PORTS lists.store.heap lists.store.map lists.search.ops wires w h p t = ok (.Ok (), w₁, t₁))
    (early : cpu.rounds.merge_early HPCC S PORTS lists.store.heap lists.store.map lists.search.ops wires w₁ h p t₁ = ok (.Ok (), w₂, t₂))
    (rest : loop w₂ p t₂ = ok (.Ok (), last, t')) : loop w p t = ok (.Ok (), last, t') := by
  rw [cpu.rounds.work_loop.eq_def]
  apply run_bind due
  refine run_bind (a := .Continue (some (.Run h n))) rfl ?_
  apply run_bind run
  refine run_bind (a := .Continue ()) rfl ?_
  apply run_bind early
  refine run_bind (a := .Continue ()) rfl ?_
  exact rest

/-- The worker ends. -/
theorem stops (due : cpu.rounds.ready w.command w.merged = ok (.Ok (some (.Finish n)))) : loop w p t = ok (.Ok (), w, t) := by
  rw [cpu.rounds.work_loop.eq_def]
  apply run_bind due
  exact run_bind (a := .Continue (some (.Finish n))) rfl rfl
end

scoped notation "take" => cpu.rounds.take false false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires
/-- The wire after the worker received this message. -/
abbrev after (t : Wire) (a : cpu.rounds.Inbound) : Wire := { t with comes := t.comes.tail, heard := t.heard ++ [a] }

/-- A reply without a content, for a place that does not occur. -/
def silent : cpu.rounds.RoundReply := ⟨0#u32, 0#u32, 0#u64, none, .Inline 0#u64, 0#u64⟩

end ThreadCase
