import Proof.Round.Code.Run
import Proof.Round.Case
import Proof.Accept.Concrete

/-! # A round of a concrete worker

The worker of the two switches in [Case.lean](../Case.lean), with their events, runs a round up to 13,500 ns. Switch 3 has transmitted packet 10, and
starts packet 12 at the same time. So the worker handles two events, and sends one message to the worker of the hosts. The call of the shipped
`run_round` is evaluated: first the events of switch 3, then the rest of the round. The worker meets the premises of `RunRound`. -/

namespace RoundCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open LocalCase
open LocalProof hiding vec slice

/-- Two sorted lists as the event list of an LP. -/
def lists : Containers Lists.L Lists.L Unit := Accept.containers m

/-- What a worker has sent, and a clock that stands still. -/
abbrev Sent := List (Usize × cpu.rounds.Batch) × List cpu.rounds.RoundReply

def wires : cpu.rounds.WorkerLinks Sent where
  next t := ok (none, t)
  send t o b := ok (true, (t.1 ++ [(o, b)], t.2))
  reply t r := ok (true, (t.1, t.2 ++ [r]))
  emptied t b := ok ({ b with envelopes := vec [] }, t)
  now t := ok (0#u64, t)
  started t _ := ok t
  ran t _ _ _ _ := ok (.Ok (), t)

/-- A vector as the evaluation writes it. -/
abbrev v {α : Type} (l : List α) : alloc.vec.Vec α := ⟨lit l⟩

/-- Worker 0 has the hosts, and worker 1 the switches. -/
def owners : cpu.StaticPlacement := ⟨v [0#usize, 0#usize, 1#usize, 1#usize], v [0#usize, 1#usize, 0#usize, 1#usize]⟩

/-- A batch without a buffer, with the value of `NO_BUFFER`. -/
def empty : cpu.rounds.Batch := ⟨core.num.U64.MAX, v [], none⟩
def idle : cpu.rounds.Buffers := ⟨v [], v [], v []⟩

/-- The index: switch 3, in slot 1, is due at 13,000 ns, and switch 2 at 13,500 ns. -/
def due : cpu.OwnerFrontierIndex :=
  ⟨v [⟨13000#u64, 3#u64, 1#usize⟩, ⟨13500#u64, 2#u64, 0#usize⟩], v [13500#u64, 13000#u64], v [true, true], v [1#usize, 0#usize]⟩

/-- The worker, with these states of the two switches. -/
def worker (a b : scalar.TransitionState) : cpu.rounds.Worker Lists.L Lists.L where
  worker := 1#usize
  lps := v [⟨0#usize, n₂, a, ⟨[leaves₂], []⟩, ⟨[]⟩⟩, ⟨1#usize, n₃, b, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩]
  index := due
  buffers := idle
  outgoing := ⟨v [empty, empty], v [], none, 0#u64⟩
  counters := ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩
  round := 4#u64
  past_ns := some 13000#u64
  command := none
  merged := 0#u64
  early := v []

/-- Packet 12 reaches host 1, and switch 3 has transmitted it. -/
def flies' : Raw := ⟨⟨14000#u64, 0#u16, 3#u64, 7#u64⟩, 1#u64, .RemoteArrival, 12#u64⟩
def leaves₃' : Raw := ⟨⟨14000#u64, 1#u16, 3#u64, 6#u64⟩, 3#u64, .TxComplete, 12#u64⟩
def mail' : cpu.RemoteEnvelope := ⟨flies', ⟨12#u64, 0#u64, 1000#u64, false, .Data⟩⟩

theorem first (a b : DaysExecutor.EventKey) : (a ≤ b) = a.lexLE b := rfl

scoped macro "plays" : tactic => `(tactic| runs [lists, wires, owners, empty, idle, due, worker, leaves₂, leaves₃, lands₃, switch₃, port, flying, crossing, behind,
  Accept.containers, Lists.store, Lists.heap, Lists.timers, Lists.search, Lists.drain, Lists.same, FelProof.Live.place, first, EventKey.lexLE, EventProof.key,
  state, pairs, net, LocalCase.nodes, LocalCase.links, LocalCase.flows, p₀, p₁, host, source', pair, repeats])

local notation "process" => cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false false false false lists.store.heap lists.store.map lists.search.ops

set_option maxHeartbeats 2000000 in
/-- **Switch 3 handles its events before 13,500 ns.** The end of the transmission makes a second event at the same time, which starts packet 12. -/
theorem switch_runs : ∃ s, cpu.rounds.run_process process ⟨1#usize, n₃, switch₃, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩ 13500#u64 idle owners
    ⟨v [empty, empty], v [], none, 0#u64⟩ = ok (.Ok (2#u64, 1#u64), ⟨1#usize, n₃, s, ⟨[lands₃, leaves₃'], []⟩, ⟨[]⟩⟩, idle,
      ⟨v [⟨core.num.U64.MAX, v [mail'], none⟩, empty], v [], some 14000#u64, 1#u64⟩) := by
  exact ⟨_, by plays⟩

/-- The left child of an entry of the heap. -/
theorem child (i : Usize) (two three : ℕ) (is : i.val * 2 = two) (next : two + 1 = three) (small : Nat.ble three 4294967295 = true) :
    core.num.Usize.saturating_add (⟨BitVec.ofNat System.Platform.numBits two⟩ : Usize) 1#usize = UScalar.ofNat three (fits32 small) := by
  have room : three ≤ Usize.max := by have := within three small; simpa using this
  obtain ⟨t, mul, eq⟩ := HorizonProof.left_child i
  have same : (⟨BitVec.ofNat System.Platform.numBits two⟩ : Usize) = t := by
    refine Completion.same (Eq.trans ?_ mul)
    unfold RustTime.core.num.Usize.saturating_mul
    rw [show (2#usize : Usize).val = 2 from rfl, is, Nat.min_eq_right (by omega)]
    rfl
  rw [same]
  apply UScalar.eq_of_val_eq
  rw [eq, Nat.min_eq_right (by omega)]
  simp; omega

scoped macro "rest" : tactic => `(tactic| runs [child 0#usize 0 1 rfl rfl rfl, child 1#usize 2 3 rfl rfl rfl, worker, idle, due, owners, empty, leaves₂, leaves₃, lands₃, leaves₃', wires, lists,
  Accept.containers, Lists.store, Lists.heap, Lists.timers])

set_option maxHeartbeats 4000000 in
/-- The rest of the round does not look at the states of the switches. -/
theorem rest_runs {a b s : scalar.TransitionState} (hosts : b.hosts = .Empty)
    (run : cpu.rounds.run_process process ⟨1#usize, n₃, b, ⟨[leaves₃, lands₃], []⟩, ⟨[]⟩⟩ 13500#u64 idle owners
      ⟨v [empty, empty], v [], none, 0#u64⟩ = ok (.Ok (2#u64, 1#u64), ⟨1#usize, n₃, s, ⟨[lands₃, leaves₃'], []⟩, ⟨[]⟩⟩, idle,
        ⟨v [⟨core.num.U64.MAX, v [mail'], none⟩, empty], v [], some 14000#u64, 1#u64⟩)) :
    ∃ w' t', cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops wires (worker a b) 13500#u64 owners ([], []) = ok (.Ok (), w', t') ∧
      t'.1 = [(0#usize, ⟨4#u64, v [mail'], none⟩)] ∧ w'.counters.events = 2#u64 := by
  exact ⟨_, _, by
    unfold cpu.rounds.run_round
    apply run_bind
    · rest
    apply run_bind
    · rest
    apply run_bind
    · rest
    dsimp only
    apply run_bind
    · rest
    apply run_bind
    · rw [cpu.rounds.run_processes, cpu.rounds.run_processes_loop.eq_def]
      apply run_bind
      · rest
      apply run_bind
      · unfold cpu.rounds.run_first
        apply run_bind
        · rest
        simp only [Bool.false_eq_true, ite_false]
        apply run_bind
        · runs [hosts]
        simp only [Bool.false_eq_true, ite_false]
        apply run_bind
        · exact run
        rest
      rest
    rest, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **A round that runs**: the worker of the two switches handles two events and sends packet 12 to the worker of the hosts. -/
theorem round_runs : ∃ w' t', cpu.rounds.run_round false false false lists.store.heap lists.store.map lists.search.ops wires (worker switch₂ switch₃) 13500#u64 owners ([], []) =
      ok (.Ok (), w', t') ∧ t'.1 = [(0#usize, ⟨4#u64, v [mail'], none⟩)] ∧ w'.counters.events = 2#u64 :=
  have ⟨_, run⟩ := switch_runs
  rest_runs rfl run

/-! ## The premises -/

theorem pushes : Pushes lists := fun _ _ _ run => by
  cases Completion.same run; exact ⟨.refl _, fun _ order => order, fun _ => rfl⟩

theorem wired : Links wires (·.1) (·.2) where
  now run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  started run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  ran run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  send run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  reply run := by cases Completion.same run; exact ⟨rfl, rfl⟩
  emptied run := by cases Completion.same run; exact ⟨vec_val _ (by simp), rfl, rfl, rfl⟩

theorem due_heap : due.heap.val = [⟨13000#u64, 3#u64, 1#usize⟩, ⟨13500#u64, 2#u64, 0#usize⟩] := vlit _ rfl
theorem due_times : due.next_time_ns.val = [13500#u64, 13000#u64] := vlit _ rfl
theorem due_active : due.active.val = [true, true] := vlit _ rfl
theorem due_slots : due.index_slot.val = [1#usize, 0#usize] := vlit _ rfl

/-- The index is in order. -/
theorem valid : HorizonProof.Valid due where
  active := by rw [due_active, due_times]; rfl
  places := by rw [due_slots, due_times]; rfl
  placed i e at' := by
    rw [due_heap] at at'; rw [due_active, due_slots]
    rcases i with _ | _ | i
    · cases at'; exact ⟨rfl, _, rfl, rfl⟩
    · cases at'; exact ⟨rfl, _, rfl, rfl⟩
    · simp at at'
  live s on := by
    rw [due_active] at on; rw [due_heap]
    rcases s with _ | _ | s
    · exact ⟨⟨13500#u64, 2#u64, 0#usize⟩, by simp, rfl⟩
    · exact ⟨⟨13000#u64, 3#u64, 1#usize⟩, by simp, rfl⟩
    · simp at on
  bare s off := by
    rw [due_active] at off
    rcases s with _ | _ | s <;> simp at off
  order i e f pos one two := by
    rw [due_heap] at one two
    rcases i with _ | _ | i
    · cases pos
    · cases one; cases two; unfold HorizonProof.Before; simp
    · simp at one

/-- A sorted list without a timeout is the event list of an LP. -/
theorem listed_is {l : List Raw} (order : Ordered (l.map (project m))) (plain : ∀ e ∈ l.map (project m), e.kind ≠ .retransmissionTimeout) :
    Lists lists ⟨l, []⟩ (l.map (project m)) := by
  have contents : (Store.small lists.store lists.marks ⟨l, []⟩).contents = l.map (project m) := by
    change l.map (project m) ++ ([] ++ []) = _
    simp
  refine ⟨⟨order, .nil, fun e mem => ⟨plain e mem, .inl rfl⟩, nofun, nofun⟩, order, by rw [contents], ?_⟩
  rw [List.filter_eq_nil_iff.mpr fun e mem => by simpa using plain e mem]
  exact .nil

theorem holds : Holds lists owners (worker switch₂ switch₃) seat pin where
  lps s lp at' := by
    change (v _).val[s.val]? = some lp at at'
    rw [vlit _ rfl] at at'
    obtain ⟨n, is⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
    rw [is] at at'
    rcases n with _ | _ | n
    · cases UScalar.eq_of_val_eq (show s.val = (0#usize).val from is)
      cases at'
      refine ⟨by runs [owners, n₂, worker], by rw [at₂], ?_, fun q => ⟨fun h => absurd h.1 (by simp [n₂, n₀]), nofun⟩, ?_⟩
      · rw [at₂]; exact listed_is (by simp [Ordered]) (by simp [leaves₂, project, wire, kind])
      · rw [at₂]; simp only [HorizonProof.entries, worker, due_heap]; rfl
    · cases UScalar.eq_of_val_eq (show s.val = (1#usize).val from is)
      cases at'
      refine ⟨by runs [owners, n₃, worker], by rw [at₃], ?_, fun q => ⟨fun h => absurd h.1 (by simp [n₃, n₀]), nofun⟩, ?_⟩
      · rw [at₃]; exact listed_is (by unfold Ordered; decide) (by simp [leaves₃, lands₃, project, wire, kind])
      · rw [at₃]; simp only [HorizonProof.entries, worker, due_heap]; rfl
    · simp at at'
  index := ⟨valid, by change due.next_time_ns.val.length = (v _).val.length; rw [due_times, vlit _ rfl]; rfl⟩
  buffers := ⟨vlit _ rfl, vlit _ rfl, vlit _ rfl⟩
  outgoing b mem := by
    have mem : b ∈ [empty, empty] := by
      change b ∈ (v [empty, empty]).val ++ (v []).val at mem
      rwa [vlit _ rfl, vlit _ rfl, List.append_nil] at mem
    have : b = empty := by simpa using mem
    subst this; exact ⟨vlit _ rfl, rfl, rfl, rfl⟩

/-- **The premises of `run_round` have a case.** For this call the theorem gives the round: what each switch did, the messages and the reply. -/
theorem round_case : ∃ w' z fs bs r, (∀ lp ∈ (worker switch₂ switch₃).lps.val,
      Turns m false false (flag (HPCC := false) (seat lp.node).state) false 13500 (pin lp.node) lp.node (seat lp.node) (fs lp.node) (z lp.node)) ∧
    Holds lists owners w' z pin ∧ Told owners (worker switch₂ switch₃) 13500#u64 fs z bs r ∧ bs.length = 1 ∧ w'.counters.events = 2#u64 := by
  obtain ⟨w', t', run, one, two⟩ := round_runs
  obtain ⟨z, fs, bs, r, turns, holds', sent, _, told, _⟩ := RoundCode.run_round (HPCC := false) (S := false) wires (·.1) (·.2) pushes wired holds (fun no => nomatch no) run
  exact ⟨w', z, fs, bs, r, turns, holds', told, by rw [← List.nil_append bs, ← sent, one]; rfl, two⟩

end RoundCase
