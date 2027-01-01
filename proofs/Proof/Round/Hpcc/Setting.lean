import Proof.Round.Threads.Setting
import Proof.Round.Hpcc.Names

/-! # The two workers of the run with HPCC

Worker 0 has host 0 and the ports 2 and 3, and worker 1 has host 1 and the ports 4 and 5: a host and its switch each. So the telemetry record that port 3 makes for port 4 goes to the other worker. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof
open DispatchProof.Small DispatchProof.Accept
open RoundCase (lists v)
open ThreadCase (Wire)

namespace DispatchProof.Accept.Hpcc.Whole

/-- Nodes 0, 2 and 3 are the LPs of worker 0, and nodes 1, 4 and 5 those of worker 1. -/
def shares : cpu.StaticPlacement := ⟨v [0#usize, 1#usize, 0#usize, 0#usize, 1#usize, 1#usize], v [0#usize, 0#usize, 1#usize, 2#usize, 1#usize, 2#usize]⟩

theorem copy₁ : alloc.vec.from_elem_global core.clone.CloneU64 0#u64 3#usize = ok (v [0#u64, 0#u64, 0#u64]) := ThreadCase.copies _ _ _ _ rfl rfl rfl
theorem copy₂ : alloc.vec.from_elem_global core.clone.CloneBool false 3#usize = ok (v [false, false, false]) := ThreadCase.copies _ _ _ _ rfl rfl rfl
theorem copy₃ : alloc.vec.from_elem_global core.clone.CloneUsize core.num.Usize.MAX 3#usize = ok (v [core.num.Usize.MAX, core.num.Usize.MAX, core.num.Usize.MAX]) :=
  ThreadCase.copies _ _ _ _ rfl rfl rfl

/-- Entry 2 of a list goes back after a change. -/
theorem back₂ {A : Type} (a b c d : A) (l : List A) (h : Nat.ble (a :: b :: c :: l).length 4294967295 = true) : (lit (a :: b :: c :: l)).set_opt 2#usize (some d) = lit (a :: b :: d :: l) := by
  have small : (a :: b :: d :: l).length ≤ Usize.max := by have := lit_val (a :: b :: c :: l) h; have := (lit (a :: b :: c :: l)).property; simp_all
  rw [Slice.set_opt, ← from_lit _ small]; congr 1; rw [lit_val _ h]; rfl

/-! ## The messages -/

/-- The first packet of the queue pair, and the second one. -/
def first' : image.PacketDescriptor := ⟨6#u64, 0#u64, 1016#u64, false, .HpccData ⟨0#u64, 0#u64, 1000#u32, false⟩⟩
def second' : image.PacketDescriptor := ⟨12#u64, 0#u64, 1016#u64, false, .HpccData ⟨1000#u64, 1016#u64, 1000#u32, false⟩⟩
/-- **The telemetry record** that port 3 makes for port 4 when it starts to send the first packet: its queue is empty, and it has sent nothing before. -/
def record : scalar.hpcc.OutboundHpccInt := ⟨4#u64, first', ⟨6#u64, v [⟨0#u64, 1016#u64, 0#u64⟩]⟩⟩
/-- The batches of worker 0 for itself: the first packet in the first round, and the second one in the second round. Both go from host 0 to port 3. -/
def own₀ : cpu.rounds.Batch := ⟨0#u64, v [⟨⟨⟨1016#u64, 0#u16, 0#u64, 4#u64⟩, 3#u64, .RemoteArrival, 6#u64⟩, first'⟩], none⟩
def own₁ : cpu.rounds.Batch := ⟨1#u64, v [⟨⟨⟨2032#u64, 0#u16, 0#u64, 7#u64⟩, 3#u64, .RemoteArrival, 12#u64⟩, second'⟩], none⟩
/-- The batch of the second round for worker 1: the first packet on its way from port 3 to port 4, and its telemetry record. -/
def across : cpu.rounds.Batch := ⟨1#u64, v [⟨⟨⟨2032#u64, 0#u16, 3#u64, 2#u64⟩, 4#u64, .RemoteArrival, 6#u64⟩, first'⟩], some ⟨v [], .Int (v [record])⟩⟩

/-- What comes to each worker: its commands, and the batches that it waits for before the next command. -/
def comes₀ : List cpu.rounds.Inbound := [.Command (.Run 80#u64 0#u64), .Batch own₀, .Command (.Run 1096#u64 1#u64), .Batch own₁, .Command (.Finish 1#u64)]
def comes₁ : List cpu.rounds.Inbound := [.Command (.Run 80#u64 0#u64), .Command (.Run 1096#u64 0#u64), .Batch across, .Command (.Finish 1#u64)]

/-- One step after the other of a call of a worker, on literals. -/
scoped macro "acts" "[" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [$more,*, lists, ThreadCase.wires, shares,
    Accept.containers, Lists.store, Lists.heap, Lists.timers, Lists.search, Lists.drain, Lists.same, FelProof.Live.place, RoundCase.first, EventKey.lexLE, EventProof.key,
    stop_is, nodes_is, hosts_is, switches_is, flows_is, packets_is, links_is, channels_is, events_is, spray_is, joins_is, streams_is, nodes, hosts, switches, flows, packets, links, channels, events,
    alloc.collections.btree.set.BTreeSet.contains, alloc.collections.btree.set.BTreeSet.units, RoundCase.empty, RoundCase.idle,
    ThreadCase.back₀, ThreadCase.back₁, back₂, ThreadCase.other, ThreadCase.far, ThreadCase.copies₁, ThreadCase.copies₂, ThreadCase.copies₃, copy₁, copy₂, copy₃,
    RoundCase.child 0#usize 0 1 rfl rfl rfl, RoundCase.child 1#usize 2 3 rfl rfl rfl, RoundCase.child 2#usize 4 5 rfl rfl rfl, scalar.ObservationMode.read_discriminant])

/-- The call for one message, with a worker and what it heard before. -/
scoped notation "take" => cpu.rounds.take true false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires
scoped notation "round" => cpu.rounds.run_round true false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires
scoped notation "early" => cpu.rounds.merge_early true false false lists.store.heap lists.store.map lists.search.ops ThreadCase.wires

open Lean Elab Command Term Meta in
/-- `kept f := e by tac` is `value f := e by tac`, but each state of an LP in the value gets a name of its own: `f_state0`, `f_state1` and so on. Then a later call does not look into a state that it does
    not need. -/
elab "kept " f:ident " := " e:term " by " tac:tacticSeq : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermAndSynthesize e none)
  let ty ← whnfR (← inferType e)
  let some α := ty.getAppArgs[0]? | throwError "not a program"
  let result ← mkFreshExprMVar (some α)
  let ok' (v : Expr) := mkApp2 (mkConst ``Aeneas.Std.Result.ok ty.getAppFn.constLevels!) α v
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e (ok' result))
  let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  unless rest.isEmpty do throwError "{rest}"
  let v ← instantiateMVars result
  if v.hasExprMVar then throwError "the value has a hole{indentExpr v}"
  let title := (← getCurrNamespace) ++ f.getId
  let define (title : Name) (type v : Expr) : MetaM Unit := do
    addDecl (.defnDecl (mkDefinitionValEx title [] type v .abbrev .safe [title]))
    enableRealizationsForConst title
  let states ← IO.mkRef (#[] : Array Expr)
  let v ← Core.transform v (pre := fun t => do
    unless t.isAppOf ``scalar.TransitionState.mk do return .continue
    let old ← states.get
    if let some i := old.findIdx? (· == t) then return .done (mkConst (title.appendAfter s!"_state{i}"))
    let own := title.appendAfter s!"_state{old.size}"
    MetaM.run' (define own (mkConst ``scalar.TransitionState) t)
    states.modify (·.push t)
    return .done (mkConst own))
  define title α v
  let equation := title.appendAfter "_eq"
  addDecl (.thmDecl (TheoremVal.mk (ConstantVal.mk equation [] (← mkEq e (ok' (mkConst title)))) (← instantiateMVars goal) [equation]))
  logInfo m!"{f.getId} is{indentExpr v}"

open Lean in
/-- `serial_step b ← a` is `driver_step` for this run: the calls of the step of the driver that follows the step `a`. The call of the handler goes one step after the other, which takes a small part of
    the time. -/
scoped macro "serial_step " b:ident " ← " a:ident : command => do
  let old (s : Name) := mkIdent (a.getId ++ s)
  let new (s : Name) := mkIdent (b.getId ++ s)
  let (q, x, l, ts) := (old `out, old `state, old `children, old `requests)
  let (time, popped, event, target, node, handler, shown, taken) :=
    (new `time, new `popped, new `event, new `target, new `node, new `handler, new `shown, new `taken)
  let compiled := mkIdent `compiled
  `(evaluation $time := fel.ScalarFutureEvents.peek_min_time_ns FelProof.Live.Lists.heap FelProof.Live.Lists.timers FelProof.Live.Lists.storage $q
      using [$q:ident, FelProof.Live.Lists.heap, FelProof.Live.Lists.timers, FelProof.Live.Lists.storage, drain_lit]
    evaluation $popped := fel.ScalarFutureEvents.pop_hot FelProof.Live.Lists.heap FelProof.Live.Lists.timers FelProof.Live.Lists.storage $q
      using [$q:ident, FelProof.Live.Lists.heap, FelProof.Live.Lists.timers, FelProof.Live.Lists.storage, drain_lit]
    literal $event := eventOf $popped
    evaluation $target := scalar.dispatch_target ($compiled).nodes.deref $event using [$event:ident]
    literal $node := (targetOf $target).1
    literal $handler := (targetOf $target).2
    value $shown := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into (HPCC := true) (SPRAY := false) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
      $x $node $handler $event $l by acts [$x:ident, $l:ident, $event:ident, $node:ident, $handler:ident]
    literal $(new `after) := $(shown).2.1
    literal $(new `children) := $(shown).2.2
    value $taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := true) (SPRAY := false) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
      $(new `after) $ts by acts [$(new `after):ident, $ts:ident]
    literal $(new `state) := $(taken).1
    literal $(new `requests) := $(taken).2
    literal $(new `rest) := $(popped).2
    evaluation $(new `out) := drained $(new `rest) $(new `children).val using
      [drained, added, $(new `rest):ident, $(new `children):ident, FelProof.Live.Lists.heap, FelProof.Live.Lists.timers, FelProof.Live.Lists.storage, drain_lit, place_cons, place_nil,
        FelProof.Live.Lists.same, FelProof.Live.Lists.copy])

end DispatchProof.Accept.Hpcc.Whole
