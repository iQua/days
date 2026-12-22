import Proof.Dispatch.Union

/-! # Running the pinned body

Every obligation transfers from the cursor-free body to the pinned one.
`Implements` needs the view's private invariant to link the decoded
cursor to the machine's. A run of the pinned body is deterministic when
the cursor-free body is determinate, and each of its frames is also a
transition of the cursor-free body. `Lawful.lean` proves F1 to F5 for such
a run. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}
    {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y} {marks : Mark}
    {log : List (Visit H M X)} {frames : List (Frame S)}
    {finish : RoundState S} {drained : List Event} {bounds : BoundFamily}
    {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}

theorem pinned_graph {n : NodeDescriptor} {e : Event} {input : RoleState S n.kind}
    {r : TransitionResult S n.kind} (tr : graph (pinned body cursor) n e input r) :
    graph body n e input r := by
  obtain ⟨a, m, b, rfl, ret⟩ := tr
  exact ⟨a, m, b, rfl,
    ⟨ret.target, ret.selected, ret.called.1, ret.empty, ret.batch, ret.children, ret.request⟩⟩

theorem Functional.pinned (det : Determinate body) : Functional (pinned body cursor) cursor :=
  ⟨fun call => call.2, fun left right => det left.1 right.1⟩

theorem Protocol.pinned (protocol : Protocol image body) : Protocol image (pinned body cursor) where
  laws :=
    { ids := protocol.laws.ids
      oracle := protocol.laws.oracle
      targets := fun n e input r tr => protocol.laws.targets n e input r (pinned_graph tr)
      descriptors := fun n e input r tr => protocol.laws.descriptors n e input r (pinned_graph tr) }
  emit := fun call => by
    obtain ⟨blank, last, out, ret⟩ := protocol.emit call.1
    exact ⟨blank, last, out,
      ⟨ret.target, ret.selected, call, ret.empty, ret.batch, ret.children, ret.request⟩⟩
  timers := fun tr => protocol.timers (pinned_graph tr)
  effects := fun tr s wf mem input pending => protocol.effects (pinned_graph tr) s wf mem input pending

/-- The cursor of every actual call is the decoded one. -/
theorem Implements.pinned (impl : Implements image body marks v d)
    (link : CursorLinked image v cursor) : Implements image (pinned body cursor) marks v d := by
  intro x shown next before n h a old children previous timers slot
    sync wf live declared id branch call read ran taken
  obtain ⟨seq, rows, req, r, pub⟩ := impl sync wf live declared id branch call read ran taken
  exact ⟨seq, rows, req, r,
    ⟨⟨pub.op, pub.start.trans ((congrFun sync.cursor _).trans
        (link x before sync.valid _ declared).symm)⟩,
      pub.start, pub.batch, pub.marked, pub.requests, pub.write, pub.cursor, pub.valid⟩⟩

theorem Binding.pinned (binding : Binding c d image body v) (link : CursorLinked image v cursor) :
    Binding c d image (pinned body cursor) v :=
  ⟨binding.nodes, binding.stop, binding.slots, binding.protocol.pinned,
    Implements.pinned binding.handlers link⟩

variable (ex : Execution c d image (pinned body cursor) v q before x y last final log frames after)

include ex in
include ex in
include ex in
include ex in
include ex in
/-- The production run of the pinned body from a binding of the
    cursor-free body. `Lawful.lean` takes the execution from here. -/
theorem production_pinned (binding : Binding c d image body v)
    (link : CursorLinked image v cursor)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (start : v.cursor x = image.initialNextOriginSeq)
    (valid : v.valid x (prepared image fallback)) (startup : Startup c image q)
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image (pinned body cursor) v q (prepared image fallback) x y last final
        log frames after :=
  production (binding.pinned link) static roles fallback arena start valid startup memory ran

/-! ## The pin is satisfiable: `Loose` pinned to its private cursor -/

namespace Loose

theorem determinate : Determinate arm := fun left right =>
  eq_of_heq (left.2.2.2.2.2.trans right.2.2.2.2.2.symm)

/-- The private state of this family is the cursor. -/
def own : ∀ {k : NodeKind}, RoleState Blank k → Nat := fun s => s.privateState

theorem pinned_deterministic : TransitionDeterministic (graph (pinned arm own)) :=
  graph_deterministic (Functional.pinned determinate)

/-- The pinned body still returns, at cursor 2 from private cursor 2. -/
theorem pinned_returns :
    ∃ b : Reply, b.start = 2#u64 ∧
      Returned (pinned arm own) node parent false (input 2) (result 2#u64) b := by
  obtain ⟨last, out, batch⟩ := (batch_iff parent 2#u64 blank [child 2#u64]).mpr
    ⟨by scalar_tac, by change 0 + 1 ≤ Usize.max; scalar_tac, ⟨⟨rfl, rfl, rfl, by decide⟩, trivial⟩⟩
  exact ⟨⟨.HostRemoteArrival, 2#u64, blank, [child 2#u64], last, out, none⟩, rfl,
    ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩, rfl⟩, rfl, batch, rfl, trivial⟩⟩

end Loose

end DispatchProof
