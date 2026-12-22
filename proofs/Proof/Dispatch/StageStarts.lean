import Proof.Dispatch.StageLanding

/-! # The stages that an event starts

Every event that counts something for a stage ends with the shipped `activate_causes`. `stages_started`
says what this call does, from any state and after any earlier events, and `Ensues` is the step of the
protocol. The arrivals and the ticks that complete a stage use both. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (sends)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {sentBits : SentBits}

/-- **The releases after the counters.** Without a cause no stage has moved, and none starts. -/
def Ensues (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (b : Board) (ms : List Begun) (c : Board) : Prop :=
  b.causes.causes.val = [] ∧ ms = [] ∧ c = b ∨ b.causes.causes.val ≠ [] ∧ Openings net node now sel b ms c

theorem Ensues.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c c' : Board}
    {ms ms' : List Begun} (one : Ensues net node now sel b ms c) (two : Ensues net node now sel b ms' c') :
    c' = c ∧ ms' = ms := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨some', one⟩ <;> rcases two with ⟨none', rfl, rfl⟩ | ⟨some2, two⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd ‹_› some2
  · exact absurd none' some'
  · exact one.once two

theorem Ensues.queued {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (one : Ensues net node now sel b ms c) : c.port.queue = line now b.port.queue (ms.flatMap Begun.burst) ∧ c.port.busy = b.port.busy := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨_, opens⟩
  · exact ⟨rfl, rfl⟩
  · exact opens.queued

/-- A sender that has begun does not start again. -/
theorem Openings.stays {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now sel b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.senders.val b.stages.val) {i : Nat}
    {g : image.FlowGeneratorState} {t : image.TcpGenerator} (at' : b.senders.val[i]? = some g) (kind : g.kind = .Tcp t)
    (begun : t.next_sequence.val ≠ 0) : c.senders.val[i]? = some g := by
  induction all with
  | done _ => exact at'
  | @more b b' b'' m ms one _ ih =>
    obtain ⟨K, sound1, _⟩ := one.kept sound low counted unreleased
    refine ih sound1 (K.counted counted) (K.unreleased unreleased) ?_
    obtain ⟨position, place, stage, waiting, g1, cause, ready, there, wait, refresh, take, first, at2, stages, start, senders, _⟩ := one
    have flow : g1.flow = cause.flow := by
      have := first_position_of first
      rw [refresh_table refresh] at this
      exact sound.finds rfl this at2
    have here : place.val = position.val := sound.sole at2 wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
    have off : stage.activated = false := by
      obtain ⟨_, o, eq, full⟩ := ready_full ready
      rw [there] at eq
      obtain rfl : some stage = o := eq
      exact (releasable full).1
    rw [senders, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne, at']
    intro eq
    rw [eq] at at2
    obtain rfl := Option.some.inj (at2.symm.trans at')
    exact begun (unreleased _ _ _ _ (here ▸ eq ▸ at') there off kind).2

/-- The work of an event after its counters: the stages that it may start. -/
abbrev workFrom (node : image.NodeDescriptor) (a : Raw) (causes : scalar.PendingCauses) (before : Children) :
    scalar.stage.Work := { node := node, parent := a, causes := causes, children := before }

/-- **What is left of an event after its counters**: nothing if no stage counted, and otherwise
    the release of the stages, followed only by rows of the trace. -/
def StageReleases (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (causes : scalar.PendingCauses)
    (before out : Children) : Prop :=
  (causes.causes.val = [] ∧ y = x ∧ out = before) ∨
    causes.causes.val ≠ [] ∧ ∃ ordinal z work, scalar.stage.activate SPRAY
      scalar.TransitionState.Insts.Days_executorScalarStageBatch x (workFrom node a causes before) = ok (.Ok ordinal, z, work) ∧
      (z.local_node = none → Traced z y) ∧ out = work.children

theorem stage_releases {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children}
    (run : scalar.host.TransitionState.activate_causes SPRAY x node a causes before = ok (.Ok (), y, out)) :
    StageReleases SPRAY x y node a causes before out := by
  unfold scalar.host.TransitionState.activate_causes at run
  obtain ⟨b, empty, run1⟩ := bound run
  clear run
  unfold scalar.PendingCauses.is_empty alloc.vec.Vec.is_empty at empty
  have test := same empty
  split at run1
  · cases same run1
    exact .inl ⟨by simp_all, rfl, rfl⟩
  · refine .inr ⟨fun nil => by simp_all, ?_⟩
    unfold scalar.host.TransitionState.activate_ready_collectives at run1
    simp only [core.mem.replace, uncurry] at run1
    obtain ⟨⟨r, y1, work1⟩, publish, run2⟩ := bound run1
    clear run1
    cases same run2
    unfold scalar.host.TransitionState.publish_progress at publish
    obtain ⟨⟨r1, z, work2⟩, act, publish1⟩ := bound publish
    clear publish
    cases r1 with
    | Err e => simp at publish1
    | Ok ordinal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, core.mem.replace] at publish1
    obtain ⟨pc, _, publish2⟩ := bound publish1
    obtain ⟨probe, note, publish3⟩ := bound publish2
    clear publish1 publish2
    obtain ⟨traced, rfl⟩ := finish_traced (x := { z with stage_probe := probe }) publish3
    exact ⟨ordinal, z, work2, act, traced, rfl⟩

/-- An event starts with no cause. -/
theorem no_causes {causes : scalar.PendingCauses}
    (run : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes) : causes = noCauses := by
  have made : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok noCauses := by
    simp [scalar.PendingCauses.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default, noCauses]
  exact (same (made.symm.trans run)).symm

/-- **What the starts at the end of an event did**, from the state `x` with the host `s`, and after the events
    `before`. `c` is the host after them, `ms` are the starts, and `q` is the new queue. -/
structure StageStarts (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (s : image.HostState) (i : stage_index.HostStageSlot)
    (causes : scalar.PendingCauses) (c : Board) (ms : List Begun)
    (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (last : U64) (before out : Children) : Prop where
  follows : Ensues x.image node.id a.key.time_ns s.roce_selective (boardOf x s i causes) ms c
  keeps : Keeps' s.roce_selective (boardOf x s i causes) c
  begins : AllBegin x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  timers : (armedIn s.roce_selective c.senders.val).Perm (armedIn s.roce_selective s.generators.val ++ ms.flatMap Begun.armed)
  stays : ∀ {p : Nat} {g : image.FlowGeneratorState} {t}, s.generators.val[p]? = some g → g.kind = .Tcp t →
    t.next_sequence.val ≠ 0 → c.senders.val[p]? = some g
  row : Rewritten x y node.state_slot.val (c.host s q last) { i with index := c.index }
  port : c.port = TcpBurst.portOf (sends s) y (c.host s q last)
  holds : Holds' x y a (ms.flatMap Begun.made)
  writes : Writes a s.next_origin_seq last before out (ms.flatMap Begun.ops)
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments
  /-- Without a TCP stage no segment joins the queue. -/
  quiet : (boardOf x s i causes).Plain → q = s.queue ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧
    c.port = TcpBurst.portOf (sends s) x s ∧ ms.flatMap Begun.burst = [] ∧ ms.flatMap Begun.armed = [] ∧
    ms.flatMap Begun.ops = ms.filterMap Begun.op ∧ ms.flatMap Begun.made = ms.filterMap Begun.packet

/-- **The end of an event that has counted for its stages**, on the shipped code. -/
theorem stages_started {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children} {s : image.HostState} {i : stage_index.HostStageSlot} (supplied : Supplied x node.id s i causes)
    (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (lane : SPRAY = false ∨ (boardOf x s i causes).Plain) (rest : StageReleases SPRAY x y node a causes before out) :
    ∃ c ms q last, StageStarts x y node a s i causes c ms q last before out := by
  rcases rest with ⟨none', rfl, rfl⟩ | ⟨some', ordinal, z, work, act, traced, rfl⟩
  · exact ⟨boardOf _ s i causes, [], s.queue, s.next_origin_seq,
      { follows := .inl ⟨none', rfl, rfl⟩, keeps := .refl _, begins := .nil, timers := by simp [boardOf], stays := fun at' _ _ => at'
        row := .refl host index, port := rfl, holds := ⟨supplied.store, by simp, fun _ _ => rfl, by simp⟩
        writes := ⟨[], .nil _ _, by simp [emits], rfl⟩, notes := .refl _ _, quiet := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }⟩
  · obtain ⟨c, ms, q, last, opens, _, R, port, H, W, N, quiet⟩ :=
      launched (work := workFrom node a causes before) supplied owner host index lane act
    obtain ⟨K, _, begins, timers⟩ := opens.kept supplied.sound supplied.low supplied.counted supplied.unreleased
    obtain ⟨host2, slot2⟩ := R.here host index
    obtain ⟨R', same'⟩ := (traced (R.whole supplied.whole)).rewritten host2 slot2
    have eq : packets y = packets z := by rw [packets, packets, same'.1]
    refine ⟨c, ms, q, last,
      { follows := .inr ⟨some', opens⟩, keeps := K, begins, timers, row := R.trans R', port := port.trans (same'.port rfl rfl rfl rfl).symm
        stays := fun at' kind begun => opens.stays supplied.sound supplied.low supplied.counted supplied.unreleased at' kind begun
        holds := ⟨by rw [same'.1]; exact H.store, fun p mem => by rw [eq]; exact H.fresh p mem,
          fun id other => by rw [eq]; exact H.kept id other, H.distinct⟩
        writes := W, notes := by rw [same'.2]; exact N, quiet := fun plain => ?_ }⟩
    obtain ⟨one, two⟩ := quiet plain
    exact ⟨one, same'.2.trans two, opens.bare plain supplied.sound supplied.low supplied.counted supplied.unreleased⟩

end DispatchProof.HostArm
