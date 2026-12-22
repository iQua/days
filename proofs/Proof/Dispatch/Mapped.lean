import Proof.Dispatch.Accepted
import Proof.Dispatch.AnswerCase

/-! # Where the packets of a run start

`Mapped` says that the course of each packet is the one that the accepted routes give
(`Wiring.courseOf`). From it follow all facts about the first LP of a course that the arms
ask for. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **The courses of the run are those of the accepted routes.** `placed` says that each
    sender of the image is at the source of its flow. -/
structure Mapped (r : Setting HeapT M A Y) (t : Tables r.d r.image) : Prop where
  tabled : Wiring.Tabled r.d r.image r.net t
  decoded : Wiring.Decoded r.image r.net (pathsOf r.values.chosen)
  course : r.course = Wiring.courseOf r.image r.net (pathsOf r.values.chosen)
  placed : ∀ m ∈ r.image.nodes, m.kind = .host → ∀ h, r.net.host_states.val[m.stateSlot]? = some h →
    ∀ g ∈ h.generators.val, ∃ f ∈ r.net.flows.deref.val, f.id = g.flow ∧ f.source.val = m.id

variable {t : Tables r.d r.image}

theorem Mapped.wiring (o : Mapped r t) : Wiring.Wired r.image r.net (pathsOf r.values.chosen) r.course := by
  rw [o.course]; exact Wiring.wired o.tabled o.decoded

/-- Data starts at the source of its flow. -/
theorem Mapped.head (o : Mapped r t) (listed : Listed r.image r.values.identity) {p : Nat} {u : SwitchArm.Facts}
    (known : r.values.identity p = some u) (data : u.kind = .data) {f : RustTime.image.FlowDescriptor}
    (mem : f ∈ r.net.flows.deref.val) (flow : f.id = u.flow) : (r.course p).head? = some f.source.val := by
  have is := listed.packet known
  have := Wiring.origin o.tabled o.decoded (p := p) mem (by rw [is, flow]) (by rw [is]; simp only [data]; rfl)
  rw [o.course, this, is]
  simp only [data, ite_true]

/-- For `Arriving.starts`. -/
theorem Mapped.together (o : Mapped r t) (listed : Listed r.image r.values.identity) {p q : Nat} {u v : SwitchArm.Facts}
    (one : r.values.identity p = some u) (two : r.values.identity q = some v) (same : u.flow = v.flow)
    (data : u.kind = .data) (data' : v.kind = .data) : (r.course q).head? = (r.course p).head? := by
  by_cases some' : ∃ f ∈ r.net.flows.deref.val, f.id = u.flow
  · obtain ⟨f, mem, flow⟩ := some'
    rw [o.head listed one data mem flow, o.head listed two data' mem (flow.trans same)]
  · have none' : ∀ {p u}, r.values.identity p = some u → u.kind = .data → (¬∃ f ∈ r.net.flows.deref.val, f.id = u.flow) →
        r.course p = [] := by
      intro p u known data off
      have pick : r.net.flows.deref.val.find? (·.id.val == (r.image.packetIdentity p).flow) = none := by
        refine List.find?_eq_none.mpr fun f mem eq => off ⟨f, mem, UScalar.eq_of_val_eq ?_⟩
        rw [listed.packet known] at eq
        simpa using eq
      rw [o.course]
      unfold Wiring.courseOf
      rw [pick, listed.packet known]
      simp only [data]
    rw [none' one data some', none' two data' (same ▸ some')]

/-- For `Timing.starts` and `Remote.starts`. -/
theorem Mapped.sender (o : Mapped r t) (listed : Listed r.image r.values.identity) {x : Rust} (still : Still r.net x)
    {h : RustTime.image.HostState} {n : NodeDescriptor} {p : Nat} {f : SwitchArm.Facts} (declared : n ∈ r.image.nodes)
    (host : n.kind = .host) (at' : (states x.hosts)[n.stateSlot]? = some h) (known : r.values.identity p = some f)
    (data : f.kind = .data) (sends : TcpTimeout.sends h f.flow = true) : n.id ∈ r.course p := by
  obtain ⟨g, mem, flow⟩ := List.any_eq_true.mp sends
  obtain ⟨s, here, g₀, mem₀, own⟩ := source_of still at' mem
  obtain ⟨d, inside, id, source⟩ := o.placed n declared host s here g₀ mem₀
  have := o.head listed known data inside (id.trans (own.trans (of_decide_eq_true flow)))
  exact source ▸ List.mem_of_mem_head? this

/-- The source of a flow is on the course of its data and of its notices, for the pacing
    timers. -/
theorem Mapped.waits (o : Mapped r t) (listed : Listed r.image r.values.identity) {x : Rust} (still : Still r.net x)
    {h : RustTime.image.HostState} {n : NodeDescriptor} {p : Nat} {f : SwitchArm.Facts} (declared : n ∈ r.image.nodes)
    (host : n.kind = .host) (at' : (states x.hosts)[n.stateSlot]? = some h) (known : r.values.identity p = some f)
    (later : Deferred f.kind) (sends : TcpTimeout.sends h f.flow = true) : n.id ∈ r.course p := by
  rcases later with data | notice
  · exact o.sender listed still declared host at' known data sends
  obtain ⟨g, mem, flow⟩ := List.any_eq_true.mp sends
  obtain ⟨s, here, g₀, mem₀, own⟩ := source_of still at' mem
  obtain ⟨d, inside, id, source⟩ := o.placed n declared host s here g₀ mem₀
  have is := listed.packet known
  have ids := flow_ids_unique t.channels.notifies.ids
  rw [o.tabled.flows] at ids
  have same : (r.image.packetIdentity p).flow = d.id.val := by
    rw [is, id.trans (own.trans (of_decide_eq_true flow))]
  have kind : (r.image.packetIdentity p).kind = .stageNotify := by rw [is]; exact notice
  have pick := Wiring.found_at ids inside same
  rw [o.course]
  unfold Wiring.courseOf
  simp only [pick, kind]
  simp [source]

/-- **The run starts with the token of each queue pair.** -/
def Setting.Tokens (r : Setting HeapT M A Y) : Prop :=
  ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → ∃ u, r.values.loaded p = some u ∧ u.2.kind = .RocePacingTimer

/-- A token stays as it was loaded. -/
theorem Mapped.token (o : Mapped r t) (start : r.Tokens) {arm : model.TransitionHandler} {body : Body Rows}
    (run : InRun r.d r.image r.facts r.course r.values arm body r.During) {x : Rust} {s : MachineState Rows}
    (there : r.During x s) {p : Nat} (ticks : (r.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ e, packets x p = some e ∧ e.descriptor.kind = .RocePacingTimer := by
  obtain ⟨u, loaded, kind⟩ := start _ ticks
  have away : r.course p = [] := by rw [o.course]; unfold Wiring.courseOf; rw [ticks]
  have now : SwitchArm.content x p = some u := run.tokens there _ u loaded away (by rw [ticks]; simp [Deferred])
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
  split at is
  · cases is
  · cases is; exact ⟨e, stored, kind⟩

/-- The answers of the run start at the target of their flow. -/
theorem Mapped.returns (o : Mapped r t) (given : Accepted r) (listed : Listed r.image r.values.identity) :
    HostArm.Returns r.image r.net r.values.identity r.course where
  nodes := given.count
  small := given.small
  starts {q u f} known back found := by
    obtain ⟨mem, flow⟩ := Wiring.flow_known found
    have is := listed.packet known
    have := Wiring.origin o.tabled o.decoded (p := q) mem (by rw [is, flow]) (by rw [is]; simp only [back]; rfl)
    rw [o.course]
    refine List.mem_of_mem_head? (this.trans ?_)
    rw [is]; simp [back]

end DispatchProof.Assembly
