import Proof.Dispatch.OnSpec.SwiftCalls

/-! # The senders and the receivers in every state of a run with Swift

The checks of the validator put each Swift sender and each Swift receiver in a valid state (`Vetted`), and each step of
the run keeps it so. The same holds for the senders of the other transports and for the receivers of TCP, because the
Swift steps do not write them. `healthy` says all of it for every step of a run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv RingInv senderConfigOf)

/-- **The LP is in a good state**: each Swift sender and each Swift receiver of the host is valid, and what the steps of
    the other transports need holds too. A switch has none of them. -/
def Healthy (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨id, .host, slot⟩, st =>
    (∀ s₀, net.host_states.val[slot]? = some s₀ → List.Forall₂ SwiftKept s₀.generators.val st.privateState.rest.state.generators.val) ∧
      Rings net st.privateState.rest ∧ (Unstaged net → Senders net ⟨id, .host, slot⟩ st) ∧ Listens net st.privateState.rest.state.tcp_receivers
  | ⟨_, .switch, _⟩, _ => True

private theorem compose {T : Type} {P Q : T → T → Prop} (step : ∀ {x y z}, P x y → Q y z → P x z) {l m n : List T}
    (one : List.Forall₂ P l m) (two : List.Forall₂ Q m n) : List.Forall₂ P l n := by
  induction one generalizing n with
  | nil => cases two; exact .nil
  | cons h _ ih => cases two with | cons h' t => exact .cons (step h h') (ih t)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- A Swift step does not write a sender of another transport. -/
theorem Sound.moved {net : image.SimulationImage} {s₀ : image.HostState} {k : HostArm.Kept} {g₀ g g' : image.FlowGeneratorState}
    (move : SwiftMoved k a g g') (shared : Moved false k a g g' → Sound net s₀ g₀ g')
    (sound : Sound net s₀ g₀ g) : Sound net s₀ g₀ g' := by
  have other : ∀ {q g'}, g.kind = .Swift q → Sound net s₀ g₀ g' := fun kind =>
    ⟨fun r₀ is plain => (by obtain ⟨_, kind', _⟩ := sound.pair r₀ is plain; cases kind.symm.trans kind'),
      fun d₀ is => (by obtain ⟨_, kind', _⟩ := sound.source d₀ is; cases kind.symm.trans kind')⟩
  cases move with
  | shared move => exact shared move
  | heard step => obtain ⟨_, _, _, _, _, _, kind, _⟩ := step; exact other kind
  | revived kind _ => exact other kind

/-- **Each step keeps the senders of queue pairs and of DCQCN in a good state.** -/
theorem swift_senders (hpcc : r.HPCC = false) (flat : Unstaged r.net) (now : OccursAt r.net slot input.privateState.rest)
    (call : SwiftCall r h id slot a mark input seq rows req res) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (old : Senders r.net ⟨id, .host, slot⟩ input) : Senders r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have path := swift_moves hpcc (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call
  have image := now.occurs.image
  have counted := now.occurs.counted
  have alone := now.unstaged flat
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  refine compose (P := Sound r.net s₀) (Q := Relation.ReflTransGen (SwiftMoved input.privateState.rest a)) (fun {g₀ _ _} sound path => ?_)
    (old s₀ first) path
  induction path with
  | refl => exact sound
  | tail _ last ih =>
    refine ih.moved last fun last => ⟨fun r₀ kind₀ cumulative => ?_, fun d₀ kind₀ => ?_⟩
    · obtain ⟨r1, kind, flow, good⟩ := ih.pair r₀ kind₀ cumulative
      obtain ⟨r2, kind', flow', good'⟩ := good.moved last alone counted (plain _ (flow ▸ cumulative)) kind
      exact ⟨r2, kind', flow'.trans flow, good'⟩
    · obtain ⟨d1, kind, fed⟩ := ih.source d₀ kind₀
      rw [← image] at fed time ⊢
      exact fed.moved last alone time kind

/-- **Each step keeps the receivers of TCP.** A segment is a step of a run without Swift. -/
theorem swift_listens (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (call : SwiftCall r h id slot a mark input seq rows req res)
    (old : Listens r.net input.privateState.rest.state.tcp_receivers) : Listens r.net res.nextState.privateState.rest.state.tcp_receivers := by
  have keep : ∀ {k : HostArm.Kept}, k.state.tcp_receivers = input.privateState.rest.state.tcp_receivers → Listens r.net k.state.tcp_receivers := by
    intro k same; rw [same]; exact old
  cases call with
  | common call =>
    rcases host_hears call with kept | ⟨kind, _, _, _, _, _, _, takes, wrote⟩
    · exact keep kept
    · obtain ⟨_, _, _, _, position, r0, r', _, n, ⟨named, transfer⟩, at', writes, reception, _⟩ :=
        takes.refines (Listens.ready now (told kind) old)
      rw [wrote, writes]
      intro r1 mem
      rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
      · exact old r1 mem
      · exact ⟨n, by rw [reception.1, named]; exact transfer, reception.2.2.2.1⟩
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact old
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact old
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact old
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    exact old
  | reopens _ does follows =>
    rw [follows.rest]
    obtain ⟨packet, first, gens, ticks, came, base, opens, rfl⟩ := does
    refine keep (k := { first.rest with state := { first.rest.state with generators := gens } }) ((replies_swift base).2.2.resolve_right ?_)
    rintro ⟨p, header, came', kind⟩
    cases came.once came'
    rw [kind] at opens; exact opens.elim
  | drain _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact old
  | alarm _ _ _ does follows =>
    rw [follows.rest]
    cases does with
    | stale => exact old
    | due R => exact old

/-- **Each step of a host keeps it in a good state.** -/
theorem Healthy.step (hpcc : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest)
    (told : a.kind = .RemoteArrival → Told r.net r.values.content a) (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val)
    (call : SwiftCall r h id slot a mark input seq rows req res) (old : Healthy r.net ⟨id, .host, slot⟩ input) :
    Healthy r.net ⟨id, .host, slot⟩ res.nextState := by
  obtain ⟨pairs, rings, senders, hears⟩ := old
  refine ⟨fun s₀ first => ?_, swift_rings call rings, fun flat => swift_senders hpcc flat now call time (senders flat),
    swift_listens now told call hears⟩
  have path := swift_moves hpcc (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call
  refine compose (P := SwiftKept) (Q := Relation.ReflTransGen (SwiftMoved input.privateState.rest a)) (fun {_ _ _} kept path => ?_)
    (pairs s₀ first) path
  induction path with
  | refl => exact kept
  | tail _ last ih => exact ih.moved last

/-- **The first state of a host is good**: the validator checked it. -/
theorem Healthy.start {im : image.SimulationImage} {via : Wiring.Choices} (p : Start.Passed im via) (bound : Start.Bound im)
    (vetted : Vetted im) {s₀ : image.HostState} {st : RoleState Rows .host} (first : im.host_states.val[slot]? = some s₀)
    (senders : st.privateState.rest.state.generators = s₀.generators)
    (rings : st.privateState.rest.state.swift_receivers = s₀.swift_receivers)
    (tcp : st.privateState.rest.state.tcp_receivers = s₀.tcp_receivers) : Healthy im ⟨id, .host, slot⟩ st := by
  have inS := List.mem_of_getElem? first
  refine ⟨fun s₁ first' => ?_, ?_, fun _ s₁ first' => ?_, ?_⟩
  · cases first.symm.trans first'
    rw [senders]; exact List.forall₂_same.mpr fun g mem => vetted.sender inS mem
  · unfold Rings receiversOf
    rw [rings]; exact fun r mem => ⟨vetted.receiver inS mem, s₀, inS, r, mem, rfl⟩
  · cases first.symm.trans first'
    rw [senders]; exact List.forall₂_same.mpr (started p bound s₀ inS)
  · rw [tcp]; exact heard bound s₀ inS

/-- **In every state of a run with Swift, each host is in a good state.** -/
theorem healthy {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (bound : Start.Bound im) (vetted : Vetted im) (own : r.net = im)
    (hpcc : r.HPCC = false) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Healthy im f.node f.input := by
  subst own
  refine (run.loop.always (Healthy r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      obtain ⟨s₀, first, copy⟩ : ∃ s₀, r.net.host_states.val[slot]? = some s₀ ∧ Start.HostCopy s₀ h := by
        have inside := (List.getElem?_eq_some_iff.mp host).1
        have inside' : slot < r.net.host_states.val.length := by rw [(List.forall₂_iff_get.mp start.hosts).1]; exact inside
        have := (List.forall₂_iff_get.mp start.hosts).2 slot inside' inside
        simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp host).2] at this
        exact ⟨_, List.getElem?_eq_getElem inside', this⟩
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators ∧
          (before.localState ⟨id, .host, slot⟩).privateState.rest.state.swift_receivers = s₀.swift_receivers ∧
          (before.localState ⟨id, .host, slot⟩).privateState.rest.state.tcp_receivers = s₀.tcp_receivers := by
        rw [state, copy.1]; exact ⟨rfl, rfl, rfl⟩
      exact Healthy.start p bound vetted first same.1 same.2.1 same.2.2
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    have time := Run.within run.serial f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called pending eq time
    subst parent
    cases role with
    | switch => trivial
    | host =>
      subst eq
      exact Healthy.step hpcc (occurs sync member) (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl)))
        (time.trans_eq stop) (swift_call hpcc called) old

end DispatchProof.OnSpec
