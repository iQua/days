import Proof.Dispatch.OnSpec.SwiftCalls

/-! # The receivers in every state of a run with Swift

The checks of the validator put each Swift receiver in a valid state (`Vetted`), and each step of the run keeps it so. The same holds for the
receivers of TCP. `healthy` says both for every step of a run. `swift_stands` says it of the senders and of the other receivers. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (RingInv)

/-- **The receivers of the LP are in a good state.** A switch has none. -/
def Healthy (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, st => Rings net st.privateState.rest ∧ Listens net st.privateState.rest.state.tcp_receivers
  | ⟨_, .switch, _⟩, _ => True

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- **The first state of a host is good**: the validator checked it. -/
theorem Healthy.start {im : image.SimulationImage} (bound : Start.Bound im)
    (valid : ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).swift, RingInv r) {s₀ : image.HostState} {st : RoleState Rows .host} (inS : s₀ ∈ im.host_states.val)
    (rings : st.privateState.rest.state.swift_receivers.map (·.receivers.val) = s₀.swift_receivers.map (·.receivers.val))
    (tcp : receiverSide st.privateState.rest.state.tcp_receivers = receiverSide s₀.tcp_receivers) :
    Healthy im ⟨id, .host, slot⟩ st := by
  refine ⟨?_, ?_⟩
  · unfold Rings receiversOf
    rw [rings]; exact fun r mem => ⟨valid s₀ inS r mem, s₀, inS, r, mem, rfl⟩
  · exact (heard bound s₀ inS).congr tcp

/-- **In every state of a run with Swift, each host is in a good state.** -/
theorem healthy {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (bound : Start.Bound im) (valid : ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).swift, RingInv r) (own : r.net = im)
    (hpcc : r.HPCC = false) (fits : r.fits = Edges.Fits r.net)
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
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.swift_receivers.map (·.receivers.val) = s₀.swift_receivers.map (·.receivers.val) ∧
          receiverSide (before.localState ⟨id, .host, slot⟩).privateState.rest.state.tcp_receivers = receiverSide s₀.tcp_receivers := by
        rw [state, copy.1]; exact ⟨swiftRows_withoutBitmaps _, receiverSide_withoutOptions _⟩
      exact Healthy.start bound valid (List.mem_of_getElem? first) same.1 same.2
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called pending eq
    subst parent
    cases role with
    | switch => trivial
    | host =>
      subst eq
      have call := swift_call hpcc branch called
      exact ⟨swift_rings call old.1, swift_listens (occurs sync member) (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) call old.2⟩

end DispatchProof.OnSpec
