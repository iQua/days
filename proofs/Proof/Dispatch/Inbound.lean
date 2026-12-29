import Proof.Dispatch.HostReply
import Proof.Dispatch.HostState

/-! # Shared steps of data that arrives at a host

Data of a transport borrows the parts of its host, notes the progress of the stages that wait
for its flow, claims the transmitter and queues an answer. Each lemma here says what one
successful call of such a step does. All read a host by `states` and `indices`, so they hold
for every form of the host store. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `y` is `x` with the host at `slot` changed to `h`. -/
def Rehomed (x y : Rust) (slot : Nat) (h : image.HostState) : Prop :=
  ∃ hs, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧ states hs = (states x.hosts).set slot h

/-- Writing back an entry keeps all others, and an unchanged index keeps the indices. -/
theorem rehomed {x : Rust} {slot : Usize} {at' : Nat} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (E : Entered x.hosts slot s i back) (same : slot.val = at') (h : image.HostState) :
    Rehomed x { x with hosts := back (some (h, i)) } at' h := by
  exact ⟨_, rfl, E.kept h, same ▸ E.stored h i⟩

/-- The state of a host, lent from any shape of the store. -/
theorem state_lent {x : Rust} {node : image.NodeDescriptor} {s : image.HostState}
    {back : core.result.Result image.HostState scalar.ExecutionError → Rust} (whole : x.local_node = none)
    (run : scalar.TransitionState.host_state_mut x node = ok (.Ok s, back)) :
    (states x.hosts)[node.state_slot.val]? = some s ∧ ∀ s', Rehomed x (back (.Ok s')) node.state_slot.val s' := by
  unfold scalar.TransitionState.host_state_mut at run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at run
  obtain ⟨⟨o, put⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨t, i⟩ := p
  cases same run
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  exact ⟨at' ▸ E.state, fun s' => by have := rehomed E at' s'; simpa only [whole] using this⟩

/-- **The borrow of a host's port.** -/
theorem port_lent {x : Rust} {node : image.NodeDescriptor} {p : scalar.HostPort × U64}
    {back : core.result.Result (scalar.HostPort × U64) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.port_mut x node = ok (.Ok p, back)) :
    ∃ h, (states x.hosts)[node.state_slot.val]? = some h ∧
      p = (Arrival.portOf h x.packets, h.sourced_packets) ∧
      ∀ port sourced, Rehomed x (back (.Ok (port, sourced))) node.state_slot.val (Arrival.Ported h port sourced) := by
  unfold scalar.TransitionState.port_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some q =>
  obtain ⟨h, i⟩ := q
  cases same run
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  exact ⟨h, at' ▸ E.state, rfl, fun port sourced => rehomed E at' _⟩

/-- **The transmitter is claimed** if it is idle and has no pending `TxReady`. -/
theorem claimed {busy : Option event.PayloadId} {pending ready after : Bool}
    (run : scalar.source.claim busy pending = ok (ready, after)) :
    ready = (busy.isNone && !pending) ∧ after = (pending || busy.isNone) := by
  unfold scalar.source.claim core.option.Option.is_none at run
  cases busy <;> cases pending <;> (cases same run; exact ⟨rfl, rfl⟩)

end DispatchProof.HostArm
