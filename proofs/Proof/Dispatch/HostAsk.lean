import Proof.Dispatch.HostPick
import Proof.Dispatch.CompletionArm

/-! # The host asks its card for the next packet

After every change that may give the card work, the host asks it (`card::ask`, `executor/src/scalar/card.rs`). If the card
is idle, has no token yet, and `takes` names somebody, then the host gets a token: a ready event at this instant. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm
open CardSpec (Choice)

variable {x y : Rust} {s s' : image.HostState}

/-- **The card gets a token now**: it is idle, it has none, and it takes somebody. -/
def tokenDue (net : image.SimulationImage) (s : image.HostState) (seen : List Seen) : Bool :=
  s.in_service.isNone && !s.tx_ready_pending && (takes net s seen).isSome

/-- What `card::sends` tells of its choice: the position of the packet, or a class in which the sender waits. -/
structure Chosen (x : Rust) (s : image.HostState) (o : Option card.Choice) : Prop where
  choice : o.map HostArm.choice = takes x.image s (seenOf x s.queue.contents)
  queue : ∀ i id, o = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
    s.queue.contents[i.val]? = some id
  sender : ∀ place c, o = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : CardSpec.Class, c.val = k.val ∧
    place.val ∈ (card link).waiting k

/-- **`card::ask` gives the token of `tokenDue`**, and changes nothing else. -/
theorem ask_spec {packetOps : core.ops.function.Fn (packet_store.PacketStore ResidentPacket) event.PayloadId
      (core.result.Result image.PacketDescriptor ExecutionError)}
    {classOps : PfcControl.Switch.KindRead image.SimulationImage}
    (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {node : event.NodeId} {o : Option card.Choice}
    (reads : packetOps.call x.packets = resident_packet x.packets)
    (classes : ∀ f k, classOps.call x.image (f, k) = flow_class x.image f k)
    (seats : ∀ link, s.pfc = some link → Orderly link s.generators.val.length)
    (run : card.ask packetOps classOps node s x.packets x.image = ok (.Ok o, s')) :
    s' = { s with tx_ready_pending := s.tx_ready_pending || tokenDue x.image s (seenOf x s.queue.contents) } ∧
      o.isSome = tokenDue x.image s (seenOf x s.queue.contents) ∧ (o.isSome = true → Chosen x s o) := by
  unfold card.ask at run
  -- With a token on the way or a packet in service the card asks for nothing.
  have silent : tokenDue x.image s (seenOf x s.queue.contents) = false → (o, s') = (none, s) →
      s' = { s with tx_ready_pending := s.tx_ready_pending || tokenDue x.image s (seenOf x s.queue.contents) } ∧
        o.isSome = tokenDue x.image s (seenOf x s.queue.contents) ∧ (o.isSome = true → Chosen x s o) := by
    rintro no eq
    cases eq
    rw [no, Bool.or_false]
    exact ⟨rfl, rfl, by simp⟩
  obtain ⟨b, busy⟩ : ∃ b, s.in_service = b := ⟨_, rfl⟩
  cases b with
  | some _ =>
    rw [busy] at run
    cases same run
    exact silent (by simp [tokenDue, busy]) rfl
  | none =>
  rw [show core.option.Option.is_some s.in_service = false by rw [busy]; rfl] at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨b, pending⟩ : ∃ b, s.tx_ready_pending = b := ⟨_, rfl⟩
  cases b with
  | true =>
    simp only [pending, ite_true] at run
    cases same run
    exact silent (by simp [tokenDue, pending]) rfl
  | false =>
  simp only [pending, Bool.false_eq_true, ite_false] at run
  obtain ⟨r, sends, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o1 =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨agree, queue, sender⟩ := sends_refines inv reads classes seats sends
  have may : tokenDue x.image s (seenOf x s.queue.contents) = o1.isSome := by
    simp only [tokenDue, busy, pending, ← agree, Option.isNone_none, Bool.not_false, Bool.true_and, Option.isSome_map]
  dsimp only at run
  cases o1 with
  | none =>
    cases same run
    exact silent may rfl
  | some c =>
    rw [may]
    cases same run
    exact ⟨by simp, rfl, fun _ => ⟨agree, queue, sender⟩⟩

/-- `tokenDue` reads neither the queue of the state nor what `erase` takes away besides the two flags. -/
theorem asks_takes (net : image.SimulationImage) (s : image.HostState) (seen : List Seen) :
    tokenDue net s seen = (s.in_service.isNone && !s.tx_ready_pending && (takes net (erase s) seen).isSome) := by
  rw [takes_erase]; rfl

/-- The ready event that a host sends itself is the one of the shared suffix. -/
theorem ready_emit {target : event.NodeId} {payload : event.PayloadId} {cursor : U64} {parent : event.Event}
    {before : alloc.vec.Vec event.Event} (own : target = parent.target) :
    scalar.switch.ChildEmission.emit
        { target := target, kind := event.EventKind.TxReady, payload := payload, time_ns := parent.key.time_ns } target
        cursor parent before =
      scalar.pfc.egress.Suffix.emit (.Wake (some payload)) parent cursor before := by
  subst own; rfl

end DispatchProof.HostArm
