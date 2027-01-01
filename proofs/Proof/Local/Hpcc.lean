import Proof.Local.Barrier
import Proof.Local.AheadAdmit
import Proof.Local.AheadArrival
import Proof.Local.AheadReady
import Proof.Local.AheadTimeout
import Proof.Local.AheadPacing
import Proof.Local.HostSource
import Proof.Local.SwitchTxReady

/-! # The call of a worker in a run with HPCC

The serial engine installs the telemetry record of a packet at the next LP when the packet leaves. A worker puts the record into its
outbox, and the owner of the next LP installs it at the barrier. So during a round some records are on their way: the state `k` is the
serial state `g` without them, and the state of a worker is the part of `k` that belongs to its LP. One call keeps this relation, and
the record that it sends is on its way after it. The blocks of a reply with SACK leave the serial state of the LP in the same call (`Hands`), and
the state of the worker is the part of the serial state before this handover. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (sprays)
open DispatchProof.Completion (bound same)

variable {W : Way} {g k l g' k' l' : State} {n m : Node} {A : Owned} {parent : event.Event} {children c c' : alloc.vec.Vec event.Event} {h : model.TransitionHandler} {C : Bool} {z : State}

/-! ## The serial state with and without the records on their way -/

/-- No record that the call reads is on its way: that of the packet that arrives, or that of a packet that waits and may start now. -/
def Unsent (W : Way) (n : Node) (g : State) (p : event.PayloadId) : model.TransitionHandler → Prop
  | .HostTxReady => Waited W n g
  | .SwitchTxReady => ∀ c, Quiet W (home n).val c g
  | .HostRemoteArrival => W.host (home n).val p.val = none
  | .SwitchRemoteArrival => ∀ c, W.port (home n).val c p.val = none
  | _ => True

set_option maxHeartbeats 1600000 in
/-- **The call does the same without the records on their way**, but it puts the record that it sends into an outbox. -/
theorem dispatch_follow {net : image.SimulationImage} (X : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (alone : g.has_selective_roce = false) (own : Unsent W n g parent.payload h) :
    Follow (Steps fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed W net (x.1, x.2.2) (y.1, y.2.2) ∧ Announced y.2.2 y.2.1)
      (scalar.TransitionState.dispatch_selected true false C g n h parent children none) (scalar.TransitionState.dispatch_selected true false C k n h parent children (some fresh)) := by
  unfold scalar.TransitionState.dispatch_selected
  have stays : Mails net W W fresh.val := .none
  have empty (c) : Announced (some fresh) c := .fresh
  cases h <;> dsimp only [Unsent] at own ⊢ <;> walk

/-! ## The part of a worker -/

/-- What a call needs to know, and the packets that it owns. These are the premises of the theorems about the same events in a run without HPCC. -/
inductive Fits (n : Node) (g l : State) (parent : event.Event) : model.TransitionHandler → Owned → Prop
  | source : n.kind = .Host → (∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) → Fits n g l parent .HostPacketArrival (starting (· = parent.payload.val))
  | hostReady : n.kind = .Host → (waiting l).Nodup → Roots g.image n l.hosts → (∀ p, SwitchArm.saved g.packets p = 0#u32) → l.has_selective_roce = false → Fits n g l parent .HostTxReady nothing
  | hostComplete : (SwitchArm.saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1) → Fits n g l parent .HostTxComplete (.finishes parent.payload)
  | hostArrival : n.kind = .Host → Chosen n g → (∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) → parent.payload.val ∉ waiting l →
      Fits n g l parent .HostRemoteArrival (arrival parent.payload)
  | pacing : n.kind = .Host → (∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) → parent.payload.val ∉ waiting l →
      Fits n g l parent .HostPacingTimer (starting fun p => p = parent.payload.val ∧ ∃ x, packets g p = some x ∧ held x.descriptor.kind = false)
  | timeout : n.kind = .Host → Chosen n g →
      (∀ x, packets g parent.payload.val = some x → token x.descriptor.kind = true → packets l parent.payload.val ≠ none) →
      Fits n g l parent .HostRetransmissionTimeout nothing
  | switchReady : n.kind = .Switch → (queued l).Nodup → (∀ p, SwitchArm.saved g.packets p = 0#u32) → Fits n g l parent .SwitchTxReady (leaving l)
  | switchComplete : n.kind = .Switch → (SwitchArm.saved g.packets parent.payload.val ≠ 0#u32 → sent (packets g parent.payload.val) = 1) → Fits n g l parent .SwitchTxComplete (.finishes parent.payload)
  | switchArrival : n.kind = .Switch → Sole l → (∀ y, packets l parent.payload.val = some y → Small g.image y.descriptor) → (∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) → parent.payload.val ∉ queued l →
      Fits n g l parent .SwitchRemoteArrival (arrival parent.payload)

/-- The counter for the look-ups of a stage is outside the relation. -/
theorem Part.scans (P : Part n g l) (v w) : Part n { g with stage_probe := v } { l with stage_probe := w } := { P with }
theorem Twin.scans {v w} (T : Twin n A ({ g with stage_probe := v }, { l with stage_probe := w }) g' l') : Twin n A (g, l) g' l' := { T with }

/-- What the call of the serial engine did with SACK blocks: `z` is the state without the handover. Only a start hands blocks over. -/
def Hands (C : Bool) (h : model.TransitionHandler) (n : Node) (parent : event.Event) (g : State) (children c : alloc.vec.Vec event.Event) (z y : State) : Prop := match h with
  | .HostTxReady => HostHanding C n parent children c z y
  | .SwitchTxReady => Switched true C n parent g children c z y
  | _ => y = z

/-- The handover changes only tables of SACK blocks. -/
theorem Hands.rowed (whole : z.local_node = none) (H : Hands C h n parent g children c z g') : Rowed z g' := by
  unfold Hands at H
  split at H
  · exact (H.handed whole).rowed
  · exact (H.handed whole).rowed
  · exact H ▸ .refl z

/-- **A call does the same on the state of a worker** as on the serial state, and it sends the same record. The state of the worker is the part of
    the serial state before the handover of the SACK blocks. -/
theorem dispatch_hpcc_same {out out' : Outgoing} {o o' : Option Outgoing} (P : Part n g l) (off : g.spray = none) (plain : g.image.spray = none) (alone : g.has_selective_roce = false)
    (fits : Fits n g l parent h A)
    (serial : scalar.TransitionState.dispatch_selected true false C g n h parent children (some out) = ok (.Ok (), g', c, o))
    (local' : scalar.TransitionState.dispatch_selected true false C l n h parent children (some out') = ok (.Ok (), l', c', o')) :
    c = c' ∧ (∃ z, Hands C h n parent g children c z g' ∧ Twin n A (g, l) z l') ∧ Boxed true (some out) (some out') o o' := by
  unfold scalar.TransitionState.dispatch_selected at serial local'
  obtain ⟨v, _, serial⟩ := bound serial
  obtain ⟨w, _, local'⟩ := bound local'
  have P := P.scans v w
  have on : false = g.spray.isSome := by rw [off]; rfl
  have free (d : Packet) : sprays g.image d = false := no_choice plain d
  have ready {A : Nat → Prop} : Ready n A (⟨{ g with stage_probe := v }, { l with stage_probe := w }⟩ : State × State) := fun _ _ _ _ s => by rw [free] at s; cases s
  have bare : Plain { g with stage_probe := v } { l with stage_probe := w } parent.payload := fun _ _ _ => by dsimp only; rw [off]; rfl
  cases fits with
  | source host fresh =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨e, T⟩ := host_packet_arrival_same P host fresh (fun h => by cases h) run run'
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | hostReady host once roots dry worker =>
    obtain ⟨e, box, z, over, T, _⟩ := host_starts P host once dry roots ready (S := false)
      (fun h => (Bool.false_ne_true h).elim) .on (fun _ => ⟨alone, worker⟩) serial local'
    exact ⟨e, ⟨z, over, (T rfl).scans⟩, box⟩
  | hostComplete single =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨e, T⟩ := host_tx_complete_same P on single run run'
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | hostArrival host which fresh out' =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨T, e⟩ := remote_arrival_hpcc (P.twin (arrival parent.payload) fun _ h => h ▸ fresh) host rfl out' ⟨which.flag, which.bare⟩ alone on bare _ _ run run' _ _ rfl rfl
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | pacing host fresh out' =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨T, e⟩ := pacing_agree (P.twin (starting fun p => p = parent.payload.val ∧ ∃ x, packets g p = some x ∧ held x.descriptor.kind = false)
      fun _ (h : _ ∧ _) => h.1 ▸ fresh) host out' on
      (fun x here tok => have own := ⟨rfl, x, here, tok⟩; ⟨own, own, by dsimp only; rw [off]; rfl⟩) _ _ run run' _ _ rfl rfl
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | timeout host which known =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨T, e⟩ := timeout_hpcc_agree (P.twin nothing fun _ h => h.elim) host ⟨which.flag, which.bare⟩ alone known _ _ run run' _ _ rfl rfl
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | switchReady at' once dry =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a, b⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a', b'⟩, run', two⟩ := bound local'
    dsimp only [uncurry] at one two
    cases r with
    | Err => stopped one
    | Ok =>
    cases r' with
    | Err => stopped two
    | Ok =>
    kept one; kept two
    cases same one; cases same two
    have ⟨e, box, z, over, T⟩ := switch_start_same P at' ready
      (fun p old => old.1 ((P.sprays.same p).missing (by
        change picked g.spray p = none; rw [off]; rfl))) once dry .on run run'
    exact ⟨e, ⟨z, over, T.scans⟩, box⟩
  | switchComplete at' single =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨e, T⟩ := switch_tx_complete_same P on at' single run run'
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩
  | switchArrival at' sole small fresh out' =>
    dsimp only at serial local'
    obtain ⟨⟨r, x, a⟩, run, one⟩ := bound serial
    obtain ⟨⟨r', x', a'⟩, run', two⟩ := bound local'
    cases same one; cases same two
    have ⟨T, e⟩ := switch_remote_arrival_agree (P.twin (arrival parent.payload) fun _ h => h ▸ fresh) at' (fun _ => id) sole small rfl out' ready bare on _ _ run run' _ _ rfl rfl
    exact ⟨e, ⟨_, rfl, T.scans⟩, .none⟩

/-! ## Both together -/

/-- The worker put the records `ms` into its outbox. The descriptor that comes with a record may differ in the congestion bit. -/
def Posted (ms : List scalar.hpcc.OutboundHpccInt) (out : Outgoing) (o : Option Outgoing) : Prop :=
  ∃ v ms', o = some v ∧ v.val = out.val ++ ms' ∧ List.Forall₂ (fun a b => b.target = a.target ∧ b.record = a.record ∧ Near a.packet b.packet) ms ms'

/-- **A call of the serial engine and the call of a worker in a run with HPCC.** `k` is the serial state without the records on their way.
    The two calls schedule the same events and write the same records, and the relation holds again after them. The record that the call
    sends is on its way then: the serial engine has it at the next LP, and the worker has it in its outbox. The arrival of its packet there is
    among the events. If the call sends a reply with SACK blocks, then `z` still has the blocks at `n`, and `k'` has them at the next LP. -/
theorem call_hpcc {out : Outgoing} {o o' : Option Outgoing} (X : Ahead W g k) (P : Part n k l) (off : g.spray = none) (plain : g.image.spray = none) (alone : g.has_selective_roce = false)
    (own : Unsent W n g parent.payload h) (fits : Fits n k l parent h A)
    (serial : scalar.TransitionState.dispatch_selected true false C g n h parent children none = ok (.Ok (), g', c, o))
    (local' : scalar.TransitionState.dispatch_selected true false C l n h parent children (some out) = ok (.Ok (), l', c', o')) :
    c = c' ∧ ∃ W' k' z ms, Ahead W' g' k' ∧ Hands C h n parent k children c z k' ∧ Twin n A (k, l) z l' ∧ Mails g.image W W' ms ∧ Posted ms out o' ∧
      ∀ m ∈ ms, ∃ e ∈ c.val, e.kind = .RemoteArrival ∧ e.target = m.target ∧ e.payload = m.packet.id := by
  have ⟨spray, image, selective, packets', local''⟩ : k.spray = g.spray ∧ k.image = g.image ∧ k.has_selective_roce = g.has_selective_roce ∧ k.packets = g.packets ∧ k.local_node = g.local_node := by
    rw [X.rest]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r, k', d, box⟩, run, a, b, eq, eq', rfl, ⟨g₁, k₁, W', ms, one, two, B, sent⟩, told⟩ :=
    dispatch_follow X (local'' ▸ P.whole) rfl (packets' ▸ P.store) alone own _ serial ⟨_, rfl⟩
  cases eq; cases eq'; cases one; cases two
  obtain ⟨rfl, ⟨z, over, T⟩, boxed⟩ := dispatch_hpcc_same P (spray ▸ off) (image ▸ plain) (selective ▸ alone) fits run local'
  refine ⟨rfl, W', k', z, ms.val, B.1, over, T, sent, ?_, told _ rfl⟩
  cases boxed with
  | none => exact ⟨out, [], rfl, by simp, by simp [fresh]⟩
  | one _ near a b => exact ⟨_, _, rfl, b, by rw [a]; simpa [fresh] using near⟩

/-- **A call for another LP keeps the part of `n`**, up to the handover of SACK blocks. `alone` and `bits` are about a packet that waits at the switch of the
    call: `n` has it only while it transmits it, and the call changes at most its congestion bit. -/
theorem call_hpcc_elsewhere {j j' : State} (T : Twin m A (k, j) z j') (P : Part n k l) (apart : Apart m n)
    (share : ∀ p, sent (packets l p) + sent (packets j p) ≤ sent (packets k p))
    (away : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters ≠ 0) (first : ∀ p, A.first p → packets l p = none)
    (single : ∀ p, SwitchArm.saved k.packets p ≠ 0#u32 → sent (packets k p) = 1)
    (alone : ∀ p, A.stamped p → ∀ y, packets l p = some y → y.resident.transmitters ≠ 0 ∧ ∀ x₀ x, packets k p = some x₀ → packets z p = some x → Near x.descriptor x₀.descriptor := by exact fun _ h => h.elim) : Part n z l :=
  T.keeps P apart share away first single alone

end LocalProof
