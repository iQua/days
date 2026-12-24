import Proof.Dispatch.Controls
import Proof.Dispatch.Pausing

/-! # The arrival of a pause frame, as a case of `host_remote_arrival`

The frame pauses or resumes one class of the host's link. If it empties the controller set of the class, the host asks its
card, because a sender or a queued packet of the class may go now. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- **What a pause frame does to the link control**: it changes the controller set of its class, at a link with PFC. The host
    asks its card if the frame releases the class. -/
def pauseControls : Controls := fun packet a _ link link' asks =>
  ∃ header change sets, packet.kind = .Pfc header ∧ link.is_pfc = ok true ∧
    Commands a header link.paused_by_controller change sets ∧ link' = { link with paused_by_controller := sets } ∧
    asks = change.released

/-- **What a pause frame does to its host.** -/
abbrev pauseReplies (sent : Sent) : Replies (Role Kept) := controlReplies sent pauseControls

/-- **The state and the event fix the step of a pause frame.** -/
theorem pause_once {sent : Sent} {k input a plan plan' timer timer'} (one : pauseReplies sent k input a plan timer)
    (two : pauseReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' :=
  controlReplies_once (fun one two => by
    obtain ⟨header, change, sets, kind, _, commands, rfl, rfl⟩ := one
    obtain ⟨header', change', sets', kind', _, commands', rfl, rfl⟩ := two
    obtain rfl : header = header' := by simpa using kind.symm.trans kind'
    obtain ⟨rfl, rfl⟩ := commands.once commands'
    exact ⟨rfl, rfl⟩) one two

theorem pause_fair : pauseControls.Fair where
  keeps := by
    rintro packet a egress ⟨sets0, waiting, extra, next⟩ link' asks ⟨header, change, sets, _, _, _, rfl, _⟩
    exact ⟨rfl, fun _ => rfl, by rcases extra with _ | (_ | _ | _) <;> rfl⟩
  bare := by
    rintro packet a egress ⟨sets0, waiting, extra, next⟩ link' asks ⟨header, change, sets, kind, pfc, commands, rfl, rfl⟩
    rcases extra with _ | (_ | _ | _) <;>
      exact ⟨_, _, rfl, rfl, header, change, sets, kind, pfc, commands, rfl, rfl⟩
  plain := by
    rintro packet a egress link link' asks ⟨header, change, sets, kind, _⟩
    rw [kind]; simp [kindOf]

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends a pause frame to its handler.** -/
theorem pause_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.PfcHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (frame : e.descriptor.kind = .Pfc header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [frame] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, frame] at run
    exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, frame] at run
    exact run

/-! ## The handler -/

/-- `reception::host` on the shipped code is `Commands`. -/
theorem host_commands {a : Raw} {header : image.PfcHeader} {sets sets' : Paused}
    {record : mechanism_trace.PfcControlTransitionRecord} {released : Bool}
    (run : scalar.pfc.reception.host setOps a header sets = ok ((record, released), sets')) :
    ∃ change, Commands a header sets change sets' ∧ released = change.released := by
  unfold scalar.pfc.reception.host at run
  simp only [lift, bind_ok] at run
  obtain ⟨old, slot, run⟩ := bound run
  obtain ⟨row, list, run⟩ := bound run
  obtain ⟨bits, mask, run⟩ := bound run
  obtain ⟨change, apply, run⟩ := bound run
  obtain ⟨⟨t, put⟩, lend, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨⟨held, t1⟩, commit, run⟩ := bound run
  cases same run
  have small : (core.convert.num.FromUsizeU8.from header.priority).val = header.priority.val := by simp
  unfold Array.index_mut_usize at lend
  obtain ⟨t', again, lend⟩ := bound lend
  cases same lend
  obtain rfl := same (slot.symm.trans again)
  refine ⟨change, ⟨old, row, bits, held, t1, ?_, list, mask, apply, commit, by simp [small]⟩, rfl⟩
  rw [Array.index_usize, Array.getElem?_Usize_eq, small] at slot
  cases h : sets.val[header.priority.val]? <;> simp [h] at slot; rw [slot]

/-- **`host_pfc_remote_arrival` on the shipped code.** -/
theorem pause_heard {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.PfcHeader} {blank out : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = a.target) (kind : packet.kind = .Pfc header)
    (run : scalar.host.TransitionState.host_pfc_remote_arrival x node a header blank = ok (.Ok (), y, out)) :
    ∃ z s link link' asks, LinkMoved pauseControls x y z node a packet s link link' asks blank out := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok s =>
  obtain ⟨host, put⟩ := state_lent whole lend
  simp only [uncurry] at run
  cases port : s.pfc with
  | none => rw [port] at run; cases same run
  | some link =>
  rw [port] at run
  dsimp only at run
  obtain ⟨b, pfc, run⟩ := bound run
  cases b with
  | false => cases same run
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨⟨record, released⟩, sets⟩, receive, run⟩ := bound run
  obtain ⟨change, commands, rfl⟩ := host_commands receive
  simp only [uncurry] at run
  obtain ⟨hs, eq, slots, own⟩ := put { s with pfc := some { link with paused_by_controller := sets } }
  rw [eq] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨trace, _, run⟩ := bound run
  obtain ⟨⟨r, z⟩, mark, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have mark' : scalar.TransitionState.mark_terminal_mode false ({ x with hosts := hs, mechanism_transitions := trace } : Rust)
      a.payload = ok (.Ok (), z) := by
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store', ends⟩ := SourceTick.retired (x := { x with hosts := hs, mechanism_transitions := trace }) store mark'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  refine ⟨({ x with hosts := hs, mechanism_transitions := trace, packets := ps } : Rust), s, link, _, change.released, port, ⟨header, change, sets, kind, pfc, commands, rfl, rfl⟩,
    ⟨by rw [slotted]; exact host, by rw [slotted]; exact own, slots, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, congrArg Prod.snd slots⟩, rfl⟩, store', ends, ?_⟩
  cases yes : change.released with
  | false =>
    simp only [yes, Bool.false_eq_true, ite_false] at run ⊢
    cases same run; exact ⟨rfl, rfl⟩
  | true =>
    simp only [yes, ite_true] at run ⊢
    obtain ⟨⟨r, w, out1⟩, ask, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [bind_ok, uncurry] at run
    cases same run; exact ask

/-! ## The case -/

/-- The packet of the event is a pause frame. -/
def Pauses (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .Pfc header

/-- **A pause frame at a host** is the step `pauseReplies`, on the shipped `host_remote_arrival`, in every run. `replies` is the
    step of the whole arm. -/
theorem pause_frame {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, pauseReplies fix.content .host input a plan timer → replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Pauses := by
  refine control_arrival owned ids distinct listed includes run given pause_fair (fun real is own ran => ?_) buf held rest'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, kind⟩ := is
  obtain ⟨z, s, link, link', asks, C⟩ := pause_heard real.whole real.store own kind (pause_routed real.store stored kind ran)
  exact ⟨blank, e, z, s, link, link', asks, empty, stored, C⟩

end DispatchProof.HostArm
