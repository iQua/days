import Proof.Dispatch.OnSpec.PfcSole
import Proof.Dispatch.OnSpec.PfcActive
import Proof.Dispatch.OnSpec.AdaptiveFork

/-! # A full routing witness on the one-queue branch -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)
open Aeneas.Std.Result
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {x w : Rust} {before : MachineState Rows} {node : image.NodeDescriptor} {a : Raw}
    {mark : Bool} {e : StoreSpec.Entry image.PacketDescriptor}
    {s : View} {v : Visit H M Rust}

theorem direct_at (net : Network r plan) (routes : Routes r) (point : Point r.net plan node)
    (h : Incoming r x before node v.parent (r.c.marks v.parent) e)
    (state : s = before.localState ⟨node.id.val, .switch, node.state_slot.val⟩)
    (wired : WiredAt r.net node.state_slot.val s)
    (one : s.privateState.rest.queues.length = 1)
    (ran : scalar.adaptive.TransitionState.adaptive_choice x node v.parent.payload = ok (.Ok (), w))
    (routed : e.descriptor.kind.is_control_frame = ok false) :
    AtOutput r.net x w node plan e.descriptor s 0 := by
  have still : HostArm.Still r.net x := h.during.still
  rcases AdaptiveArm.inspect (entry := e) point
    still.image h.real.whole still.choosing still.sprays h.real.store
    (by rw [h.named]; exact h.stored) (by rw [h.named]; exact ran) with
    ⟨control, _⟩ | ⟨_, f, rt, st, leaf, entry, dest, active, slot, dec⟩
  · cases same (control.symm.trans routed)
  rcases dec with ⟨rfl, direct⟩ | ⟨left, right, p, next, old, value, write⟩
  · obtain ⟨out, forced⟩ := direct.forced point.shape
    obtain ⟨travels, lane⟩ := data_lane net point h routed
    have sprays := data_active net routes point h lane
    obtain ⟨path, old, seen⟩ := h.path net point travels sprays
    obtain ⟨need, plan', f', has, read, uses⟩ := Start.sprays_iff.mp sprays
    cases point.checked.present.symm.trans has
    cases entry.symm.trans read
    have attach := attached net.woven.charted (List.mem_of_getElem? entry) uses (d := e.descriptor) dest
    obtain ⟨rank, rankAt, decoded⟩ := initial_route point net.woven still.image still.choosing need entry uses active old
    obtain ⟨l, mem, source⟩ := List.mem_map.mp seen
    obtain ⟨k, hop⟩ := List.mem_iff_getElem?.mp mem
    let pick := arrival w node plan rt st e.descriptor f leaf
    have pass := direct_pass (a := pick) point net.woven.joined attach decoded hop
      (UScalar.eq_of_val_eq source) forced
    obtain ⟨q, here, link⟩ := sole_egress wired one (output_of_passage pass point net.woven.joined)
    exact ⟨q, l, here, link, f, rt, st, leaf, rank, rank, path, path, k, out, entry, uses,
      ⟨active, slot, rankAt, ⟨rt, active, rankAt⟩, old, old, pass, .direct forced forced.route rfl rfl⟩⟩
  · have change : Compared plan x w node v.parent.payload old value :=
      ⟨e, f, rt, st, leaf, left, right, p, next, h.stored, h.named, entry, dest, routed, write⟩
    exact (h.many net point change (state ▸ one)).elim

end DispatchProof.OnSpec.Adaptive.Pause
