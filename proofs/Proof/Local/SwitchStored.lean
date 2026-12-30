import Proof.Local.Chosen
import Proof.Local.Handing
import Proof.Dispatch.SwitchLeave

/-! # The packet that a switch serves is in the packet table

The start of a transmission at a switch reads a packet once and works with this copy. The packet table has the packet too, with the same kind. So
what the call finds out from its copy about SACK blocks also holds for the packet that arrives at the next LP. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)
open StoreProof (specOf storeView shippedStore)

variable {n : Node} {x y : State} {ps ps' : Packets} {parent : event.Event} {port : scalar.switch.SwitchPort} {H S C : Bool}

/-- The table has the packet under its number, with its kind. -/
def Filed (ps : Packets) (a : Packet) : Prop := ∃ e, specOf storeView ps a.id.val = some e ∧ e.descriptor.kind = a.kind

/-- A fact about the result of one call. -/
theorem Agree.alone {α : Type} {P : α → State → Prop} {m : Result (core.result.Result α scalar.ExecutionError × State)} {a} (all : Agree (Step fun a _ y _ => P a y) m m) (run : m = ok (.Ok a, y)) : P a y :=
  all _ _ run run _ _ rfl rfl

theorem read_held {p : event.PayloadId} {a : Packet} (store : StoreProof.StoreInv StoreProof.payloadOf ps) (run : scalar.resident_packet ps p = ok (.Ok a)) : Filed ps a := by
  obtain ⟨e, here, rfl⟩ := read store run
  exact ⟨e, by rw [read_id store run]; exact here, rfl⟩

/-- A start keeps what is in the table. -/
theorem start_keeps {at' : event.NodeId} {p : event.PayloadId} {a d : Packet} (store : StoreProof.StoreInv StoreProof.payloadOf ps)
    (run : scalar.residency.start shippedStore ps at' p = ok (.Ok a, ps')) (there : Filed ps d) : Stored ps' d := by
  obtain ⟨inv, _, _, one⟩ := stepped (StoreProof.shipped_start _ store at' p) run
  obtain ⟨e, here, _, all⟩ := started one
  obtain ⟨z, was, kind⟩ := there
  refine ⟨inv, ?_⟩
  rw [all]
  split
  · rename_i eq; rw [eq, here] at was; cases was; exact ⟨_, rfl, kind⟩
  · exact ⟨z, was, kind⟩

/-- The packet that a service hands on is in the table. -/
abbrev Serves' (a : Option scalar.switch.ServedPacket) (y : State) : Prop := ∀ v, a = some v → Stored y.packets v.packet

theorem serve_head_held (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) :
    Agree (Step fun a _ y _ => Serves' a y) (scalar.switch.TransitionState.serve_head S x parent port) (scalar.switch.TransitionState.serve_head S x parent port) := by
  unfold scalar.switch.TransitionState.serve_head
  walk <;> first | cases ‹none = some _› | (cases ‹some _ = some _›; exact (start_stores store ‹_›).1) | exact (start_stores store ‹_›).1

theorem serve_high_held {p : event.PayloadId} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) :
    Agree (Step fun a _ y _ => Stored y.packets a.packet) (scalar.switch.TransitionState.serve_high S x parent port p) (scalar.switch.TransitionState.serve_high S x parent port p) := by
  unfold scalar.switch.TransitionState.serve_high
  walk <;> first | cases ‹none = some _› | (cases ‹some _ = some _›; exact (start_stores store ‹_›).1) | exact (start_stores store ‹_›).1

theorem serve_first_held (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) :
    Agree (Step fun a _ y _ => Serves' a y) (scalar.switch.TransitionState.serve_first H S x n parent port) (scalar.switch.TransitionState.serve_first H S x n parent port) := by
  unfold scalar.switch.TransitionState.serve_first
  walk <;> first | cases ‹none = some _› | (cases ‹some _ = some _›; exact (start_stores store ‹_›).1) | exact (start_stores store ‹_›).1

theorem eligible_held {f} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (run : scalar.switch.TransitionState.eligible_packets H x port = ok (.Ok f, y)) :
    y.packets = x.packets ∧ ∀ v ∈ f.packets.val, Filed x.packets v := by
  have : Agree (Step fun _ b _ z => z.packets = x.packets ∧ ∀ v ∈ b.packets.val, Filed x.packets v) (scalar.switch.TransitionState.eligible_packets H x port)
      (scalar.switch.TransitionState.eligible_packets H x port) := by
    unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
    walk <;> exact offered_from (P := Filed x.packets) (fun p mem a run => read_held store run) ‹_› _ ‹_›
  exact this _ _ run run _ _ rfl rfl

theorem serve_round_held (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) :
    Agree (Step fun a _ y _ => Serves' a y) (scalar.switch.TransitionState.serve_round_robin H S x n parent port) (scalar.switch.TransitionState.serve_round_robin H S x n parent port) := by
  unfold scalar.switch.TransitionState.serve_round_robin scalar.TransitionState.start_transmission
  walk <;> first
    | cases ‹none = some _›
    | (cases ‹some _ = some _›
       have both := eligible_held store ‹scalar.switch.TransitionState.eligible_packets _ _ _ = _›
       have table := both.1
       have all := both.2
       exact start_keeps (table ▸ store) ‹scalar.residency.start _ _ _ _ = _› (by dsimp only; rw [table]; exact all _ (service_from ‹_›)))

/-- **The packet that a switch serves is in the packet table.** -/
theorem serve_held {v} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (run : scalar.switch.TransitionState.serve H S C x n parent port = ok (.Ok (some v), y)) : Stored y.packets v.packet := by
  have : Agree (Step fun a _ y _ => Serves' a y) (scalar.switch.TransitionState.serve H S C x n parent port) (scalar.switch.TransitionState.serve H S C x n parent port) := by
    unfold scalar.switch.TransitionState.serve
    walk <;> (
      rename_i is
      cases is <;> first
        | exact (serve_high_held store).alone ‹_›
        | exact (serve_head_held store).alone ‹_› _ rfl
        | exact (serve_first_held store).alone ‹_› _ rfl
        | exact (serve_round_held store).alone ‹_› _ rfl)
  exact this.alone run _ rfl

/-- **The mark at departure keeps the packet**: only its congestion bit may be new, in the copy and in the table. -/
theorem mark_held {policy bit} {p q : Packet} (there : Stored x.packets p) (run : scalar.switch.TransitionState.mark_leaving x parent port p policy = ok (.Ok bit, y, q)) : Stored y.packets q := by
  have noted : ∀ {x y : State} {p : Packet} {r}, scalar.record.observe scalar.TransitionState.Insts.Days_executorScalarRecordSink x p = ok (r, y) → y.packets = x.packets := fun run => by
    obtain ⟨_, _, _, _, rfl⟩ := Completion.observed run; rfl
  have marked : ∀ {y : State} {q : Packet}, scalar.record.marked scalar.TransitionState.Insts.Days_executorScalarRecordSink x p.id p = ok (.Ok q, y) → Stored y.packets q := fun run => by
    obtain ⟨rfl, ps, rfl, inv, _, view⟩ := SwitchReady.marked_store there.1 run
    obtain ⟨e, here, kind⟩ := there.2
    refine ⟨inv, ?_⟩
    dsimp only
    rw [view]
    unfold SwitchReady.marking
    rw [if_pos rfl, show packets x p.id.val = some e from here]
    exact ⟨_, rfl, kind⟩
  have : Agree (Step fun _ _ y _ => Stored y.1.packets y.2) (scalar.switch.TransitionState.mark_leaving x parent port p policy) (scalar.switch.TransitionState.mark_leaving x parent port p policy) := by
    unfold scalar.switch.TransitionState.mark_leaving
    walk <;> first
      | exact marked ‹_›
      | (have after := marked ‹scalar.record.marked _ _ _ _ = _›
         dsimp only
         rw [noted ‹scalar.record.observe _ _ _ = _›]; exact after)
      | (dsimp only; rw [noted ‹scalar.record.observe _ _ _ = _›]; exact there)
  exact this _ _ run run _ _ rfl rfl

end LocalProof
