import Proof.Dispatch.InRun
import Proof.Dispatch.Opening
import Proof.Dispatch.Positions

/-! # The run at its start: packets and events

`Stage.start` needs these facts about the state that `new` returns and the
prepared machine. Each one follows from the image and the validator's checks of
its events and packets. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf)

variable {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {course : Course} {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}
  {mode : scalar.ObservationMode} {x : State}

/-! ## The packet table -/

/-- A stored packet is one of the image that has not ended. -/
theorem Starts.entry (h : Starts im mode x) {p : Nat} {e : StoreSpec.Entry Packet} (stored : packets x p = some e) :
    e.descriptor ∈ imported im ∧ e.descriptor.id.val = p ∧ e.resident.terminal = false := by
  rw [h.table, initial] at stored
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp stored
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl⟩

/-- Every imported packet is stored as the image has it. -/
theorem Starts.stored (h : Starts im mode x) {d : Packet} (mem : d ∈ imported im) :
    ∃ e, packets x d.id.val = some e ∧ e.descriptor = d := by
  rw [h.table, initial]
  obtain ⟨q, found⟩ : ∃ q, (imported im).find? (fun q => q.id.val = d.id.val) = some q :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨d, mem, by simp⟩)
  refine ⟨_, by rw [found]; rfl, ?_⟩
  exact List.inj_on_of_nodup_map h.distinct (List.mem_of_find?_eq_some found) mem
    (by simpa using List.find?_some found)

theorem image_packet {d : Packet} (mem : d ∈ imported im) : d ∈ im.initial_packets.val :=
  (List.mem_filter.mp mem).1

/-- A packet on a wire is imported. -/
theorem placed_import {d : Packet} (mem : d ∈ im.initial_packets.val) (on : d.id ∈ placed im) : d ∈ imported im :=
  List.mem_filter.mpr ⟨mem, by simp [on]⟩

/-- **No TCP segment waits in the high FIFO of a port.** The validator (`validate::trim::high`) finds there only headers of cut packets
    and replies. The loader looks for the segments that it stores in the data FIFO only. -/
def Raised (im : Image) : Prop :=
  ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ q ∈ im.initial_packets.val, q.id ∈ Completion.high u.pfc → isTcpData q = false

theorem brought_placed {e : Raw} (mem : e ∈ im.initial_events.val) (comes : Brings e) : e.payload ∈ placed im := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨e, mem, ?_⟩))
  rcases comes with kind | kind <;> simp [kind]

/-- **The packet of each initial arrival is stored and has not ended.** -/
theorem Starts.live (h : Starts im mode x) (positions : Positions im course) {e : Raw}
    (mem : e ∈ im.initial_events.val) (comes : Brings e) : content x e.payload.val ≠ none := by
  obtain ⟨d, own, id⟩ := positions.known _ (.inr ⟨e, mem, comes, rfl⟩)
  have id : d.id = e.payload := UScalar.eq_of_val_eq id
  obtain ⟨q, stored, _⟩ := h.stored (placed_import own (id ▸ brought_placed mem comes))
  rw [id] at stored
  simp [content, stored, (h.entry stored).2.2]

/-! ## The ids -/

section Machine

variable (h : Imports bits im c net) (owned : ExactStateOwnership net) (one : OneQueue im)
  (positions : Positions im course)
  (claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup)
  (outside : ∀ e ∈ im.initial_events.val,
    Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)

include h owned one positions in
/-- The id of a packet of the image lies below the counter of its LP. -/
theorem Imports.below {q : Packet} (mem : q ∈ im.initial_packets.val) :
    Below net (counters HostArm.payloads) (prepared net fallback) q.id.val := by
  have size : net.nodes.length = im.nodes.val.length := by rw [← h.nodes, List.length_map]
  intro m declared owner
  obtain ⟨d, md, id, _, _, _, count⟩ := h.toProjects.opening (fallback := fallback) owned one declared
  change _ < counters HostArm.payloads ((prepared net fallback).localState m)
  rw [count, size]
  exact positions.made q mem d md (by rw [id, owner, size])

variable {T1 : Type} {siblings : core.ops.function.Fn T1 (Raw × Raw) Bool} {s1 : T1}
  (single : Placed.Single siblings s1 im.initial_events.val)
  (named : ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∃ q ∈ im.initial_packets.val, q.id.val = e.payload.val)

/-- The LP that holds a packet, in the image. -/
theorem Imports.holder (h : Imports bits im c net) (owned : ExactStateOwnership net) (one : OneQueue im)
    {n : NodeDescriptor} (mem : n ∈ net.nodes) {p : Nat}
    (holds : p ∈ ((prepared net fallback).localState n).wireCopies) :
    ∃ d ∈ im.nodes.val, d.id.val = n.id ∧ ∃ w, (p, w) ∈ heldAt im d := by
  obtain ⟨d, md, id, _, queue, busy, _⟩ := h.toProjects.opening (fallback := fallback) owned one mem
  rcases List.mem_append.mp holds with waits | serves
  · exact ⟨d, md, id, true, (queue p).mp waits⟩
  · exact ⟨d, md, id, false, (busy p).mp serves⟩

theorem timer {a : Raw} : (project (bitOf im) a).kind = .pacingTimer ↔ a.kind = .PacingTimer := by
  cases kindA : a.kind <;> simp [project, wire, kindA, EventProof.kind]

include h owned one positions outside single named in
/-- **`Booked` holds at the start**: a pending pacing timer is alone with its packet. -/
theorem Imports.booked : Booked net (counters HostArm.payloads) (prepared net fallback) := by
  refine ⟨fun b mem books => ?_, fun b mem books => ⟨fun m declared holds => ?_, fun e pending comes same => ?_⟩, ?_⟩
  · obtain ⟨a, ma, rfl⟩ := h.pending mem
    obtain ⟨q, mq, id⟩ := named a ma (timer.mp books.1)
    have low := h.below (fallback := fallback) owned one positions mq
    rw [id] at low
    exact low
  · obtain ⟨a, ma, rfl⟩ := h.pending mem
    obtain ⟨d, md, _, w, own⟩ := h.holder owned one declared holds
    exact (outside a ma).input (.inr (timer.mp books.1)) w (List.mem_flatMap.mpr ⟨d, md, own⟩)
  · obtain ⟨a, ma, rfl⟩ := h.pending mem
    obtain ⟨a', ma', rfl⟩ := h.pending pending
    have came := brings.mp comes
    rcases single.timer a ma a' ma' (timer.mp books.1) same.symm with k | k <;>
      rcases came with k' | k' <;> cases k.symm.trans k'
  · intro b mb e me books books' payload
    obtain ⟨a, ma, rfl⟩ := h.pending mb
    obtain ⟨a', ma', rfl⟩ := h.pending me
    rw [single.once .PacingTimer (by simp) a ma a' ma' (timer.mp books.1) (timer.mp books'.1) payload]

include h owned one positions claims outside single named in
/-- **`Gone` holds at the start**: the packet of an initial completion waits and
    arrives only past its LP, and the packet of an arrival not before it. -/
theorem Imports.gone {e : Raw} (mem : e ∈ im.initial_events.val)
    (target : ∃ d ∈ im.nodes.val, d.id.val = e.target.val) :
    Gone net (counters HostArm.payloads) course (prepared net fallback) (wire e false) := by
  have no_timer (kind : e.kind ≠ .PacingTimer) (kind' : e.kind ≠ .RetransmissionTimeout) :
      ∀ b ∈ (prepared net fallback).pending, Books net b → b.payload ≠ e.payload.val := by
    intro b pending books same
    obtain ⟨a, ma, rfl⟩ := h.pending pending
    exact (single.timer a ma e mem (timer.mp books.1) same).elim kind kind'
  have waits' {m : NodeDescriptor} (declared : m ∈ net.nodes)
      (waits : e.payload.val ∈ ((prepared net fallback).localState m).serviceQueue) :
      ∃ d ∈ im.nodes.val, (e.payload.val, true) ∈ heldAt im d := by
    obtain ⟨d, md, _, _, queue, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
    exact ⟨d, md, (queue _).mp waits⟩
  constructor
  · intro kind
    have kind : e.kind = .TxComplete := completes (im := im).mp kind
    obtain ⟨d, md, at'⟩ := target
    have serves := positions.serving e mem kind d md at'
    refine ⟨?_, fun m declared waits => ?_, fun b pending comes same => ?_, no_timer (by simp [kind]) (by simp [kind])⟩
    · obtain ⟨q, mq, id⟩ := positions.known _ (.inl ⟨d, md, false, serves⟩)
      have low := h.below (fallback := fallback) owned one positions mq
      rw [id] at low
      exact low
    · obtain ⟨d', md', own⟩ := waits' declared waits
      -- One list has each held packet once, so a served packet does not wait.
      exact nomatch List.inj_on_of_nodup_map claims (List.mem_flatMap.mpr ⟨d, md, serves⟩)
        (List.mem_flatMap.mpr ⟨d', md', own⟩) rfl
    · obtain ⟨a, ma, rfl⟩ := h.pending pending
      have came := brings.mp comes
      rcases came with remote | input
      · have := (positions.ahead e mem a ma kind remote (Eq.symm same)).2.2
        change _ + 1 ≤ (course e.payload.val).idxOf a.target.val
        rw [show a.payload.val = e.payload.val from same] at this
        exact this
      · cases kind.symm.trans (single.input a ma e mem input same)
  · intro comes
    have came : Brings e := brings (im := im).mp comes
    refine ⟨?_, fun m declared waits => ?_, fun b pending comes' same => ?_, no_timer ?_ ?_⟩
    · obtain ⟨q, mq, id⟩ := positions.known _ (.inr ⟨e, mem, came, rfl⟩)
      have low := h.below (fallback := fallback) owned one positions mq
      rw [id] at low
      exact low
    · obtain ⟨d, md, own⟩ := waits' declared waits
      exact absurd own (not_waiting outside mem came md)
    · obtain ⟨a, ma, rfl⟩ := h.pending pending
      rw [positions.once a ma e mem (.inr ⟨brings.mp comes', came⟩) same]
      exact le_rfl
    · rcases came with k | k <;> simp [k]
    · rcases came with k | k <;> simp [k]
  · intro books
    obtain ⟨q, mq, id⟩ := named e mem ((timer (im := im)).mp books.1)
    have low := h.below (fallback := fallback) owned one positions mq
    rw [id] at low
    exact low

end Machine

end DispatchProof.Start
