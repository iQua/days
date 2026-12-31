import Proof.Accept.FalconFresh
import Proof.Accept.NsccBegin
import Proof.Accept.SenderKinds
import Proof.Dispatch.OnSpec.FalconWhole

/-! # A fresh pair in the synchronized initial state

The packet lookups for a waiting packet and a live arrival are common to
the two protocols. They project only the initial store. Removing the
bitmap table from the host row preserves both Falcon lookups. -/

namespace DispatchProof.Accept.FalconSource

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly OnSpec
open OnSpec.Falcon (history AckPin PlacedPair Sending Receiving)
open FalconProof (senderAt receiverAt)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {e : FalconSource r.net}
  {mode : scalar.ObservationMode} {x : Rust} {m : MachineState Rows}
  {HPCC SPRAY SWIFT TRIM : Bool} {last : Notes}

/-- The initial packet for the ACK timer is named and loaded, including
    when no event has yet been scheduled for it. -/
theorem Ends.pin [Ord M] {l : Start.Launch HeapT M A Y} {source : FalconSource l.im} (z : Ends source)
    (a : Accepted HPCC SPRAY SWIFT TRIM l.im last) (start : Start.Starts l.im mode l.x)
    (intact : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) (k : Nat) :
    AckPin l.setting (z.pair k) z.rx.ack_timer_payload := by
  obtain ⟨q, mq, id, kind, flow⟩ := a.falcons.ack_packet a.lone (List.mem_of_getElem? z.slot)
    (Falcon.receiver_mem z.receiver)
  have ticks : kindOf q.kind = .rocePacingTimer := by rw [kind]; rfl
  have packet := Senders.token_imported mq ticks
  obtain ⟨_, passed⟩ := a.passed
  have known := (passed.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits)
    start intact (log := l.log)).packets q packet
  rw [Start.originalOf_intact (by rw [ticks]; decide)] at known
  rw [← id]
  refine ⟨(congrArg PacketIdentity.kind known).trans ticks,
    (congrArg PacketIdentity.flow known).trans (congrArg UScalar.val flow), ?_⟩
  obtain ⟨entry, stored, rfl⟩ := start.stored packet
  obtain ⟨_, _, live⟩ := start.entry stored
  refine ⟨(entry.sourceTime, entry.descriptor), ?_, kind⟩
  change content l.x entry.descriptor.id.val = _
  simp [content, stored, live]

theorem Ends.initial (z : Ends e) (a : Accepted HPCC SPRAY SWIFT TRIM r.net last) (fresh : e.Unsent)
    (start : Start.Starts r.net mode x) (sync : Synced r.image r.shape x m)
    (pin : ∀ k, AckPin r (z.pair k) z.rx.ack_timer_payload) :
    ∃ k, (history r (z.pair k)).At m z.first := by
  obtain ⟨k, sender⟩ := z.begins a fresh
  have quiet {node : NodeDescriptor} (mem : node ∈ r.image.nodes) {time : Option Nat} {d : image.PacketDescriptor}
      (waiting : some (time, d) ∈ (m.localState node).privateState.waiting) :
      d.flow = e.generator.flow → ¬ Falcon.Watched d.kind := by
    obtain ⟨q, mq, flow, kind⟩ := NsccSource.waiting_packet start sync mem waiting
    rw [flow, kind]
    exact z.quiet a fresh q mq
  refine ⟨k, ?_, ?_⟩
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => exact fun _ _ waiting flow watched => (quiet mem waiting flow watched).elim
    | host =>
      obtain ⟨h, here, state, _⟩ := host_at sync mem
      obtain ⟨len, copies⟩ := List.forall₂_iff_get.mp start.hosts
      have inside := (List.getElem?_eq_some_iff.mp here).1
      have low : slot < r.net.host_states.val.length := by rw [len]; exact inside
      have copy := copies slot low inside
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp here).2] at copy
      let initial := r.net.host_states.val[slot]
      have gens : h.generators = initial.generators := by rw [copy.1]
      have stages : h.stages = initial.stages := by rw [copy.1]
      have ends : h.swift_receivers = initial.swift_receivers := by rw [copy.1]
      refine ⟨fun source => ?_, fun target => ?_, fun _ _ waiting flow watched => (quiet mem waiting flow watched).elim⟩
      · have eq : slot = e.node.state_slot.val := congrArg NodeDescriptor.stateSlot source
        have own : initial = e.host := Option.some.inj ((List.getElem?_eq_getElem low).symm.trans (by rw [eq]; exact e.slot))
        rw [state]
        change Falcon.Sending _ _ _ _ h.generators.val h.stages.val (withoutBitmaps h.swift_receivers)
        rw [gens, stages, ends, own]
        simpa only [Falcon.Sending, senderAt_withoutBitmaps] using sender m
      · have eq : slot = z.node.state_slot.val := congrArg NodeDescriptor.stateSlot target
        have own : initial = z.host := Option.some.inj ((List.getElem?_eq_getElem low).symm.trans (by rw [eq]; exact z.slot))
        rw [state]
        change Receiving _ _ _ _ _ (withoutBitmaps h.swift_receivers)
        refine ⟨z.rx, ?_, z.hears a fresh k, fun _ _ => Nat.zero_le _, pin k, ?_⟩
        · rw [receiverAt_withoutBitmaps, ends, own]; exact z.receiver
        · intro t mem; cases mem
  · intro b mem remote d carries flow watched
    exact (z.quiet a fresh _ (NsccSource.pending_packet start sync mem remote carries) flow watched).elim

end DispatchProof.Accept.FalconSource
