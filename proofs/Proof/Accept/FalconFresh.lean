import Proof.Accept.FalconPair

/-! # Empty Falcon histories

The validated sender may be waiting for a stage or have an active pacer.
In either case no data packet or answer with this flow is in the initial
store. The two timer tokens remain in the store. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Start (Image)
open HostArm (flowOf)
open FalconProof (senderAt receiverAt)
open OnSpec.Falcon (Pair Book configOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

namespace FalconSource

open OnSpec.Falcon (start_known start_hears start_dormant start_passed Sending Watched)
variable {e : FalconSource im} {z : Ends e}

namespace Ends

/-- The actual pacer at the cut, even if the image was saved before
    this pair's first turn. -/
def first (z : Ends e) : Book :=
  let c := configOf z.tx.control z.tx.config e.moves
  let s := { FalconSpec.Sender.init c 0 im.stop_time_ns.val true with
    pacer := CardProof.pacerOf false e.generator.next_emission e.handle.pacer_armed }
  ⟨if gated (stageAt e.host.stages.val e.index) then .sleeping else .active 0 0 s,
    ⟨0, FalconSpec.Receiver.init, none⟩⟩

theorem begins (z : Ends e) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) :
    ∃ k, ∀ m, Sending (z.pair k) im.stop_time_ns.val m z.first.source e.host.generators.val
      e.host.stages.val e.host.swift_receivers := by
  obtain ⟨hops, new, start, _⟩ := z.checks.start
  have moves := e.valid a
  have silent := z.silent fresh
  cases gate : gated (stageAt e.host.stages.val e.index) with
  | true =>
    rw [gate] at start
    obtain ⟨off, k, sleeps⟩ := start_dormant start e.kind moves
    obtain ⟨tx, _, early, pos⟩ := (start_passed start silent e.kind moves).valid
    refine ⟨k, fun _ => ⟨_, _, _, e.atIndex, rfl, e.kind, z.sender, ?_⟩⟩
    simp only [first, gate, ↓reduceIte]
    exact .waiting (gated_iff.mp gate) ⟨sleeps, off, FalconProof.waiting_blocked start, tx, early, pos⟩
  | false =>
    rw [gate] at start
    obtain ⟨k, known⟩ := start_known start silent e.kind moves
    refine ⟨k, fun _ => ⟨_, _, _, e.atIndex, rfl, e.kind, z.sender, ?_⟩⟩
    simp only [first, gate, Bool.false_eq_true, ↓reduceIte]
    exact .active (fun waits => Bool.false_ne_true (gate.symm.trans (gated_iff.mpr waits)))
      ⟨known, fun _ _ => Nat.zero_le _, .inl fun _ _ => Nat.zero_le _⟩

theorem hears (z : Ends e) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) (k : Nat) :
    OnSpec.Falcon.Hears 0 im.stop_time_ns.val z.rx (z.pair k).config FalconSpec.Receiver.init none := by
  obtain ⟨_, _, start, _⟩ := z.checks.start
  exact start_hears start (z.silent fresh) e.kind (e.valid a)

theorem atSource (z : Ends e) (a : Accepted HPCC SPRAY SWIFT TRIM im last) :
    FalconEnds.atSource im z.stream = some z.tx := by
  obtain ⟨i, at'⟩ := List.getElem?_of_mem e.member
  unfold FalconEnds.atSource
  simp only [Option.bind_eq_bind, z.source, a.dense _ _ at', at', Option.bind_some, e.slot, z.label, z.sender]

/-- The packet check compares data sequence numbers and all three
    reply kinds with the actual sender's next packet number. -/
theorem quiet (z : Ends e) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent)
    (q : image.PacketDescriptor) (mq : q ∈ im.initial_packets.val)
    (flow : q.flow = e.generator.flow) (kind : Watched q.kind) : False := by
  obtain ⟨f, tx, _, found, read, _, sent⟩ := a.falcons.packets q mq kind.falcon
  rw [flow, z.flow] at found
  cases Option.some.inj found
  rw [z.atSource a] at read
  cases Option.some.inj read
  have silent := z.silent fresh
  cases tag : q.kind <;> rw [tag] at kind <;> try contradiction
  all_goals simp [validate.falcon.sent, tag, silent, lift, core.convert.num.FromU64U32.from] at sent

end Ends

end FalconSource

end DispatchProof.Accept
