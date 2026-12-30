import Proof.Accept.GoBackN
import Proof.Round.Setup.RenoLps
import Proof.Round.Setup.Spare

/-! # A packet that nobody uses

The case for `spare_pinned`. The image is `GoBackN` ([GoBackN.lean](../../Accept/GoBackN.lean)), which the validator accepts. Its one packet is the packet of the pacing timer of a queue pair. It never
goes to another LP. Lean runs the shipped loader on this image, so some LP pins the packet. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (accept okay okay_is six hand hands dealt_one starts_one together_one part_lit owner_lit single_lit)
open SetupProof (begun taken ended)

namespace DispatchProof.Accept.GoBackN

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

image_tables

evaluation shares := okay (cpu.start.share_all heap timers accept compiled ()) using [okay, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

evaluation lps := okay (cpu.start.build_owned_lps heap timers compiled .Summary (hand shares.1.val)) using [okay, hand, shares, begun, taken, ended, List.zip_cons_cons, List.zip_nil_left, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]

theorem slots_are : SetupProof.Numbered compiled six.val := by
  unfold SetupProof.Numbered
  rw [six, vec_lit _ rfl, nodes_is, vec_val]; rfl

/-- The packet of the pacing timer. -/
def pacing : image.PacketDescriptor := { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer }

theorem one_packet : packets = [pacing] := rfl

/-- The serial engine keeps the packet for the whole run, and nobody uses it. -/
theorem pacing_kept : pacing ∈ imported compiled ∧ Loose compiled pacing := by
  refine ⟨?_, ?_, ?_⟩
  · look [imported, isTcpData, one_packet, pacing]
  · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held,
      Completion.waitingPackets, Completion.high, pacing]
  · look [pacing, HostArm.kindOf, Deferred]

/-- **A case for `spare_pinned`.** -/
theorem spare_case : ∃ n ∈ compiled.nodes.val, SetupProof.pinOf lps.val n 0 := by
  obtain ⟨_, a⟩ := image_accepted
  obtain ⟨_, made⟩ := SetupProof.built (SetupProof.node_ids a) (fun _ => rfl) (okay_is shares_eq) slots_are (dealt_one six) (starts_one six)
    (fun _ => hands ((congrArg List.length (vec_lit _ rfl)).trans rfl)) fun _ => okay_is lps_eq
  exact together_one lps ▸ SetupProof.spare_pinned a made pacing_kept.1 pacing_kept.2

end DispatchProof.Accept.GoBackN
