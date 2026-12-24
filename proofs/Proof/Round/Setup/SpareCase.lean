import Proof.Accept.GoBackN
import Proof.Round.Setup.RenoLps
import Proof.Round.Setup.Spare

/-! # A packet that nobody uses

The case for `spare_pinned`. The image is `GoBackN` ([GoBackN.lean](../../Accept/GoBackN.lean)), which the validator accepts. Its one packet is the packet of the pacing timer of a queue pair. It never
goes to another LP. Lean runs the shipped loader on this image, so some LP pins the packet. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (accept part_lit owner_lit single_lit builds)

namespace DispatchProof.Accept.GoBackN

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

image_tables

def shared : Result (alloc.vec.Vec (cpu.start.Share L L) × U64) := do
  let r ← cpu.start.share_all heap timers accept compiled ()
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

evaluation shares := shared using [shared, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

noncomputable def processes : Result (alloc.vec.Vec (cpu.CpuLp L L)) := do
  let (r, o, _) ← cpu.start.open_owned heap timers (cpu.start.Opened.Insts.Days_executorCpuStartOpen L L) accept { input := compiled, observation_mode := .Summary, lps := alloc.vec.Vec.new _ } ()
    shares.1.deref_mut.1
  match r with
  | .Ok _ => ok o.lps
  | .Err _ => fail .panic

evaluation lps := processes using [processes, shares, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]

/-- **The shipped loader returns these processes.** -/
theorem loader_runs : cpu.start.build_owned_lps heap timers accept compiled .Summary () = ok (.Ok (lps, shares.2)) := by
  have first := shares_eq
  unfold shared at first
  obtain ⟨r, first, same⟩ := Start.bound first
  cases r with
  | Err => simp at same
  | Ok =>
    cases Start.same same
    have second := lps_eq
    unfold processes at second
    obtain ⟨⟨r, o, s⟩, second, same⟩ := Start.bound second
    cases r with
    | Err => simp at same
    | Ok =>
      have same : o.lps = lps := Start.same same
      exact same ▸ builds first second

/-- The packet of the pacing timer. -/
def pacing : image.PacketDescriptor := { id := #0, flow := #0, size_bytes := #0, ecn_marked := false, kind := .RocePacingTimer }

theorem one_packet : packets = [pacing] := rfl

/-- The serial engine keeps the packet for the whole run, and nobody uses it. -/
theorem kept : pacing ∈ imported compiled ∧ Loose compiled pacing := by
  refine ⟨?_, ?_, ?_⟩
  · look [imported, isTcpData, one_packet, pacing]
  · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held, pacing]
  · look [pacing, HostArm.kindOf, Deferred]

/-- **A case for `spare_pinned`.** -/
theorem spare_case : ∃ n ∈ compiled.nodes.val, SetupProof.pinOf lps.val n 0 := by
  obtain ⟨_, a⟩ := image_accepted
  exact SetupProof.spare_pinned a (fun _ => rfl) loader_runs kept.1 kept.2

end DispatchProof.Accept.GoBackN
