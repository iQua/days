import Proof.Round.SackShort.FirstRound

/-! # Applying the multicore theorem to a complete run with TCP SACK -/

open FelProof FelProof.Live FelProof.Live.Lists
open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Completion DispatchProof.Assembly
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (seated)

namespace DispatchProof.Accept.SackShort

/-- The initial queue for the driver whose port-options flag is on. -/
private def start_sack {im : image.SimulationImage} {x : Start.State} {q : Pending}
    {hist : List (Visit L L Start.State)} (start : Start.Starts im .Summary x) (load : loaded im = ok q) :
    Startup (Accept.containers (marking im x hist)) (launch false im 500#u64 x hist (TRIM := true)).setting.image q where
  events := im.initial_events.deref
  same := by
    rw [slice_val]
    exact List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)
  copy := Lists.copy
  load := by
    unfold loaded at load
    obtain ⟨r, load, same⟩ := success_bind load
    cases r with
    | Err => simp at same
    | Ok => cases ok_injective same; exact load

/-- The SACK sender has its own scoreboard. All six processes complete
    the round and jointly recover the serial state and pending events. -/
theorem sack_multicore :
    let r := (launch false compiled 500#u64 start.state log (TRIM := true)).setting
    compiled.sack_sender 0#u64 = ok (some freshSender) ∧
    ∃ w after, Rounds r.c.marks false false compiled.nodes.val none' (some 1#u64) 500#u128
        (seated r.c.marks (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project r.c.marks))) locals) w ∧
      RoundProof.Point r two.out two.state two.state after [] ∧ Whole r.c.marks (Left r) none' (start.state, locals) two.state after.pending [] w := by
  intro r
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  have started : Start.Starts compiled .Summary start.state := new_starts new
  obtain ⟨w, rounds⟩ := one_round r.c.marks
  obtain ⟨calls, memory⟩ := ran (marking compiled start.state log)
  let _ : Ord FelProof.Live.Lists.L := ⟨fun _ _ => .eq⟩
  obtain ⟨after, point, whole⟩ := accepted_multicore
    (c := Accept.containers (marking compiled start.state log))
    (d := driver false compiled 500#u64 (TRIM := true)) (sides := sides compiled) (log := log)
    (x := start.state) (q := start.out) (last := two.out) (final := two.state) (y₀ := ())
    (src := fun _ => TcpProof.Bank.Model.iterator image.PacketDescriptor) (it := given)
    (resident := given) (segments := fun _ => lit []) (pin := none') (y := locals)
    accepts new (checks.driven (x := start.state) (horizon := 500#u64) (log := log) accepts)
    (checks.agree (x := start.state) (horizon := 500#u64) (log := log) accepts) rfl
    (start_sack (hist := log) started start.out_eq)
    calls memory starts handed (fun t cut => by cases cut; decide) (delay := some 1#u64) (stop := 500#u128) (by rw [channels_is]; rfl) rfl rounds
  exact ⟨source_sacked, w, after, rounds, point, whole⟩

end DispatchProof.Accept.SackShort
