import Proof.Accept.Run
import Proof.Horizon.Rounds

/-! # The rounds of the coordinator for an accepted image

`accepted_coordinated` is `coordinated_result` for an image that the validator accepted, with the two values that the coordinator gets from its
caller: the least `min_delay_ns` of a channel, and the end of the run. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly

theorem channel_delay {S : StateFamily} (image : SimulationImage S) :
    minimumChannelDelay image = (image.channels.map (·.minDelayNs)).min? := by
  refine Option.ext fun t => ?_
  rw [List.min?_eq_some_iff]
  refine (fold_least (fun c : DaysExecutor.RemoteChannel => some c.minDelayNs) image.channels none t).trans ?_
  simp

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **The rounds of the coordinator for an accepted image give the result of its serial run.** `delay` is the least `min_delay_ns` of a channel of the
    image. `stop` is the end that the caller computes: the horizon that it was given, or 2^64, but at most one after the stop time. -/
theorem accepted_coordinated (a : Accepted HPCC SPRAY SWIFT TRIM im last') (start : Start.Starts im mode x)
    {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (full : ∀ cut, d.cut = some cut → im.stop_time_ns.val < cut) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (lawful : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r)))
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    {delay : Option U64} {stop : U128} (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?)
    (ends : stop.val = min (d.cut.getD (2 ^ 64)) (im.stop_time_ns.val + 1)) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    let step := graph (pinned (Dispatched (ranBodies SWIFT r)) origin)
    (∀ finish, Coordinated r.image step delay stop (barrier before) finish → SameMachineResult r.image after finish.machine) ∧
      ∃ finish, Coordinated r.image step delay stop (barrier before) finish := by
  have screened : Start.Screened HPCC SPRAY im := by
    have := a.premises.1
    cases SWIFT with
    | false => exact this.toScreened
    | true => obtain ⟨rfl, p⟩ := this; exact p.toScreened
  have static := (Start.Passed.formed (l := Start.first HPCC SPRAY TRIM c d sides im x log) (screened.passed start o) start (screened.decoding start o) Start.first_whole).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _, channels, _⟩ := static
  have word : im.stop_time_ns.val < 2 ^ 64 := by scalar_tac
  have ends : stop.val = im.stop_time_ns.val + 1 := by
    cases cut : d.cut with
    | none => rw [cut, Option.getD_none] at ends; omega
    | some h => rw [cut, Option.getD_some] at ends; have := full h cut; omega
  refine coordinated_result run lawful init full positive (fun channel mem => (channels channel mem).choose_spec.2.2.2) (least.trans ?_) ends (by omega)
  have same (control : List (Nat × Nat)) (notify : List Nat) : ((im.channels.val.mapIdx (channelAt control notify)).map (·.minDelayNs)) =
      im.channels.val.map (·.min_delay_ns.val) := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
    cases im.channels.val[i]? <;> rfl
  rw [channel_delay]
  exact (congrArg List.min? (same _ _)).symm

end HorizonProof
