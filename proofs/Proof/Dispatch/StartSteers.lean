import Proof.Dispatch.StartCuts
import Proof.Dispatch.StartSpray

/-! # The paths that the hosts of a run choose

A sprayed packet gets its path when its source host sends it. `Launch.steers` says that each link after the first of such a path starts
at a switch, and `Cutting.along` that the checks of cut packets (`Cutting`) hold for the paths of the run, as `Passed.along` says it of the
other checks. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf forward pathsOf sprays)
open SprayProof (decodedLinks)

variable {HeapT M A Y : Type} [Ord M] {l : Launch HeapT M A Y} {mode : scalar.ObservationMode}

/-- **Each link after the first of a path of the run starts at a switch.** -/
theorem Launch.steers (spraying : Sprayable l.im) (placing : Placing l.im) :
    HostArm.ChosenRelayed l.setting.image l.im (pathsOf l.setting.values.chosen) := by
  intro p way is id later n declared named
  unfold Wiring.chosen at is
  split at is <;> [skip; cases is]
  obtain ⟨t, _, _, _, _, each⟩ := Launch.offered is
  -- A path does not read more of its flow than the id.
  obtain ⟨k, look, a, place⟩ := (each ⟨t.flow, 0#u64, 0#u64, 0#u8, 0#u8, false, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ rfl).relays
    spraying.woven later
  obtain ⟨m, own, rfl⟩ := List.mem_map.mp (show n ∈ l.im.nodes.val.map descriptor from declared)
  have source : m.id = k.source := by
    refine UScalar.eq_of_val_eq (named.trans ?_)
    simp only [Route.sourceOf, slice_val, look, Option.map_some, Option.getD_some]
  rw [← source] at place
  simp only [Completion.placeOf, placing.at' own, Option.bind_eq_bind, Option.bind_some] at place
  cases kind : m.kind with
  | Host => simp [kind] at place
  | Switch => simp [descriptor, role, kind]

/-- **The checks of cut packets, for the paths of the run.** An arriving packet of the image has the path that the image stores. -/
theorem Cutting.along (cutting : Cutting l.im (imagePath l.im)) (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im)
    (p : Passed l.im (imagePath l.im)) (start : Starts l.im mode l.x) : Cutting l.im (pathsOf l.setting.values.chosen) where
  held := cutting.held
  arrives := cutting.arrives
  sized := cutting.sized
  own := cutting.own
  crossed e me kind q mem is onward path terminal way := by
    have inside := placed_import mem (is ▸ brought_placed me (.inl kind))
    rw [p.keeps moded start inside (spraying.lively.paths q mem (.inr ⟨e, me, kind, is.symm⟩))] at way
    exact cutting.crossed e me kind q mem is onward path terminal way

end DispatchProof.Start
