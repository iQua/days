import Proof.Dispatch.PathCross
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

/-- **The checks of cut packets, for the paths of the run.** The predecessor on the incoming channel was fixed before the run. -/
theorem Cutting.along (cutting : Cutting l.im (imagePath l.im)) (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im)
    (p : Passed l.im (imagePath l.im)) (start : Starts l.im mode l.x)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)
    (distinct : ∀ n, (l.setting.course n).Nodup) : Cutting l.im (pathsOf l.setting.values.chosen) where
  held := cutting.held
  arrives := cutting.arrives
  sized := cutting.sized
  own := cutting.own
  crossed e me kind q mem is onward path terminal way := by
    have inside := placed_import mem (is ▸ brought_placed me (.inl kind))
    have agree := p.retains moded start inside (spraying.lively.paths q mem (.inr ⟨e, me, kind, is.symm⟩))
    have incoming := agree (.incoming e.target.val) (.inr (.inl ⟨e, me, kind, congrArg UScalar.val is.symm, rfl⟩))
    rcases incoming with eq | ⟨_, x, y, old, now, common⟩
    · rw [← eq] at way
      exact cutting.crossed e me kind q mem is onward path terminal way
    have step := way
    rw [now] at step
    obtain ⟨f, member, flow, ends, _, links⟩ := step
    have before : Way l.im (imagePath l.im q.id) q (Trip.asSlice x) terminal := by
      rw [old]
      exact ⟨f, member, flow, ends, onward, Trip.slice_links x⟩
    have sent := cutting.crossed e me kind q mem is onward _ _ before
    rw [Trip.slice_links] at sent
    have used : decodedLinks x ≠ [] := by
      obtain ⟨front, back, at'⟩ := sent
      intro empty
      have len := congrArg List.length at'
      simp [Route.lps, empty] at len
      omega
    have nonempty := Trip.nonempty (agree _ (.inl rfl)) old now used
    have lane : (kindOf q.kind).deliveryLane = some .service := by
      rw [HostArm.forward_kind] at onward
      rcases of_decide_eq_true onward with k | k <;> rw [k] <;> rfl
    have imports : Imports l.setting.values.sent l.im (caches l.x) l.setting.image :=
      p.imports start whole
    have trip : l.setting.course q.id.val = (Route.lps l.im.links.deref path.val terminal).map (·.val) :=
      follows imports p.flows q inside lane path terminal way (by rw [links]; exact nonempty)
    have once := distinct q.id.val
    rw [trip, links] at once
    rw [links]
    exact common.cross (by simpa only [Route.lps, Trip.sources, decodedLinks, List.map_append,
      List.map_map, List.map_cons, List.map_nil, Function.comp_def] using once) sent

end DispatchProof.Start
