import Proof.Dispatch.Complete
import Proof.Dispatch.OnSpec.Checked
import Proof.Dispatch.OnSpec.AdaptiveGroup

/-! # Port and fabric checks for a shipped run -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly Start

variable {H M A Y : Type} [Ord M] {HPCC SPRAY TRIM : Bool} {c : Containers H M A} {d : Driver A Rust Y}
  {sides : Sides} {im : image.SimulationImage} {x final : Rust} {log : List (Visit H M Rust)}
  {mode : scalar.ObservationMode} {q last : Queue H M} {before after : MachineState Rows} {y : Y}
  {frames : List (Frame Rows)} {B : model.TransitionHandler → Body Rows}
  {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}

omit [Ord M] in
theorem port_config (p : Screened HPCC SPRAY im) :
    PortConfig (Start.first HPCC SPRAY TRIM c d sides im x log).setting :=
  ⟨p.uncontrolled, p.alone, p.moded.symm, rfl, rfl⟩

theorem Adaptive.network (p : Screened HPCC SPRAY im) (checks : Checked im)
    (start : Start.Starts im mode x) (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    {plan : spray.SprayImage} (has : im.spray = some plan) (policy : plan.config.mode = .Adaptive) :
    Network (Start.first HPCC SPRAY TRIM c d sides im x log).setting plan := by
  let l := Start.first HPCC SPRAY TRIM c d sides im x log
  have inner := p.decoding start o
  have machine := Passed.machine (l := l) (p.passed start o) start inner first_whole
  have mapped := Decoding.mapped (l := l) inner p.toPassed.placed
  have on : SPRAY = true := by rw [p.moded, has]; rfl
  have off : HPCC = false := Bool.eq_false_iff.mpr fun yes => by cases on.symm.trans (p.alone yes)
  obtain ⟨uses, original⟩ := checks.fabric _ has policy
  refine ⟨machine, ⟨t, mapped⟩, runImage_listed, port_config p, ?_, (p.adaptive _ has policy).1,
    uses, ?_, rfl, original (off ▸ p.flag), ?_⟩
  · exact ⟨p.toPassed.placing, p.toPassed.exact.2, Launch.joining (l := l) o.tabled o.nodes,
      fun plan present route => ⟨(p.adaptive _ present route).1, p.spraying.woven _ present,
        fun _ known kind => (p.adaptive _ present route).2.ordinary known (.inr kind)⟩⟩
  · intro i link at'
    have read : im.links.val[i]? = some link := at'
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp read
    exact p.toPassed.links i lt
  · obtain ⟨swift, ops⟩ := o.ops
    refine ⟨swift, ?_⟩
    change d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY swift TRIM at ops
    rw [off, on] at ops
    exact ops

theorem shipped_groups (p : Screened HPCC SPRAY im) (checks : Checked im)
    (start : Start.Starts im mode x) (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (sub : SwitchBodies (Start.first HPCC SPRAY TRIM c d sides im x log).setting B)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    GroupedFrames (Start.first HPCC SPRAY TRIM c d sides im x log).setting frames := by
  refine grouped_frames (port_config p) sub start p.stands.raised ?_ run
  intro on
  obtain ⟨plan, has, mode⟩ := Routing.adaptive_iff.mp on
  exact ⟨p.tallied on, plan, Adaptive.network p checks start o has mode⟩

end DispatchProof.OnSpec
