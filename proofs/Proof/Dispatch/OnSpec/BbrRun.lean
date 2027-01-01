import Proof.Dispatch.OnSpec.BbrHost
import Proof.Dispatch.OnSpec.HistoryRelay
import Proof.Dispatch.OnSpec.NsccRun

/-! # Every event continues the history of a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Nscc (hostFrame walks_for)
open Start (ranBodies)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {f : Frame Rows} {b b' : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {swift : Bool} {q last : Queue HeapT M} {y : Y} {final : Rust} {before after : MachineState Rows} {frames : List (Frame Rows)}
  {mode : scalar.ObservationMode} {t : DispatchProof.Tables run.d run.image}

theorem AtCall.covers (c : AtCall run p m u b id slot a mark input res) {s : MachineState Rows}
    (old : Resting run s) (eq : input = s.localState ⟨id, .host, slot⟩) : AllFound input.privateState.rest := by
  obtain ⟨s₀, first⟩ := c.now.host
  have finds := (old.hosts c.step.member first).2.1
  rw [← eq] at finds
  intro l is i g at'
  obtain ⟨g₀, at₀, same, _⟩ := c.now.before first at'
  rw [← same]
  exact finds l is g₀ (List.mem_of_getElem? at₀)

/-- After the end of the book, each event continues the history. -/
theorem closed (known : Placed run p) (step : Crossing run m f u) :
    (history run p).Advances u .over f .over := by
  refine ⟨⟨⟨.other, [], .closed, fun _ no => absurd rfl no, fun _ _ no => absurd rfl no⟩, fun off => ⟨rfl, known.other step off, known.quiet step off⟩⟩, ?_,
    fun _ _ _ _ _ on => absurd rfl on⟩
  obtain ⟨⟨_, role, _⟩, _, _, _⟩ := f
  cases role with
  | host => exact fun on => absurd rfl on
  | switch => exact fun _ _ _ on => absurd rfl on

/-- **A switch** keeps what the packets of the flow say. -/
theorem at_switch {port : RoleState Rows .switch} {out : TransitionResult Rows .switch} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler} (known : Placed run p)
    (step : Crossing run m (History.switchFrame id slot a mark port out) u) (old : (history run p).At m b) (on : b ≠ .over)
    (listed : HostArm.Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    (history run p).Advances u b (History.switchFrame id slot a mark port out) b := by
  have off : (⟨id, .switch, slot⟩ : NodeDescriptor) ≠ p.source := fun same => by cases (congrArg NodeDescriptor.kind same).trans known.host
  have waits := old.input step
  obtain ⟨here, sends⟩ := History.relay relays step (fun t d mem => waits t d mem on) (fun e mem remote d carried => old.links e mem remote d carried on)
    listed options call
  exact ⟨⟨⟨.other, [], .still, fun home => absurd home off, fun home => absurd home off⟩, fun _ => ⟨rfl, known.other step off, known.quiet step off⟩⟩,
    fun t d mem _ => here t d mem, fun e mem remote d carried _ => sends e mem remote d carried⟩

/-- **One history through a whole run**, with the handlers of a run with or without Swift. -/
theorem follow [Ord M] {via : Wiring.Choices} (sources : swift = true → FalconSources run.net)
    (valid : Start.Passed run.net via) (bound : Start.Bound run.net) (first : HostsStart run.net)
    (nodes : run.image.nodes = run.net.nodes.val.map descriptor)
    (events : run.image.initialEvents = run.net.initial_events.val.map (project (Start.bitOf run.net)))
    (stop : run.image.stopTimeNs = run.net.stop_time_ns.val) (fits : run.fits = Edges.Fits run.net)
    (machine : Machine run) (listed : HostArm.Listed run.image run.values.identity) (mapped : Mapped run t)
    (start : Start.Starts run.net mode run.x₀) (init : InitialMachine run.image before)
    (exec : Execution run.c run.d run.image (pinned (Dispatched (ranBodies swift run)) origin) run.shape q before run.x₀ y last final run.log frames after)
    (calls : Through (Across run.image (pinned (Dispatched (ranBodies swift run)) origin) run.shape run.d.cut) before frames after)
    (small : ∀ n ∈ run.image.nodes, n.id < run.image.nodes.length) (options : run.TRIM = true)
    (listens : ∀ f ∈ frames, Listeners run.net f.node f.input)
    (known : Placed run p) (initial : (history run p).At before b) :
    ∃ last, (history run p).Trace before b frames after last := by
  have W := walks_for swift run sources
  have rests := resting W valid bound first rfl nodes events stop fits machine listed mapped start exec init
  refine History.follow stop calls initial fun f mem {m u book} step old => ?_
  by_cases on : book = .over
  · subst on; exact ⟨_, closed known step⟩
  obtain ⟨member, arm, a, mark, seq, rows, req, parent, branch, called, number⟩ := exec.loop.called f mem
  have hears := listens f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at parent called member branch number
  subst parent
  cases role with
  | host =>
    obtain ⟨s, resting', _, live, eq⟩ := rests _ mem
    obtain ⟨x, sync⟩ := step.source
    obtain ⟨stands, heeds⟩ := resting'.heeds listed valid.single first.constants first.uncut first.silent fits
      member sync live step.live eq step.input step.early step.owner.symm
    have c : AtCall run p m u book id slot a mark input res :=
      ⟨step, old, on, known, small _ step.member, by rw [nodes, List.length_map], listed, first.stages.joined, bound.controlled, first.stages.staffed,
        stands, heeds, hears⟩
    cases swift with
    | false => exact c.common branch machine mapped options (c.covers resting' eq) called
    | true => exact c.swift branch machine mapped options (c.covers resting' eq) called
  | switch =>
    refine ⟨book, at_switch (arm := arm) (seq := seq) (rows := rows) (req := req) known step old on listed options ?_⟩
    cases swift with
    | false => exact called
    | true => exact swift_at_switch (h := arm) called

end DispatchProof.OnSpec.Bbr
