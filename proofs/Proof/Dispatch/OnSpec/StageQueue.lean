import Proof.Dispatch.OnSpec.StageCalls

/-! # What joins the queue of a host with stages

A pair whose stage has not started has sent nothing, so no data packet of its flow exists, and no feedback for it. `Tame W` says that
no data and no feedback of a flow in `W` waits in a queue. This file proves that each call of a host keeps it, if `W` holds of no
flow whose sender may send, and of no packet that arrives. `StageWaits` puts the hosts and the switches together, with the flows of
the pairs that sleep as `W`. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Data or feedback of a flow. The other kinds are frames of the link, messages of stages and tokens. -/
def Carrying (k : PacketKind) : Prop := k = .data ∨ k = .feedback

/-- **No data and no feedback of a flow in `W` waits.** -/
def Tame (W : event.FlowId → Prop) (w : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ w → Carrying (kindOf d.kind) → ¬W d.flow

variable {W : event.FlowId → Prop}

theorem Tame.line {time : U64} : ∀ {ds : List image.PacketDescriptor} {l : List Nat × List Seen}, Tame W l.2 → (∀ d ∈ ds, Carrying (kindOf d.kind) → ¬W d.flow) →
    Tame W (line time l ds).2
  | [], _, old, _ => old
  | p :: ds, l, old, new => by
    refine Tame.line (ds := ds) (l := enter time l p) (fun t d mem is => ?_) fun d mem => new d (List.mem_cons_of_mem _ mem)
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | mem
    · cases eq; exact new p List.mem_cons_self is
    · exact old t d mem is

/-- No TCP sender of the list has a flow in `W`. -/
def Tcps (W : event.FlowId → Prop) (l : List image.FlowGeneratorState) : Prop := ∀ (i : Nat) g t, l[i]? = some g → g.kind = .Tcp t → ¬W g.flow

theorem Tcps.set {l : List image.FlowGeneratorState} (old : Tcps W l) (p : Nat) {g' : image.FlowGeneratorState} (new : ∀ t, g'.kind = .Tcp t → ¬W g'.flow) :
    Tcps W (l.set p g') := by
  intro i g t at' kind
  by_cases eq : p = i
  · subst eq
    by_cases inside : p < l.length
    · rw [List.getElem?_set_self inside] at at'; cases at'; exact new t kind
    · rw [List.getElem?_eq_none (by simpa using inside)] at at'; cases at'
  · rw [List.getElem?_set_ne eq] at at'; exact old i g t at' kind

/-! ## The starts -/

variable {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState}

/-- A start queues only segments of its own TCP sender, and makes no new TCP sender. -/
theorem Launches.queued {g : image.FlowGeneratorState} {s : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {m : Begun}
    (launch : Launches net node now sel g s next port m port') :
    (∃ ps, port'.queue = line now port.queue ps ∧ ∀ d ∈ ps, d.flow = g.flow ∧ ∃ t, g.kind = .Tcp t) ∧
      ∀ t, m.sender.kind = .Tcp t → m.sender.flow = g.flow ∧ ∃ t, g.kind = .Tcp t := by
  cases launch with
  | timer => exact ⟨⟨[], rfl, by simp⟩, fun t is => ⟨rfl, t, is⟩⟩
  | pair => exact ⟨⟨[], rfl, by simp⟩, fun t is => by cases is⟩
  | selective => exact ⟨⟨[], rfl, by simp⟩, fun t is => by cases is⟩
  | hpcc => exact ⟨⟨[], rfl, by simp⟩, fun t is => by cases is⟩
  | window kind _ batch _ queue =>
    refine ⟨⟨_, queue, fun d mem => ⟨?_, _, kind⟩⟩, fun _ _ => ⟨rfl, _, kind⟩⟩
    have all : ∀ {l : List image.PacketDescriptor} {m}, List.Forall₂ TcpProof.Host.wire l m → ∀ d ∈ l, ∃ x ∈ m, TcpProof.Host.wire d x := by
      intro l m two
      induction two with
      | nil => simp
      | cons h _ ih =>
        intro d mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, List.mem_cons_self, h⟩
        · obtain ⟨x, there, is⟩ := ih d mem; exact ⟨x, List.mem_cons_of_mem _ there, is⟩
    obtain ⟨x, there, is, _⟩ := all batch.data d mem
    have own : ∀ {l owner nodes flow time seq cursor}, x ∈ TcpHost.fresh owner nodes flow time seq cursor l → x.flow = flow := by
      intro l
      induction l with
      | nil => intro _ _ _ _ _ _ mem; simp [TcpHost.fresh] at mem
      | cons n ns ih =>
        intro _ _ _ _ _ _ mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact ih mem
    have flow : x.flow = g.flow.val := own (by simpa [TcpProof.Host.batch, TcpProof.Host.retryOf, TcpHost.burst] using there)
    unfold TcpProof.Host.carries at is
    split at is
    · cases is; exact UScalar.eq_of_val_eq flow
    · cases is

/-- **All starts of one event** queue only segments of TCP senders of the host. -/
theorem Launched.tame {t t' : Tables} {ms : List Begun} (all : Launched net node now sel t ms t') (quiet : Tcps W t.senders)
    (old : Tame W t.port.queue.2) : Tame W t'.port.queue.2 := by
  induction all with
  | done => exact old
  | @more t t' m ms p g s port first sender stage launch rest ih =>
    obtain ⟨⟨ps, queue, own⟩, kept⟩ := launch.queued
    refine ih (quiet.set p fun t is => ?_) ?_
    · obtain ⟨flow, t0, kind⟩ := kept t is
      rw [flow]; exact quiet p g t0 sender kind
    · change Tame W port.queue.2
      rw [queue]
      refine old.line fun d mem _ => ?_
      obtain ⟨flow, t0, kind⟩ := own d mem
      rw [flow]; exact quiet p g t0 sender kind

theorem Feeds.tame {side flow step} {t t' : Tables} {ms : List Begun} (all : Feeds net node now sel side flow step t ms t') (quiet : Tcps W t.senders)
    (old : Tame W t.port.queue.2) : Tame W t'.port.queue.2 := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | starts⟩ := all
  · exact old
  · exact starts.tame quiet old

/-! ## The table of the senders -/

theorem openings_table {b c : Board} {ms : List Begun} (all : Openings net node now sel b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  induction all with
  | done => rfl
  | more one _ ih => obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := one; exact ih.trans (refresh_table run)

theorem ensues_table {b c : Board} {ms : List Begun} (all : Ensues net node now sel b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  rcases all with ⟨_, _, rfl⟩ | ⟨_, all⟩
  · rfl
  · exact openings_table all

theorem arrived_table {flow progress} {b c : Board} {ms : List Begun} (all : Arrived net node now sel flow progress b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, _, counts, all⟩ := all
  exact (ensues_table all).trans (noted (fixed := plannedOf) (fun _ _ => rfl) counts).2.2.1

theorem ends_table {ack number origin bytes} {b c : Board} (ends : PairEnds net ack number origin bytes b c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  obtain ⟨_, _, ends⟩ := ends
  split at ends
  · rw [ends]
  · obtain ⟨_, _, _, _, _, run, rfl⟩ := ends
    exact (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1

theorem step_table {packet last} {b c : Board} (step : PairStep net packet last b c) : c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairStep at step
  split at step
  · rw [step]
  · exact ends_table step

theorem follows_table {ended ack} {b c : Board} {ms : List Begun} (all : PairFollows net node now sel ended ack b ms c) :
    c.index.generators_by_flow = b.index.generators_by_flow := by
  unfold PairFollows at all
  split at all
  · obtain ⟨_, rfl⟩ := all; rfl
  · obtain ⟨_, ends, starts⟩ := all; exact (ensues_table starts).trans (ends_table ends)

theorem ticks_table {message flow b mark} {k : HostArm.Kept} {port : TcpBurst.Port} {a : Raw} (does : StageTicks message flow k port a b mark) :
    (reindex k.index mark).map (·.index.generators_by_flow) = k.index.map (·.index.generators_by_flow) := by
  obtain ⟨slot, _, _, _, _, _, _, _, _, _, _, _, has, _, _, _, run, _, starts, _, rfl⟩ := does
  rw [has]
  exact congrArg some ((ensues_table starts).trans (locally_completed (fixed := plannedOf) (fun _ _ => rfl) run).2.2.1)

end DispatchProof.OnSpec
