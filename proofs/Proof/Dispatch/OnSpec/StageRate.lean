import Proof.Dispatch.OnSpec.StageRun
import Proof.Dispatch.OnSpec.SourceRate
import Proof.Dispatch.SmallImage

/-! # The rate sources of a host with stages

A stage starts and ends only constant sources, TCP senders and queue pairs. So a token bucket source of a host with stages keeps to its
specification as in a run without stages (`Meters`), and `rate_tick` is its row there too. No concrete run is checked for this file. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved Driven)

/-- **The checks of the validator for all rate sources of the image.** `Rates` has them only for hosts without stages, but
    `validate_packets` makes them for each rate source (`source::rate_remaining`, `source::rate`). -/
def RatesAll (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ r, g.kind = .Rate r →
  ∃ left, validate.source.rate_remaining g r = ok (.Ok left) ∧
    ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
      (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (ticks : T) (active : Bool),
      validate.source.rate read count g r im.stop_time_ns packets ticks = ok (.Ok active)

theorem RatesAll.rates {im : image.SimulationImage} (all : RatesAll im) : Rates im := fun s inS _ g inG r kind => all s inS g inG r kind

/-- `Rates.start`, for all hosts. A host counts here as an image of its own, which has no stages. -/
theorem RatesAll.start {im : image.SimulationImage} (all : RatesAll im) :
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, RateSound im.stop_time_ns g g := by
  intro s inS g inG
  let bare : image.HostState := { s with stages := alloc.vec.Vec.new _ }
  have check : Rates { im with host_states := Small.vec [bare] (by simp) } := fun s' inS' _ g inG r kind => by
    obtain rfl := List.mem_singleton.mp inS'
    exact all s inS g inG r kind
  exact check.start (fun s' inS' => by obtain rfl := List.mem_singleton.mp inS'; rintro ⟨_, is⟩; simp [bare, alloc.vec.Vec.new] at is) bare List.mem_cons_self g inG

/-- **A stage starts no rate source.** -/
theorem starts_no_rate {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : HostArm.Starts net node flow now sel g stage b m port) (r : image.RateGenerator) : g.kind ≠ .Rate r := by
  intro kind
  cases S with
  | plain run stays =>
    obtain ⟨o, opens, same'⟩ := StageProof.opening_refines g.kind stage
    rw [kind] at same'
    cases o with
    | some => simp [StageProof.classify] at same'
    | none => unfold opened at run; rw [opens] at run; cases run
  | window kind' => cases kind.symm.trans kind'

/-- **No pair ticks for a rate source.** `SourceRate` has the same as a private theorem. -/
theorem rate_no_tick {HPCC some : Bool} {x next sourced pfc sel rows t seq total pfc' sel' rows'} {g g' : image.FlowGeneratorState}
    {r : image.RateGenerator} (kind : g.kind = .Rate r)
    (step : scalar.host.pair.tick (transportOf g.kind some) HPCC x g next sourced pfc sel rows =
      ok (.Ok t, g', seq, total, pfc', sel', rows')) : False := by
  rw [kind] at step
  cases some with
  | false =>
    have all : Sizes.Holds (scalar.host.pair.go_back_n HPCC x g next sourced pfc rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.go_back_n
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := Completion.bound step
    cases Completion.same done
    exact all _ step _ rfl
  | true =>
    have all : Sizes.Holds (scalar.host.pair.selective_repeat x g next sourced pfc sel rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.selective_repeat
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N, scalar.host.pair.SELECTIVE]), ite_eq_left rfl] at step
    exact all _ step _ rfl

/-- **A listed call of a host with stages keeps a rate source to its specification**, except at a pacing timer. -/
theorem RateSound.staged_moved {k : HostArm.Kept} {HPCC : Bool} {a : Raw} {g₀ g g' : image.FlowGeneratorState} (move : Moved HPCC k a g g')
    (still : a.kind ≠ .PacingTimer) (old : RateSound k.net.stop_time_ns g₀ g) : RateSound k.net.stop_time_ns g₀ g' := by
  let bare : HostArm.Kept := { k with state := { k.state with stages := alloc.vec.Vec.new _ } }
  have keeps : Moved HPCC bare a g g' → RateSound k.net.stop_time_ns g₀ g' := fun move =>
    RateSound.moved (k := bare) move (by rintro ⟨_, is⟩; simp [bare, alloc.vec.Vec.new] at is) still old
  cases move with
  | start staged step => exact fun r₀ is => absurd (old r₀ is).choose_spec.1 (starts_no_rate step _)
  | ends => exact absurd ‹a.kind = .PacingTimer› still
  | tallied one => exact keeps (.tallied one)
  | roceAck what step => exact keeps (.roceAck what step)
  | restart step => exact keeps (.restart step)
  | pairTimeout own step => exact keeps (.pairTimeout own step)
  | pairTick here own which size step => exact keeps (.pairTick here own which size step)
  | selectiveAck own step => exact keeps (.selectiveAck own step)
  | hpccAck on step => exact keeps (.hpccAck on step)
  | tcpAck route step => exact keeps (.tcpAck route step)
  | tcpSend step => exact keeps (.tcpSend step)
  | tcpFirst step => exact keeps (.tcpFirst step)
  | tcpExpire step => exact keeps (.tcpExpire step)
  | constant count step => exact keeps (.constant (arrives := ‹_›) count step)
  | source step => exact keeps (.source step)
  | cnp step => exact keeps (.cnp step)

/-- The starts of an event keep the rate sources. -/
theorem RateSound.launched {net : image.SimulationImage} {node : event.NodeId} {now stop : U64} {sel} {side flow step} {t t' : Tables} {ms : List Begun}
    {l : List image.FlowGeneratorState} (all : Feeds net node now sel side flow step t ms t') (old : List.Forall₂ (RateSound stop) l t.senders) :
    List.Forall₂ (RateSound stop) l t'.senders := by
  have loop : ∀ {t t' : Tables} {ms}, Launched net node now sel t ms t' → List.Forall₂ (RateSound stop) l t.senders →
      List.Forall₂ (RateSound stop) l t'.senders := by
    intro t t' ms all
    induction all with
    | done => exact id
    | @more t t' m ms p g s port first sender stage launch rest ih =>
      refine fun old => ih (replaced_sender old sender fun g₀ _ steady r₀ is => ?_)
      obtain ⟨r, kind, _⟩ := steady r₀ is
      cases launch with
      | timer is => simp [kind, StageProof.classify] at is
      | pair kind' | selective kind' | hpcc kind' | window kind' => cases kind.symm.trans kind'
  obtain ⟨stages, _, starts⟩ := all
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact old
  · exact loop starts old

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {net : image.SimulationImage} {slot : Nat}

/-- **Each step of a host with stages keeps its rate sources to their specification.** -/
theorem Meters.staged {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {h : model.TransitionHandler}
    (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (staffed : Staffed r.net)
    (within : Within input.privateState.rest.state.stages.val) (branch : handler h = (.host, EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Meters r.net ⟨id, .host, slot⟩ input) : Meters r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have old := old s₀ first
  have same := now.occurs.image
  by_cases timer : a.kind = .PacingTimer
  · cases h <;> simp only [handler, timer, EventProof.kind] at branch <;> try cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨own, b, marked, does, rfl⟩ := call.does
    change List.Forall₂ _ _ b.state.generators.val
    have ticks : ∀ {message flow}, StageTicks message flow input.privateState.rest (portIn input) a b marked →
        List.Forall₂ (RateSound r.net.stop_time_ns) s₀.generators.val b.state.generators.val := by
      intro message flow does
      obtain ⟨i, position, g, g', op, c, ms, _, at', _, ⟨_, constant⟩, _, feeds, rfl, _⟩ := timer_feeds now one joined staffed within does
      exact RateSound.launched feeds (replaced_sender old at' fun g₀ _ steady r₀ is => by
        obtain ⟨_, kind, _⟩ := steady r₀ is
        cases kind.symm.trans constant)
    cases does with
    | pair _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, finds, at', which, size, step, rfl⟩ := does
      rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
      exact replaced_sender old at' fun g₀ _ steady r₀ is => by
        obtain ⟨_, kind, _⟩ := steady r₀ is
        exact (rate_no_tick kind step).elim
    | source _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
      rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
      rw [same] at step
      exact replaced_sender old at' fun g₀ _ steady => steady.ticked step
    | compute _ _ _ _ does => exact ticks does
    | message _ _ _ does => exact ticks does
  · rw [← same] at old ⊢
    exact kept_senders (R := Moved r.HPCC input.privateState.rest a) (P := RateSound input.privateState.rest.net.stop_time_ns)
      (fun old move => RateSound.staged_moved move timer old) old
      (host_moves (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call)

/-- The rate sources at the start of a run. -/
theorem Meters.begins {im : image.SimulationImage} (rates : RatesAll im) {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image body r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, Meters im n (before.localState n) := by
  rintro ⟨id, role, slot⟩ mem
  cases role with
  | switch => trivial
  | host =>
    intro s₀ first
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
      rw [state, copy.1]; rfl
    rw [same]
    exact List.forall₂_same.mpr (rates.start s₀ (List.mem_of_getElem? first))

/-- **In each state of a shipped run, each rate source is where its specification says**, with stages or without. -/
theorem shipped_meters {HPCC SPRAY : Bool} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage}
    {x final : Rust} {log : List (Visit HeapT M Rust)} (p : Approved HPCC SPRAY im) (recovery : Recovery im) (stages : Startable im)
    (rates : RatesAll im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Meters im f.node f.input := by
  refine (run.loop.always (Meters im) (Meters.begins rates start run) ?_).1
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called⟩ := run.loop.called f mem
    obtain ⟨_, _, sync, _, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called eq
    subst parent
    cases role with
    | switch => trivial
    | host =>
      obtain ⟨s₀, _, sided⟩ := shipped_sided p recovery stages start o run mem
      exact Meters.staged (r := (Start.first HPCC SPRAY c d sides im x log).setting) (eq ▸ occurs sync member) p.single stages.joined stages.staffed
        sided.within branch called.1 old

end DispatchProof.OnSpec
