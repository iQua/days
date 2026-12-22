import Proof.Dispatch.Releases
import Proof.Dispatch.Edges

/-! # The packets of the stages that start meet the size condition

A start makes a packet in two cases. A stage message has a kind to which `Edges.Fits` asks nothing. The
timer of a compute stage is a data packet of 0 bytes. It never leaves its host, but its kind is that of
data, so `Edges.Fits` asks for a sender that was not done when the run began, and for its least size.
The sender of a compute stage sends packets of 0 bytes (`EmptyTimers`), which the validator checks. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

/-- The flow is that of a compute stage whose sender is not done. -/
def Computes (senders : List image.FlowGeneratorState) (stages : List (Option image.CollectiveStage)) (flow : event.FlowId) : Prop :=
  ∃ (i : Nat) (g : image.FlowGeneratorState) (r : image.CollectiveStage) (w : image.ComputeStage),
    senders[i]? = some g ∧ stages[i]? = some (some r) ∧ r.role = .Compute w ∧ g.flow = flow ∧ ¬Idle g

/-- **The sender of each compute stage of the image has packets of 0 bytes.** `validate_compute_stage` checks it. -/
def EmptyTimers (net : image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ {i : Nat} {g : image.FlowGeneratorState} {r : image.CollectiveStage} {w : image.ComputeStage},
    h.generators.val[i]? = some g → h.stages.val[i]? = some (some r) → r.role = .Compute w → (fixedOf g).2.least = 0

/-- An earlier state of the tables has the same compute stage. A sender that is done stays done. -/
theorem Computes.earlier {l l' : List image.FlowGeneratorState} {plans plans' : List (Option image.CollectiveStage)}
    (rests : ∀ (i : Nat) (g : image.FlowGeneratorState), l[i]? = some g → Idle g →
      ∃ g' : image.FlowGeneratorState, l'[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g')
    (fixed : l'.map fixedOf = l.map fixedOf) (same' : planned plans' = planned plans) {flow : event.FlowId}
    (now : Computes l' plans' flow) : Computes l plans flow := by
  obtain ⟨i, g', r', w, at', stage, role, own, busy⟩ := now
  obtain ⟨g, there, eq⟩ := same_at fixed at'
  obtain ⟨o, there', eq'⟩ := same_at (f := Option.map plannedOf) same' stage
  obtain ⟨r, rfl, alike⟩ := Option.map_eq_some_iff.mp (eq'.symm.trans (Option.map_some ..))
  refine ⟨i, g, r, w, there, there', (congrArg (·.role) alike).trans role, (congrArg Prod.fst eq).symm.trans own, fun idle => ?_⟩
  obtain ⟨g2, at2, _, idle'⟩ := rests i g there idle
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  exact busy idle'

private theorem result_ok {α : Type} {r : Result α} {a : α} (run : ControlFrame.result r = some a) : r = ok a := by
  unfold ControlFrame.result at run
  cases r <;> simp_all

/-- **Only a compute stage starts with a data packet.** -/
theorem opened_data {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel}
    {g : image.FlowGeneratorState} {stage : Option image.CollectiveStage} {seq : U64} {m : Begun}
    (run : opened net node flow now sel g stage seq = some m) {p : image.PacketDescriptor} (made : m.packet = some p)
    (data : p.kind = .Data) : ∃ r w, stage = some r ∧ r.role = .Compute w := by
  unfold opened at run
  simp only [Option.bind_eq_bind] at run
  obtain ⟨opening, opens, run⟩ := Option.bind_eq_some_iff.mp run
  have opens := result_ok opens
  split at run
  · rename_i timer _
    obtain ⟨count, _, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r, seq'⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
    have start := result_ok start
    split at run
    · rename_i st seq2 eq
      cases eq
      cases run
      cases timer with
      | Compute d =>
        unfold scalar.stage.opening at opens
        split at opens
        · split at opens
          · cases same opens
          · split at opens
            · cases same opens
            · cases same opens; exact ⟨_, _, rfl, ‹_›⟩
        all_goals cases same opens
      | Notify c =>
        exfalso
        unfold scalar.stage.Timer.start at start
        simp only [bind_ok, uncurry] at start
        obtain ⟨o, _, start⟩ := bound start
        cases o with
        | none => simp [core.option.Option.ok_or] at start
        | some time =>
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at start
        split at start
        · cases same start; simp [Begun.packet] at made
        · obtain ⟨o1, _, start⟩ := bound start
          cases o1 with
          | none => simp at start
          | some token =>
          simp only [bind_ok] at start
          obtain ⟨o2, _, start⟩ := bound start
          cases o2 with
          | none => simp at start
          | some next =>
          simp only [bind_ok] at start
          cases same start
          simp only [Begun.packet, Option.map_some, Option.bind_some, Option.some.injEq] at made
          subst made
          cases data
    · cases run
  · obtain ⟨⟨o, g1⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · obtain ⟨g3, _, rfl⟩ := Option.map_eq_some_iff.mp run
      simp [Begun.packet] at made
    · cases run
  · cases run

/-- One release, for the data packet that it makes. -/
theorem Opens.computes {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {m : Begun}
    (one : Opens net node now sel b c m) (sound : Sound b) {p : image.PacketDescriptor} (made : m.packet = some p)
    (data : p.kind = .Data) : Computes b.senders.val b.stages.val p.flow := by
  obtain ⟨_, _, g', _, begins⟩ := one.kept sound
  obtain ⟨position, place, stage, waiting, g, cause, ready, at', wait, refresh, take, first, at2, stages, start, senders, next⟩ := one
  obtain ⟨own, keyed⟩ := cause_taken sound.keyed take
  have table := refresh_table refresh
  have flow : g.flow = cause.flow := by
    have := first_position_of first
    rw [table] at this
    exact sound.finds rfl this at2
  have here : place.val = position.val := sound.sole at2 wait (flow.trans (own _ rfl))
  rw [here] at at2
  obtain rfl := Option.some.inj (at2.symm.trans wait)
  obtain ⟨r, w, is, role⟩ := opened_data start made data
  have inside := (List.getElem?_eq_some_iff.mp at').1
  rw [stages, here] at is
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside, Option.join_some, Option.some.injEq] at is
  subst is
  have named : p.flow = cause.flow := by
    obtain ⟨_, _, one⟩ := opened_kept start
    cases one with
    | nothing child _ => simp [Begun.packet, child] at made
    | packet child _ _ _ _ _ own =>
      simp only [Begun.packet, child, Option.bind_some, Option.some.injEq] at made
      exact made ▸ own
    | pace child _ _ => simp [Begun.packet, child] at made
  refine ⟨position.val, g, stage, w, at2, at', role, flow.trans named.symm, fun idle => ?_⟩
  rw [Idle, ready_waits ready wait] at idle
  cases idle

/-- **All releases of one event**, for the data packets that they make. -/
theorem Openings.computes {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now sel b ms c) (sound : Sound b) :
    ∀ p ∈ ms.filterMap Begun.packet, p.kind = .Data → Computes b.senders.val b.stages.val p.flow := by
  induction all with
  | done => simp
  | more one _ ih =>
    intro p inside data
    obtain ⟨m, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨K, sound', _⟩ := one.kept sound
    rcases List.mem_cons.mp member with rfl | member
    · exact one.computes sound made data
    · exact (ih sound' p (List.mem_filterMap.mpr ⟨m, member, made⟩) data).earlier K.rests K.fixed K.planned

/-- **Each packet that a start makes meets `Edges.Fits`.** `s` is the host before the call. -/
theorem start_fits {net : image.SimulationImage} (timers : EmptyTimers net) {x : Rust} (still : Still net x) {slot : Nat}
    {s : image.HostState} (host : (states x.hosts)[slot]? = some s) {p : image.PacketDescriptor}
    (kind : p.kind = .Data ∨ p.kind = .StageNotify) (computes : p.kind = .Data → Computes s.generators.val s.stages.val p.flow) :
    Edges.Fits net (factsOf p) := by
  refine ⟨fun n ends => ?_, ?_⟩
  · rcases kind with kind | kind <;> simp [factsOf, edgeOf, kind] at ends
  · rcases kind with kind | kind
    · obtain ⟨i, g, r, w, at', stage, role, own, busy⟩ := computes kind
      have gens := congrArg (·[slot]?) still.fixed
      have plans := congrArg (·[slot]?) still.planned
      simp only [senders, others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at gens plans
      obtain ⟨h0, first, gens⟩ := Option.map_eq_some_iff.mp gens.symm
      rw [first] at plans
      obtain ⟨g0, there, eq⟩ := same_at (Eq.symm gens) at'
      obtain ⟨o, there', eq'⟩ := same_at (f := Option.map plannedOf) (Option.some.inj plans) stage
      obtain ⟨r0, rfl, alike⟩ := Option.map_eq_some_iff.mp (eq'.symm.trans (Option.map_some ..))
      have mem := List.mem_of_getElem? first
      simp only [factsOf, kind, kindOf]
      refine ⟨h0, mem, g0, List.mem_of_getElem? there, (congrArg Prod.fst eq).symm.trans own, fun idle => ?_, ?_⟩
      · obtain ⟨l', g', at1, at2, _, idle'⟩ := still.resting (by rw [List.getElem?_map, first]; rfl) there idle
        unfold senders at at1
        rw [List.getElem?_map, host] at at1
        cases at1
        obtain rfl := Option.some.inj (at'.symm.trans at2)
        exact busy idle'
      · rw [timers h0 mem there there' ((congrArg (·.role) alike).trans role)]
        exact Nat.zero_le _
    · simp only [factsOf, kind, kindOf]

end DispatchProof.HostArm
