import Proof.Dispatch.Releases
import Proof.Dispatch.Edges

/-! # The packets of the stages that start meet the size condition

A start makes a packet in two cases. A stage message is for a stage of a collective, which is what
`Edges.Fits` asks of it. The timer of a compute stage is a data packet of 0 bytes. It never leaves its host, but its kind is that of
data, so `Edges.Fits` asks for a sender that was not done when the run began, and for its least size.
The sender of a compute stage sends packets of 0 bytes (`EmptyTimers`), which the validator checks. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

/-- The role of the stage that makes a packet of this kind: a data packet is the timer of a compute stage, and
    a stage message is for a stage of a collective. -/
def StartedBy : image.PacketKind → image.StageRole → Prop
  | .Data, role => ∃ w, role = .Compute w
  | .StageNotify, role => ∃ w, role = .Collective w
  | _, _ => False

/-- The flow is that of a stage that makes packets of this kind, and its sender is not done. -/
def Begets (senders : List image.FlowGeneratorState) (stages : List (Option image.CollectiveStage)) (kind : image.PacketKind)
    (flow : event.FlowId) : Prop :=
  ∃ (i : Nat) (g : image.FlowGeneratorState) (r : image.CollectiveStage),
    senders[i]? = some g ∧ stages[i]? = some (some r) ∧ StartedBy kind r.role ∧ g.flow = flow ∧ ¬Idle g

/-- **The sender of each compute stage of the image has packets of 0 bytes.** `validate_compute_stage` checks it. -/
def EmptyTimers (net : image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ {i : Nat} {g : image.FlowGeneratorState} {r : image.CollectiveStage} {w : image.ComputeStage},
    h.generators.val[i]? = some g → h.stages.val[i]? = some (some r) → r.role = .Compute w → (fixedOf g).2.least = 0 ∧ (fixedOf g).2.isFalcon = false

/-- An earlier state of the tables has the same stage. A sender that is done stays done. -/
theorem Begets.earlier {l l' : List image.FlowGeneratorState} {plans plans' : List (Option image.CollectiveStage)}
    (rests : ∀ (i : Nat) (g : image.FlowGeneratorState), l[i]? = some g → Idle g →
      ∃ g' : image.FlowGeneratorState, l'[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g')
    (fixed : l'.map fixedOf = l.map fixedOf) (same' : planned plans' = planned plans) {flow : event.FlowId}
    {kind : image.PacketKind} (now : Begets l' plans' kind flow) :
    Begets l plans kind flow := by
  obtain ⟨i, g', r', at', stage, role, own, busy⟩ := now
  obtain ⟨g, there, eq⟩ := same_at fixed at'
  obtain ⟨o, there', eq'⟩ := same_at (f := Option.map plannedOf) same' stage
  obtain ⟨r, rfl, alike⟩ := Option.map_eq_some_iff.mp (eq'.symm.trans (Option.map_some ..))
  refine ⟨i, g, r, there, there', by rw [show r.role = r'.role from congrArg (·.role) alike]; exact role, (congrArg Prod.fst eq).symm.trans own, fun idle => ?_⟩
  obtain ⟨g2, at2, _, idle'⟩ := rests i g there idle
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  exact busy idle'

private theorem result_ok {α : Type} {r : Result α} {a : α} (run : ControlFrame.result r = some a) : r = ok a := by
  unfold ControlFrame.result at run
  cases r <;> simp_all

/-- A timer makes a token of its kind. -/
private theorem start_kind {timer : scalar.stage.Timer} {node : event.NodeId} {flow : event.FlowId} {now stop count seq seq' : U64}
    {st : scalar.stage.Start} (run : scalar.stage.Timer.start timer node flow now stop count seq = ok (.Ok st, seq'))
    {p : image.PacketDescriptor} (made : (st.request.map fun r => (some r.1, r.2)).bind (·.1) = some p) :
    p.kind = match timer with
      | .Compute _ => .Data
      | .Notify _ => .StageNotify := by
  unfold scalar.stage.Timer.start at run
  cases timer <;>
  · simp only [bind_ok, uncurry] at run
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | none => simp [core.option.Option.ok_or] at run
    | some time =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    split at run
    · cases same run; simp at made
    · obtain ⟨o1, _, run⟩ := bound run
      cases o1 with
      | none => simp at run
      | some token =>
      simp only [bind_ok] at run
      obtain ⟨o2, _, run⟩ := bound run
      cases o2 with
      | none => simp at run
      | some next =>
      simp only [bind_ok] at run
      cases same run
      simp only [Option.map_some, Option.bind_some, Option.some.injEq] at made
      subst made
      rfl

/-- **The packet of a start names the role of its stage.** -/
theorem opened_role {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64}
    {g : image.FlowGeneratorState} {stage : image.CollectiveStage} {seq : U64} {m : Begun}
    (run : opened net node flow now g (some stage) seq = some m) {p : image.PacketDescriptor} (made : m.packet = some p) :
    StartedBy p.kind stage.role := by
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
      rw [start_kind start made]
      unfold scalar.stage.opening at opens
      split at opens
      · dsimp only at opens
        split at opens <;> (cases same opens; exact ⟨_, ‹_›⟩)
      all_goals cases same opens
    · cases run
  · obtain ⟨⟨o, g1⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
    split at run
    · cases run; simp [Begun.packet] at made
    · cases run
  · cases run

/-- One release, for the packet that it makes. -/
theorem Opens.begets {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {m : Begun}
    (one : Opens net node now b c m) (sound : Sound b) {p : image.PacketDescriptor} (made : m.packet = some p) :
    Begets b.senders.val b.stages.val p.kind p.flow := by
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
  have inside := (List.getElem?_eq_some_iff.mp at').1
  rw [stages, here] at start
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside, Option.join_some] at start
  cases start with
  | @window _ _ _ tick _ _ window => rw [show m.packet = none by rw [window]; cases tick <;> rfl] at made; cases made
  | plain start _ =>
  have role : StartedBy p.kind stage.role := opened_role start made
  have named : p.flow = cause.flow := by
    obtain ⟨_, _, _, one⟩ := opened_kept (T := []) (sel := none) start
    cases one with
    | nothing child _ => simp [Begun.packet, child] at made
    | @window _ _ _ tick _ window => rw [show m.packet = none by rw [window]; cases tick <;> rfl] at made; cases made
    | packet child _ _ _ _ _ own =>
      simp only [Begun.packet, child, Option.bind_some, Option.some.injEq] at made
      exact made ▸ own
    | pace child _ _ => simp [Begun.packet, child] at made
  refine ⟨position.val, g, stage, at2, at', role, flow.trans named.symm, fun idle => ?_⟩
  rw [Idle, ready_waits ready wait] at idle
  cases idle

/-- **All releases of one event**, for the packets that they make. -/
theorem Openings.begets {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val) (agrees : b.Agrees) :
    ∀ p ∈ ms.filterMap Begun.packet, Begets b.senders.val b.stages.val p.kind p.flow := by
  induction all with
  | done => simp
  | more one _ ih =>
    intro p inside
    obtain ⟨m, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨K, sound', _⟩ := one.kept sound low counted unreleased agrees
    rcases List.mem_cons.mp member with rfl | member
    · exact one.begets sound made
    · exact (ih sound' (K.counted counted) (K.unreleased unreleased) (one.agreed sound counted unreleased agrees) p (List.mem_filterMap.mpr ⟨m, member, made⟩)).earlier
        K.rests K.fixed K.planned

/-- **Each packet that a start makes meets `Edges.Fits`.** `s` is the host before the call. -/
theorem start_fits {net : image.SimulationImage} (timers : EmptyTimers net) {x : Rust} (still : Still net x) {slot : Nat}
    {s : image.HostState} (host : (states x.hosts)[slot]? = some s) {p : image.PacketDescriptor}
    (begets : Begets s.generators.val s.stages.val p.kind p.flow) : Edges.Fits net (factsOf p) := by
  obtain ⟨i, g, r, at', stage, role, own, busy⟩ := begets
  -- The stage and its sender in the image.
  have gens := congrArg (·[slot]?) still.fixed
  have plans := congrArg (·[slot]?) still.planned
  simp only [senders, others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at gens plans
  obtain ⟨h0, first, gens⟩ := Option.map_eq_some_iff.mp gens.symm
  rw [first] at plans
  obtain ⟨g0, there, eq⟩ := same_at (Eq.symm gens) at'
  obtain ⟨o, there', eq'⟩ := same_at (f := Option.map plannedOf) (Option.some.inj plans) stage
  obtain ⟨r0, rfl, alike⟩ := Option.map_eq_some_iff.mp (eq'.symm.trans (Option.map_some ..))
  have mem := List.mem_of_getElem? first
  have own0 : g0.flow = p.flow := (congrArg Prod.fst eq).symm.trans own
  have role0 : StartedBy p.kind r0.role := by rw [show r0.role = r.role from congrArg (·.role) alike]; exact role
  refine ⟨fun n ends => ?_, fun swift => ?_, ?_⟩
  · cases kind : p.kind <;> simp only [StartedBy, kind] at role <;> simp [factsOf, edgeOf, kind] at ends
  · cases kind : p.kind <;> simp only [StartedBy, kind] at role <;> simp [factsOf, dated, kind] at swift
  cases kind : p.kind <;> simp only [StartedBy, kind] at role0 <;> simp only [factsOf, kind, kindOf]
  · obtain ⟨w, role0⟩ := role0
    refine ⟨h0, mem, g0, List.mem_of_getElem? there, own0, fun idle => ?_, ?_⟩
    · obtain ⟨l', g', at1, at2, _, idle'⟩ := still.resting (by rw [List.getElem?_map, first]; rfl) there idle
      unfold senders at at1
      rw [List.getElem?_map, host] at at1
      cases at1
      obtain rfl := Option.some.inj (at'.symm.trans at2)
      exact busy idle'
    · obtain ⟨empty, ordinary⟩ := timers h0 mem there there' role0
      refine ⟨by rw [empty]; exact Nat.zero_le _, fun size lead is some' => ?_, fun n ends => ?_, ordinary⟩
      · rw [is] at empty
        exact absurd empty (Nat.ne_of_gt some')
      · simp [edgeOf, kind] at ends
  · obtain ⟨w, role0⟩ := role0
    exact ⟨h0, mem, i, g0, r0, w, there, there', role0, own0⟩

/-- **Each segment of a first window meets `Edges.Fits`.** `s` is the host before the call, and `l` are its senders
    before the starts. -/
theorem AllBegin.windows_fit {net net' : image.SimulationImage} {node : event.NodeId} {now seq last : U64} {ms : List Begun} {x : Rust}
    (still : Still net x) (single : Edges.Single net) {slot : Nat} {s : image.HostState} (host : (states x.hosts)[slot]? = some s)
    {l : List image.FlowGeneratorState} (rests : ∀ (i : Nat) (g : image.FlowGeneratorState), s.generators.val[i]? = some g → Idle g →
      ∃ g' : image.FlowGeneratorState, l[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g')
    (fixed : l.map fixedOf = s.generators.val.map fixedOf) {T : List (event.FlowId × event.PayloadId)} (begins : AllBegin T net' node now l seq ms last) : ∀ q ∈ ms.flatMap Begun.burst, Edges.Fits net (factsOf q) := by
  intro q mem
  obtain ⟨_, _, g, inside, t, kind, busy, flow, full, header, data, ends⟩ := begins.windows q mem
  obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨g0, here, eq⟩ := same_at fixed there
  have busy : ¬Idle g0 := fun idle => by
    obtain ⟨g', at', _, idle'⟩ := rests i g0 here idle
    obtain rfl := Option.some.inj (there.symm.trans at')
    exact busy idle'
  have row : (senders x)[slot]? = some s.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
  refine Edges.fits_data still single row here busy (flow.trans (congrArg Prod.fst eq)) ?_
  rw [← eq]
  simp only [fixedOf, kind]
  exact Edges.tcp_new data full ends

end DispatchProof.HostArm
