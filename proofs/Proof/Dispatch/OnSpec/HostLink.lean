import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.OnSpec.Stalled
import Proof.Dispatch.OnSpec.SwitchPfc
import Proof.Dispatch.CreditWakes

/-! # The link of a host in a whole run

The link of a host keeps, for each class, the set of the queue pairs that wait for it. In each state of a run without the
telemetry of HPCC the Go-back-N pairs in these sets are exactly the pairs that wait for the link (`linked`). So a release
starts the pairs again that the specification names, and no other one.

This holds for an image without stages. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {s₀ : image.HostState} {gens gens' : List image.FlowGeneratorState}
  {stages : Slice (Option image.CollectiveStage)} {l l' : image.HostPfcState}

/-- The pair waits after the step exactly if it waited before it. -/
def Quiet (g g' : image.FlowGeneratorState) : Prop :=
  ∀ r', g'.kind = .Roce r' → ∃ r, g.kind = .Roce r ∧ (Stalled g' r' ↔ Stalled g r)

theorem Quiet.none {g g' : image.FlowGeneratorState} (other : ∀ r, g'.kind ≠ .Roce r) : Quiet g g' := fun r is => absurd is (other r)

/-- A step that moves no pair into a wait or out of one, and no set of the link. -/
theorem LinkSound.quiet (old : LinkSound net s₀ gens stages l) (sets : l'.paused_by_controller = l.paused_by_controller)
    (parked : l'.pause_parked = l.pause_parked) (path : Path Quiet gens gens') : LinkSound net s₀ gens' stages l' := by
  have one : ∀ {g g'}, Relation.ReflTransGen Quiet g g' → Quiet g g' := fun path => by
    induction path with
    | refl => exact fun r is => ⟨r, is, Iff.rfl⟩
    | tail _ last ih =>
      intro r is
      obtain ⟨r1, is1, same1⟩ := last r is
      obtain ⟨r2, is2, same2⟩ := ih r1 is1
      exact ⟨r2, is2, same1.trans same2⟩
  refine ⟨sets ▸ old.sets, parked ▸ old.order, fun i g₀ r₀ g' r' cls at₀ kind₀ bare class' at' kind' c w there => ?_⟩
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have size : gens.length = gens'.length := List.Forall₂.length_eq path
  have step := (List.forall₂_iff_get.mp path).2 i (size ▸ inside) inside
  simp only [List.get_eq_getElem, eq] at step
  obtain ⟨r, kind, same⟩ := one step r' kind'
  rw [same]
  exact old.stalled i g₀ r₀ _ r cls at₀ kind₀ bare class' (List.getElem?_eq_getElem (size ▸ inside)) kind c w (parked ▸ there)

/-- What a step of the pair at `position` may do to the link: its set changes at most there. -/
def Touches (link link' : Option image.HostPfcState) (position : Usize) (how : U8 → (Prop → Prop) → Rooms → Rooms → Prop) : Prop :=
  ∀ l', link' = some l' → ∃ l, link = some l ∧ l'.paused_by_controller = l.paused_by_controller ∧
    ∃ cls now, Edits l.pause_parked l'.pause_parked cls position.val now ∧ how cls now l.pause_parked l'.pause_parked

theorem Touches.any {link link' : Option image.HostPfcState} {position : Usize} {how}
    (touch : Touches link link' position how) : Touches link link' position fun _ _ _ _ => True := fun l' is => by
  obtain ⟨l, was, sets, cls, now, edit, _⟩ := touch l' is
  exact ⟨l, was, sets, cls, now, edit, trivial⟩

theorem Touches.rests (link : Option image.HostPfcState) (position : Usize) : Touches link link position fun _ _ _ _ => True :=
  fun l' is => ⟨l', is, rfl, 0#u8, id, .refl _ _ _, trivial⟩

/-- **The Go-back-N pair `g` that becomes `g'` is in its set afterwards exactly if it waits.** The pair and the change of its set
    agree, or both stay. -/
def Agrees (net : image.SimulationImage) (sel : Option roce_selective.HostSelectiveRoceState) (active : Prop)
    (g g' : image.FlowGeneratorState) (cls : U8) (now : Prop → Prop) (old new : Rooms) : Prop :=
  ∀ r r' cls₀, g.kind = .Roce r → Good g r → Bare sel g.flow → scalar.image_flow_priority net g.flow = ok (.Ok cls₀) →
    g'.kind = .Roce r' → new = old ∧ (Stalled g' r' ↔ Stalled g r) ∨ cls = cls₀ ∧ (now (active ∧ Stalled g r) ↔ active ∧ Stalled g' r')

/-- **A step of one pair and its set.** -/
theorem LinkSound.one {sel : Option roce_selective.HostSelectiveRoceState} {link link' : Option image.HostPfcState} {position : Usize}
    {g g' : image.FlowGeneratorState} (old : ∀ l, link = some l → LinkSound net s₀ gens stages l)
    (sound : List.Forall₂ (Sound net s₀) s₀.generators.val gens)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow) (at' : gens[position.val]? = some g)
    (touch : Touches link link' position (Agrees net sel (PfcControl.Host.activeAt stages position.val = true) g g')) :
    ∀ l', link' = some l' → LinkSound net s₀ (gens.set position.val g') stages l' := by
  intro l' is
  obtain ⟨l, was, sets, cls, now, edit, agrees⟩ := touch l' is
  have old := old l was
  obtain ⟨order, moves⟩ := edit old.order
  refine ⟨sets ▸ old.sets, order, fun i g₀ r₀ g1 r1 cls₀ at₀ kind₀ bare class' at1 kind1 c w' there => ?_⟩
  by_cases here : i = position.val
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at at1
    obtain rfl := Option.some.inj at1
    have both := (List.forall₂_iff_get.mp sound).2 position.val (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] at both
    obtain ⟨r, kind, flow, good⟩ := both.pair r₀ kind₀ bare
    have before := fun w => old.stalled position.val g₀ r₀ g r cls₀ at₀ kind₀ bare class' at' kind c w
    rcases agrees r r1 cls₀ kind good (flow ▸ plain _ bare) (flow ▸ class') kind1 with ⟨same, still⟩ | ⟨rfl, agree⟩
    · rw [still]; exact before w' (same ▸ there)
    · obtain ⟨w, at2, rel⟩ := moves c w' there
      refine (rel _).trans ?_
      have before : position.val ∈ members w ↔ _ := before w at2
      by_cases mine : c = cls.val
      · rw [ite_eq_left ⟨mine, rfl⟩, show (position.val ∈ members w) = _ from propext before]
        simp only [mine, true_and]
        exact agree
      · rw [ite_eq_right (fun h => mine h.1), before]
        simp [mine]
  · rw [List.getElem?_set_ne (Ne.symm here)] at at1
    obtain ⟨w, at2, rel⟩ := moves c w' there
    refine (rel i).trans ?_
    rw [ite_eq_right (fun h => here h.2)]
    exact old.stalled i g₀ r₀ g1 r1 cls₀ at₀ kind₀ bare class' at1 kind1 c w at2

/-! ## The steps of a Go-back-N pair -/

section
variable {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop} {pfc pfc' : Option image.HostPfcState}
  {position : Usize} {a : Raw} {g g' : image.FlowGeneratorState}

/-- An acknowledgment or a NACK. -/
theorem acked_link {stop : U64} {cls : U8} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {out : Reaction}
    (class' : scalar.image_flow_priority net g.flow = ok (.Ok cls))
    (step : Reacts a.target stop cls packet header nack pfc position g a out) {r : image.RoceGenerator} (kind : g.kind = .Roce r)
    (good : Good g r) : Touches pfc out.pfc position (Agrees net sel active g out.generator) := by
  obtain ⟨⟨_, _, _, _, _, j, _, _, _, _, _, _, response, settled, _, _, link⟩, kind', _⟩ := good.reacts kind step
  intro l' is
  obtain ⟨l, was, same', edit⟩ := respond_edits link response.outstanding response.maximum l' is
  refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 _ _ c k2 => .inr ⟨?_, ?_⟩⟩
  · have := same (class'.symm.trans c); simpa using this
  · cases kind.symm.trans k1
    cases kind'.symm.trans k2
    rw [answered_stalled response settled]
    tauto

/-- A timeout. -/
theorem expired_link {flow : event.FlowId} {new : Renewal} (own : g.flow = flow)
    (step : roceQp net flow pfc sel position g a (some new)) {r : image.RoceGenerator} (kind : g.kind = .Roce r) (good : Good g r) :
    Touches pfc new.pfc position (Agrees net sel active g new.generator) := by
  obtain ⟨⟨cls, class', _, _, _, j, r1, _, _, _, _, kind', settled, response, _, _, finish, free⟩, _⟩ := good.expires kind own step
  intro l' is
  obtain ⟨l, was, same', edit⟩ := timeout_edits finish free response.outstanding response.maximum l' is
  refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 _ _ c k2 => .inr ⟨?_, ?_⟩⟩
  · rw [own] at c
    have := same (class'.symm.trans c); simpa using this
  · cases kind.symm.trans k1
    cases kind'.symm.trans k2
    rw [answered_stalled response settled]
    tauto

/-- The tick asks for the class of the flow. -/
theorem gate_asks {HPCC : Bool} {flow : event.FlowId} {cls : U8}
    (asks : (PairTick.gateClass HPCC).call_once (net, flow) () = ok (.Ok cls)) : scalar.image_flow_priority net flow = ok (.Ok cls) := by
  obtain ⟨⟨_, _⟩, outer, eq⟩ := bound (show (do
    let (r, _) ← scalar.host.pair.go_back_n.closure.Insts.CoreOpsFunctionFnMutTupleResultU8ExecutionError.call_mut (HPCC := HPCC) (net, flow) ()
    ok r) = _ from asks)
  obtain ⟨_, inner, eq'⟩ := bound outer
  cases same eq'
  cases same eq
  exact inner

/-- The armed pair does not wait. -/
theorem armed_awake {r : image.RoceGenerator} (armed : PfcControl.HostRole.Armed a g r) : ¬Stalled g r := by
  rintro ⟨⟨parked, _⟩, _⟩
  simp [PfcControl.Grid.senderState, PfcControl.Grid.pacerFor, armed.tick] at parked

/-- A pacing tick. -/
theorem ticked_link {HPCC : Bool} {flow : event.FlowId} {count next sourced next' sourced' : U64} {r after : image.RoceGenerator}
    {step : scalar.host.pair.Tick} (runs : active) (own : g.flow = flow) (kind : g.kind = .Roce r) (kind' : g'.kind = .Roce after)
    (spec : TickedOnSpec HPCC net flow position count pfc pfc' g r a next sourced next' sourced' step g' after) :
    Touches pfc pfc' position (Agrees net sel active g g') := by
  obtain ⟨_, ctrl, o, g1, armed, advanced, gate, gated, how⟩ := spec
  intro l' is
  obtain ⟨l, was, same', edit⟩ := gate_edits gate l' is
  have clear : ∀ good : Good g r, r.window_parked = false := fun good => by
    by_contra on
    have := (good.floor (by simpa using on)).1
    rw [armed.tick] at this; cases this
  have waits : ∀ good : Good g r, Stalled g' after ↔ ∃ step, o = some step ∧ step.parked.isSome := by
    intro good
    rcases how with ⟨some', _, rfl, rfl, _⟩ | ⟨rfl, cls, paced, _, paces, _⟩
    · obtain ⟨blocked, rfl⟩ := Option.isSome_iff_exists.mp some'
      obtain ⟨_, _, _, _, _, output⟩ := gated
      rw [paused_stalled output (clear good)]
      simp
    · simp only [reduceCtorEq, false_and, exists_false, iff_false]
      exact paced_stalled advanced.1 paces rfl
  rcases edit with ⟨still, none'⟩ | ⟨cls, asks, edit⟩
  · refine ⟨l, was, by rw [same'], 0#u8, id, by rw [still]; exact .refl _ _ _, fun r1 r2 _ k1 good _ _ k2 => .inl ⟨still, ?_⟩⟩
    cases kind.symm.trans k1
    cases kind'.symm.trans k2
    rw [waits good, none']
    simp [armed_awake armed]
  · refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 good _ c k2 => .inr ⟨?_, ?_⟩⟩
    · rw [own] at c
      have := same ((gate_asks asks).symm.trans c); simpa using this
    · cases kind.symm.trans k1
      cases kind'.symm.trans k2
      rw [waits good]
      simp [armed_awake armed, runs]

end

/-! ## The pairs that start again -/

section
variable {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
  {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {stop : U64}

/-- The shipped call that starts a pair again. -/
abbrev Calls (read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)) (a : Raw) (stop : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (ctx : C) (g : image.FlowGeneratorState) (o : Option (event.PayloadId × U64))
    (g' : image.FlowGeneratorState) : Prop :=
  ∃ records records', scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')

/-- A Go-back-N pair stays one in a good state. If it is listed, it does not wait afterwards. If not, it stays the same. -/
theorem revived_pair {ps : List Usize} {m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps gens m ts) {j : Nat} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    (at' : gens[j]? = some g) (kind : g.kind = .Roce r) (good : Good g r) (bare : Bare sel g.flow) :
    ∃ g' r', m[j]? = some g' ∧ g'.kind = .Roce r' ∧ Good g' r' ∧ g'.flow = g.flow ∧
      (Stalled g' r' → Stalled g r ∧ j ∉ ps.map UScalar.val) ∧ (j ∉ ps.map UScalar.val → g' = g) := by
  induction all generalizing g r with
  | done => exact ⟨g, r, at', kind, good, rfl, fun waits => ⟨waits, List.not_mem_nil⟩, fun _ => rfl⟩
  | @more p ps l m h o h' ts there one rest ih =>
    by_cases here : p.val = j
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      obtain ⟨_, _, step⟩ := one
      obtain ⟨r1, spec, kind1, flow1, good1⟩ := good.restarts kind bare step
      obtain ⟨g2, r2, at2, kind2, good2, flow2, waits, _⟩ :=
        ih (List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1) kind1 good1 (flow1 ▸ bare)
      exact ⟨g2, r2, at2, kind2, good2, flow2.trans flow1, fun h => absurd (waits h).1 (restarted_stalled spec), fun no => absurd List.mem_cons_self no⟩
    · obtain ⟨g2, r2, at2, kind2, good2, flow2, waits, same⟩ := ih (by rw [List.getElem?_set_ne here]; exact at') kind good bare
      refine ⟨g2, r2, at2, kind2, good2, flow2, fun h => ⟨(waits h).1, ?_⟩, fun no => same fun h => no (List.mem_cons_of_mem _ h)⟩
      rw [List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm here, (waits h).2⟩

theorem revived_length {One} {ps : List Usize} {m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens One ps gens m ts) : m.length = gens.length := by
  induction all with
  | done => rfl
  | more _ _ _ ih => rw [ih, List.length_set]

/-- **The listed pairs start again and leave their sets.** `moves` is about a pair that is in one set at most. -/
theorem LinkSound.revived (old : LinkSound net s₀ gens stages l) (sound : List.Forall₂ (Sound net s₀) s₀.generators.val gens)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow) {ps : List Usize} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps gens gens' ts) (sets : ∀ c ∈ l'.paused_by_controller.val, Ascending c)
    (order : Ordered8 l'.pause_parked)
    (moves : ∀ (c : Nat) w', l'.pause_parked.val[c]? = some w' → ∃ w, l.pause_parked.val[c]? = some w ∧
      ∀ j, (∃ c₀, ∀ (c1 : Nat) v, l.pause_parked.val[c1]? = some v → j ∈ members v → c1 = c₀) →
        (j ∈ members w' ↔ j ∈ members w ∧ j ∉ ps.map UScalar.val)) : LinkSound net s₀ gens' stages l' := by
  refine ⟨sets, order, fun i g₀ r₀ g' r' cls at₀ kind₀ bare class' at' kind' c w' there => ?_⟩
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
  have inside : i < gens.length := revived_length all ▸ inside
  have here := List.getElem?_eq_getElem inside
  have both := (List.forall₂_iff_get.mp sound).2 i (List.getElem?_eq_some_iff.mp at₀).1 inside
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2] at both
  obtain ⟨r, kind, flow, good⟩ := both.pair r₀ kind₀ bare
  obtain ⟨g1, r1, at1, kind1, _, _, waits, same⟩ := revived_pair all here kind good (flow ▸ plain _ bare)
  obtain rfl := Option.some.inj (at1.symm.trans at')
  cases kind1.symm.trans kind'
  have before := fun c w => old.stalled i g₀ r₀ _ r cls at₀ kind₀ bare class' here kind c w
  obtain ⟨w, at2, rel⟩ := moves c w' there
  refine (rel i ⟨cls.val, fun c1 v at3 mem => ((before c1 v at3).mp mem).1⟩).trans ?_
  have before : i ∈ members w ↔ _ := before c w at2
  rw [before]
  constructor
  · rintro ⟨⟨is, active, stalled⟩, no⟩
    obtain rfl := same no
    cases kind.symm.trans kind1
    exact ⟨is, active, stalled⟩
  · rintro ⟨is, active, stalled⟩
    exact ⟨⟨is, active, (waits stalled).1⟩, (waits stalled).2⟩

end

/-! ## The steps of the other pairs -/

section
variable {pfc pfc' : Option image.HostPfcState} {position : Usize} {cls : U8}

theorem released_touches {parked : Option Usize} (which : parked = none ∨ parked = some position)
    (run : HostArm.released pfc cls parked = ok pfc') : Touches pfc pfc' position fun _ _ _ _ => True := by
  rcases which with rfl | rfl
  · cases same run; exact .rests _ _
  · intro l' is
    obtain ⟨l, was, same', edit⟩ := unparked (show scalar.host.timeout.unpark pfc cls position = ok pfc' from run) l' is
    exact ⟨l, was, by rw [same'], cls, _, edit, trivial⟩

theorem unpark_touches {leaves : Bool} (run : scalar.host.unpark pfc leaves cls position = ok pfc') :
    Touches pfc pfc' position fun _ _ _ _ => True := by
  unfold scalar.host.unpark at run
  cases leaves with
  | false => cases same run; exact .rests _ _
  | true => exact released_touches (cls := cls) (.inr rfl) (by unfold HostArm.released scalar.host.timeout.unpark; exact run)

variable {net : image.SimulationImage} {flow : event.FlowId} {g g' : image.FlowGeneratorState} {a : Raw}

theorem selective_gate_touches {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {before}
    {o : Option scalar.selective.SelectiveTick}
    (run : scalar.selective.gate_tick a flow position g r s pfc net before = ok (.Ok o, g', pfc')) :
    Touches pfc pfc' position fun _ _ _ _ => True := by
  intro l' is
  cases pfc with
  | none => cases same run; cases is
  | some l =>
  unfold scalar.selective.gate_tick at run
  obtain ⟨⟨parts, back⟩, open', run⟩ := bound run
  rcases link_parts open' with ⟨rfl, back'⟩ | ⟨credit, rfl, wrote⟩
  · cases same run
    cases is
    rw [back']
    exact Touches.rests (some l) position _ rfl
  obtain ⟨cls, _, run⟩ := bound run
  cases cls with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cls =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨s1, blocked⟩, _, run⟩ := bound run
  cases blocked with
  | false =>
    simp only [uncurry, Bool.false_eq_true, ite_false] at run
    cases same run
    cases is
    rw [wrote]
    exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩
  | true =>
    simp only [uncurry, ite_true] at run
    obtain ⟨b, _, run⟩ := bound run
    obtain ⟨sets, put, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    have done : l' = { l with pause_parked := sets } := by
      cases before with
      | none => cases same run; rw [← Option.some.inj is, wrote]
      | some _ =>
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases same run; rw [← Option.some.inj is, wrote]
    subst done
    cases b with
    | true => exact ⟨l, rfl, rfl, cls, _, stored (by simpa only [ite_true] using put), trivial⟩
    | false => cases same put; exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩

theorem hpcc_gate_touches {q : hpcc.HpccGenerator} {o : Bool}
    (run : scalar.hpcc.gate_tick position net flow g q pfc = ok (.Ok o, g', pfc')) :
    Touches pfc pfc' position fun _ _ _ _ => True := by
  intro l' is
  cases pfc with
  | none => cases same run; cases is
  | some l =>
  unfold scalar.hpcc.gate_tick at run
  obtain ⟨⟨parts, back⟩, open', run⟩ := bound run
  rcases link_parts open' with ⟨rfl, back'⟩ | ⟨credit, rfl, wrote⟩
  · cases same run
    cases is
    rw [back']
    exact Touches.rests (some l) position _ rfl
  obtain ⟨cls, _, run⟩ := bound run
  cases cls with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cls =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨i, cast, run⟩ := bound run
  obtain ⟨blocked, _, run⟩ := bound run
  split at run
  · obtain ⟨sets, put, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    cases is
    rw [wrote]
    split at put
    · split at put
      · exact ⟨l, rfl, rfl, cls, _, stored (by rw [cast, bind_ok]; exact put), trivial⟩
      · cases same put; exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩
    · cases same put; exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩
  · cases same run
    cases is
    rw [wrote]
    exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩

end

/-- The sender is no queue pair. -/
def Unpaired (g : image.FlowGeneratorState) : Prop := ∀ r, g.kind ≠ .Roce r

/-! ## The calls that write a sender without a queue pair -/

theorem stored_unpaired {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} (run : scalar.tcp.store g t = ok g') : Unpaired g' := by
  have all : Sizes.Holds (scalar.tcp.store g t) Unpaired := by
    unfold scalar.tcp.store
    unwind
    all_goals intro r is; simp at is
  exact all _ run

theorem prepared_unpaired {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan}
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res => ∀ t, res.1 = .Ok t → Unpaired res.2.1 := by
    unfold scalar.tcp.prepare
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_unpaired ‹_›
  exact all _ run _ rfl

theorem initial_unpaired {node : event.NodeId} {now sourced sourced' : U64}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.tcp.initial node now packet header g sourced) fun res => ∀ t, res.1 = .Ok t → Unpaired res.2.1 := by
    unfold scalar.tcp.initial
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_unpaired ‹_›
  exact all _ run _ rfl

theorem expired_unpaired {node : event.NodeId} {a : Raw} {g g' : image.FlowGeneratorState} {hit}
    (run : scalar.tcp.timeout g node a = ok (some hit, g')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.tcp.timeout g node a) fun res => ∀ t, res.1 = some t → Unpaired res.2 := by
    unfold scalar.tcp.timeout
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_unpaired ‹_›
      | (intro r is; simp at is; done)
  exact all _ run _ rfl

theorem heard_unpaired {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack} {full : Bool}
    {g g' : image.FlowGeneratorState} {note}
    (run : scalar.tcp.feedback DCTCP node key flow h full g = ok (.Ok note, g')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.tcp.feedback DCTCP node key flow h full g) fun res => ∀ t, res.1 = .Ok t → Unpaired res.2 := by
    unfold scalar.tcp.feedback
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_unpaired ‹_›
      | (intro r is; simp at is; done)
  exact all _ run _ rfl

theorem constant_unpaired {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next next' nodes stop : U64} {o} (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → Unpaired res.2.1 := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (intro r is; simp [*] at is; done)
  exact all _ run _ rfl

theorem notified_unpaired {host : event.NodeId} {flow : event.FlowId} {a : Raw} {g g' : image.FlowGeneratorState} {t}
    (run : scalar.stage.notify host flow a g = ok (.Ok t, g')) : Unpaired g' := by
  have all : Sizes.Holds (scalar.stage.notify host flow a g) fun res => ∀ t, res.1 = .Ok t → Unpaired res.2 := by
    unfold scalar.stage.notify
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (intro r is; simp [*] at is)
  exact all _ run _ rfl

/-- A credit return moves no set. -/
theorem refund_sets {link link1 : image.HostPfcState} {node : event.NodeId} {egress : event.LinkId}
    {header : image.CreditReturnHeader} {credit : image.CreditEgressState}
    (run : scalar.host.refund link node egress header = ok (.Ok credit, link1)) :
    link1.paused_by_controller = link.paused_by_controller ∧ link1.pause_parked = link.pause_parked := by
  obtain ⟨paused, parked, extra⟩ := link
  unfold scalar.host.refund image.HostPfcState.credit_state_mut at run
  rcases extra with _ | _ | _ | _
  · simp at run
  · dsimp only at run
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, _, run⟩ := bound run
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      cases same run
      exact ⟨rfl, rfl⟩
  · simp at run
  · dsimp only at run
    simp only [bind_ok] at run
    obtain ⟨⟨r, c1⟩, _, run⟩ := bound run
    cases r with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      cases same run
      exact ⟨rfl, rfl⟩

theorem fixed_unpaired {g g' : image.FlowGeneratorState} (same : fixedOf g' = fixedOf g) (none' : Unpaired g) : Unpaired g' := by
  intro r is
  have eq := congrArg Prod.snd same
  simp only [fixedOf, is] at eq
  cases kind : g.kind <;> rw [kind] at eq <;> try cases eq
  exact none' _ kind
/-! ## The steps of any pair -/

section
variable {net : image.SimulationImage} {flow : event.FlowId} {pfc pfc' : Option image.HostPfcState} {position : Usize}
  {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop} {g g' : image.FlowGeneratorState} {a : Raw}

/-- A step of a pair that is no Go-back-N pair. -/
theorem Touches.other (touch : Touches pfc pfc' position fun _ _ _ _ => True)
    (other : ∀ r, g.kind = .Roce r → Good g r → ¬Bare sel g.flow) : Touches pfc pfc' position (Agrees net sel active g g') := fun l' is => by
  obtain ⟨l, was, sets, cls, now, edit, _⟩ := touch l' is
  exact ⟨l, was, sets, cls, now, edit, fun r _ _ kind good bare _ _ => absurd bare (other r kind good)⟩

/-- An answer frees the place of its pair or none. -/
theorem finish_frees {action : scalar.pfc.Response} {cls : U8} {tracked parked : Option Usize} {r : image.RoceGenerator}
    {before} {row} (run : action.finish a cls tracked g r before = ok ((parked, row), g')) : parked = none ∨ parked = tracked := by
  have all : Sizes.Holds (action.finish a cls tracked g r before) fun res => res.1.1 = none ∨ res.1.1 = tracked := by
    rintro ⟨⟨remove, _⟩, _⟩ run
    unfold scalar.pfc.Response.finish at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨_, _, _⟩, last, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    split at last
    · cases same last; exact .inr rfl
    obtain ⟨⟨_, _⟩, _, last⟩ := bound last
    obtain ⟨⟨_, _⟩, inner, last⟩ := bound last
    cases same last
    split at inner
    · cases same inner; exact .inr rfl
    obtain ⟨_, one, inner⟩ := bound inner
    cases same inner
    split at one
    · split at one <;> cases same one
      · exact .inl rfl
      · exact .inr rfl
    · cases same one; exact .inr rfl
  exact all _ run

theorem respond_touches {cls : U8} {action : scalar.pfc.Response} {j t : image.FlowGeneratorState} {r : image.RoceGenerator}
    (run : scalar.host.link_respond pfc a cls action position j r none = ok (none, pfc', t)) :
    Touches pfc pfc' position fun _ _ _ _ => True := by
  intro l' some'
  unfold scalar.host.link_respond at run
  cases pfc with
  | none => obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run; cases same run; cases some'
  | some l =>
  obtain ⟨⟨o, g1, s⟩, one, run⟩ := bound run
  cases same run
  cases some'
  unfold scalar.pfc.host.respond at one
  simp only [core.option.Option.is_some, Option.isSome_some, core.bool.Bool.then_some, ite_true, bind_ok] at one
  obtain ⟨⟨⟨parked, row⟩, g2⟩, finish, one⟩ := bound one
  obtain ⟨sets, remove, one⟩ := bound one
  cases same one
  rcases finish_frees finish with rfl | rfl
  · cases same remove
    exact ⟨l, rfl, rfl, 0#u8, id, .refl _ _ _, trivial⟩
  · obtain ⟨sets', rfl, edit⟩ := removed remove
    exact ⟨l, rfl, rfl, cls, _, edit, trivial⟩

/-- **The timeout of a pair**, for each transport. -/
theorem timeout_touches {new : Renewal} (own : g.flow = flow) (sound : ∀ r, g.kind = .Roce r → Bare sel g.flow → Good g r)
    (step : anyQp net flow pfc sel position g a (some new)) :
    Touches pfc new.pfc position (Agrees net sel active g new.generator) := by
  rcases step with ⟨_, step⟩ | ⟨r, s, back, kind, found, _, cls, res, _, _, _, _, free, _⟩ | ⟨q, kind, _, cls, _, _, _, _, free, _⟩ |
    ⟨q, kind, _, _, _, _, _, _, rfl⟩
  · by_cases plain : ∃ r, g.kind = .Roce r ∧ Good g r
    · obtain ⟨r, kind, good⟩ := plain
      exact expired_link own step kind good
    · refine .other ?_ fun r kind good _ => plain ⟨r, kind, good⟩
      obtain ⟨_, _, _, cls, _, _, _, _, _, parked, record, _, _, _, finish, free, _⟩ := step
      refine released_touches (cls := cls) ?_ free
      rcases finish_frees finish with rfl | rfl
      · exact .inl rfl
      · split <;> simp
  · refine .other (released_touches (by split <;> simp) free) fun r _ _ bare => ?_
    obtain ⟨back', borrow⟩ := bare
    rw [own] at borrow
    have := same (found.symm.trans borrow)
    simp at this
  · exact .other (released_touches (by split <;> simp) free) fun r is => absurd (kind.symm.trans is) (by simp)
  · exact .other (.rests _ _) fun r is => absurd (kind.symm.trans is) (by simp)

theorem selective_tick_touches {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {next sourced count : U64}
    {node : event.NodeId} {before} :
    Sizes.Holds (scalar.selective.tick g r s next sourced pfc net node count a flow position before) fun res =>
      ∀ step, res.1 = .Ok step → Touches pfc res.2.2.2.2.2.2 position fun _ _ _ _ => True := by
  rintro ⟨res, g', r', s', next', sourced', pfc'⟩ run step is
  cases is
  unfold scalar.selective.tick at run
  obtain ⟨⟨o, g1, link1⟩, gate, run⟩ := bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  have touch := selective_gate_touches gate
  cases o with
  | some _ => cases same run; exact touch
  | none =>
    obtain ⟨⟨_, _, _, _, _, _⟩, _, run⟩ := bound run
    cases same run
    exact touch

theorem selective_touches {c : scalar.host.pair.Context} {next v : U64} {rows : scalar.host.RoceRows} :
    Sizes.Holds (scalar.host.pair.selective_repeat c g next v pfc sel rows) fun res =>
      ∀ step, res.1 = .Ok step → Touches pfc res.2.2.2.2.1 c.position fun _ _ _ _ => True := by
  unfold scalar.host.pair.selective_repeat
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       exact selective_tick_touches _ ‹scalar.selective.tick _ _ _ _ _ _ _ _ _ _ _ _ _ = _› _ (Sizes.went ‹_›))

theorem swift_leaves {c : scalar.host.pair.Context} {next v : U64} {rows : scalar.host.RoceRows} :
    Sizes.Holds (scalar.host.pair.swift c g next v pfc rows) fun res => res.2.2.2.2.1 = pfc := by
  unfold scalar.host.pair.swift
  unwind
  all_goals rfl

/-- **The pacing tick of a pair**, for each transport. -/
theorem tick_touches {HPCC : Bool} {found : Option roce_selective.RoceSelectiveSenderState} {count next sourced seq total : U64}
    {step : scalar.host.pair.Tick} {sel' : Option roce_selective.HostSelectiveRoceState} {rows : scalar.host.RoceRows} (runs : active)
    (own : g.flow = flow) (sound : ∀ r, g.kind = .Roce r → Bare sel g.flow → Good g r) (counts : Counted sel g)
    (which : scalar.selective.find_sender sel flow = ok found)
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc sel ⟨none, none⟩ = ok (.Ok step, g', seq, total, pfc', sel', rows)) :
    Touches pfc pfc' position (Agrees net sel active g g') := by
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨_, _, _, _, _⟩, ran, eq⟩ := bound run
    cases same eq
    obtain ⟨_, _, _, ⟨gate, _⟩ | ⟨gate, _⟩⟩ := PairTick.hpcc_ticked ran <;>
      exact .other (hpcc_gate_touches gate) fun r is => absurd (kind.symm.trans is) (by simp)
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, ran, eq⟩ := bound run
    cases same eq
    obtain rfl := swift_leaves _ ran
    exact .other (.rests _ _) fun r is => absurd (kind.symm.trans is) (by simp)
  rw [transport_other hpcc swift] at run
  unfold scalar.host.pair.tick at run
  cases found with
  | none =>
    rw [ite_eq_left (by rfl)] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, ran, eq⟩ := bound run
    cases same eq
    by_cases plain : ∃ r, g.kind = .Roce r ∧ Bare sel g.flow
    · obtain ⟨r, kind, bare⟩ := plain
      have good := sound r kind bare
      obtain ⟨after, spec, kind', _⟩ := good.ticks kind own (good.prefix kind bare counts) ran
      exact ticked_link runs own kind kind' spec
    · refine .other ?_ fun r kind _ bare => plain ⟨r, kind, bare⟩
      obtain ⟨_, _, _, _, _, _, _, ⟨_, gate, _⟩ | ⟨gate, _⟩⟩ := PairTick.go_back_n_ticked ran
      all_goals
        intro l' is
        obtain ⟨l, was, same', edit⟩ := gate_edits gate l' is
        rcases edit with ⟨still, _⟩ | ⟨cls, _, edit⟩
        · exact ⟨l, was, by rw [same'], 0#u8, id, by rw [still]; exact .refl _ _ _, trivial⟩
        · exact ⟨l, was, by rw [same'], cls, _, edit, trivial⟩
  | some s =>
    rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at run
    refine .other (selective_touches _ run _ rfl) fun r _ _ bare => ?_
    obtain ⟨back, borrow⟩ := bare
    rw [own] at borrow
    cases found_same which borrow

end

/-! ## The starts of a host without stages, and the releases -/

theorem unstaged_senders {net : image.SimulationImage} {node : event.NodeId} {now : U64}
    {sel : Option roce_selective.HostSelectiveRoceState} {b c : Board} {ms : List Begun} (alone : ¬Staged b.stages.val)
    (starts : Ensues net node now sel b ms c) : c.senders = b.senders := by
  rcases starts with ⟨_, _, rfl⟩ | ⟨_, all⟩
  · rfl
  · cases all with
    | done => rfl
    | more one _ =>
      obtain ⟨_, _, _, _, _, _, _, stage, _⟩ := one
      exact absurd ⟨_, List.mem_of_getElem? stage⟩ alone

/-- The pairs of a released class start again and leave its set. The other sets stay. -/
theorem released_class {parked left : Rooms} {p : Nat} {released : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global}
    (order : Ordered8 parked) (at' : parked.val[p]? = some released) (is : left.val = parked.val.set p ⟨[]⟩) :
    Ordered8 left ∧ ∀ (c : Nat) w', left.val[c]? = some w' → ∃ w, parked.val[c]? = some w ∧
      ∀ j, (∃ c₀, ∀ (c1 : Nat) v, parked.val[c1]? = some v → j ∈ members v → c1 = c₀) →
        (j ∈ members w' ↔ j ∈ members w ∧ j ∉ released.entries.map UScalar.val) := by
  refine ⟨fun w mem => ?_, fun c w' there => ?_⟩
  · rw [is] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · exact order w mem
    · exact List.Pairwise.nil
  · rw [is] at there
    by_cases mine : c = p
    · subst mine
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
      obtain rfl := Option.some.inj there
      exact ⟨released, at', fun j _ => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 h.2⟩⟩
    · rw [List.getElem?_set_ne (Ne.symm mine)] at there
      refine ⟨w', there, fun j lone => ⟨fun h => ⟨h, fun h' => mine ?_⟩, And.left⟩⟩
      obtain ⟨c₀, lone⟩ := lone
      exact (lone c w' there h).trans (lone p released at' h').symm

/-! ## The link in a whole run -/

/-- **The link of the LP is in a good state.** A switch has its ports instead. The stages are those of the image, since no
    host has one. -/
def Linked (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ → ∀ l, st.privateState.rest.state.pfc = some l →
      LinkSound net s₀ st.privateState.rest.state.generators.val s₀.stages.deref l
  | ⟨_, .switch, _⟩, _ => True

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host}
  {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- What a step leaves for its result: the link and the senders. -/
def After (net : image.SimulationImage) (s₀ : image.HostState) (k : HostArm.Kept) : Prop :=
  ∀ l, k.state.pfc = some l → LinkSound net s₀ k.state.generators.val s₀.stages.deref l

/-- A step that moves no pair into a wait or out of one. -/
theorem After.quiet {s₀ : image.HostState} {k k' : HostArm.Kept} (old : After net s₀ k)
    (path : Path Quiet k.state.generators.val k'.state.generators.val)
    (same' : ∀ l', k'.state.pfc = some l' → ∃ l, k.state.pfc = some l ∧ l'.paused_by_controller = l.paused_by_controller ∧
      l'.pause_parked = l.pause_parked) : After net s₀ k' := by
  intro l' is
  obtain ⟨l, was, sets, parked⟩ := same' l' is
  exact LinkSound.quiet (old l was) sets parked path

theorem After.moves {s₀ : image.HostState} {k : HostArm.Kept} (old : After net s₀ k) (k' : HostArm.Kept)
    (path : Path Quiet k.state.generators.val k'.state.generators.val) (link : k'.state.pfc = k.state.pfc) : After net s₀ k' :=
  old.quiet path fun l' is => ⟨l', link ▸ is, rfl, rfl⟩

theorem After.still {s₀ : image.HostState} {k : HostArm.Kept} (old : After net s₀ k) (k' : HostArm.Kept)
    (gens : k'.state.generators = k.state.generators) (link : k'.state.pfc = k.state.pfc) : After net s₀ k' :=
  old.moves k' (gens ▸ .refl _) link

/-- A step of one queue pair. -/
theorem After.one {s₀ : image.HostState} {k : HostArm.Kept} (old : After net s₀ k)
    (sound : List.Forall₂ (Sound net s₀) s₀.generators.val k.state.generators.val)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare k.state.roce_selective flow) (k' : HostArm.Kept) (position : Usize)
    (g g' : image.FlowGeneratorState) (at' : k.state.generators.val[position.val]? = some g)
    (gens : k'.state.generators = k.state.generators.set position g')
    (touch : Touches k.state.pfc k'.state.pfc position (Agrees net k.state.roce_selective
      (PfcControl.Host.activeAt s₀.stages.deref position.val = true) g g')) : After net s₀ k' := by
  intro l' is
  have := LinkSound.one old sound plain at' touch l' is
  rw [gens]
  simpa using this

/-- A host that sends pays at most for the packet. -/
theorem After.serves {s₀ : image.HostState} {write} (old : After net s₀ input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    After net s₀ res.nextState.privateState.rest := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · obtain ⟨_, rfl⟩ := pick; exact old.still _ rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
    refine old.quiet (.refl _) fun l' is => ?_
    obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
    exact ⟨l, was, rfl, rfl⟩

/-- A timeout of a TCP sender. -/
theorem After.expires {s₀ : image.HostState} {plan : Plan HostArm.Kept} (old : After net s₀ input.privateState.rest)
    (does : TcpTimeout.Timeouts input a plan) : After net s₀ plan.rest := by
  cases does with
  | stale => exact old.still _ rfl rfl
  | due R =>
    refine old.moves _ ((Path.expired_loop (fun due => .none (expired_unpaired due)) _ _ R.expires).trans ?_) rfl
    have := Path.set (R := Quiet) R.sender (.none (prepared_unpaired R.prepares))
    rw [← R.stores] at this
    exact this

/-- **What the shared handler of an arriving packet does to the link.** -/
theorem After.replies {content : Sent} {carried : Carried} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (flat : Unstaged r.net)
    (off : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest) (remote : a.kind = .RemoteArrival) (low : a.key.phase.val = 0)
    (senders : Senders r.net ⟨id, .host, slot⟩ input) {s₀ : image.HostState} (first : r.net.host_states.val[slot]? = some s₀)
    (old : After r.net s₀ input.privateState.rest) (does : hostReplies r.HPCC content carried .host input a plan timer) :
    After r.net s₀ plan.rest := by
  have sound := senders s₀ first
  have own' := now.occurs.image
  have alone := now.unstaged flat
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have good : ∀ {g : image.FlowGeneratorState}, g ∈ input.privateState.rest.state.generators.val →
      ∀ r, g.kind = .Roce r → Bare input.privateState.rest.state.roce_selective g.flow → Good g r :=
    fun mem _ kind bare => senders.good now mem kind bare
  have still := old.still
  have moves := old.moves
  have one := old.one sound plain
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl
  | tcpData =>
    obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    cases takes
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl
  | tcpAck =>
    obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does
    obtain rfl := unstaged_step (.inr (by exact alone)) ends
    have eq := unstaged_senders (by exact alone) starts
    cases credits with
    | rests hears _ =>
      refine moves _ (show Path Quiet _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl
      rw [eq]
      exact Path.at hears.sender (.none (heard_unpaired hears.step))
    | sends hears _ _ _ prepares =>
      refine moves _ (show Path Quiet _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl
      rw [eq]
      have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
      exact (Path.at hears.sender (.none (heard_unpaired hears.step))).trans (Path.at (mid _) (.none (prepared_unpaired prepares)))
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact moves _ (Path.at at' fun r is => ⟨r, is, Iff.rfl⟩) rfl
    · exact still _ rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    refine moves _ (Path.at at' (.none (fixed_unpaired (feedback_cut step).1.1 fun r is => ?_))) rfl
    obtain ⟨_, other⟩ := noticed step
    cases is.symm.trans other
  | roceFeedback =>
    obtain ⟨_, _, _, _, position, _, g, out, _, _, _, _, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, rfl⟩ := unstaged_follows (by exact alone) rfl starts
    refine one _ position g out.generator at' rfl ?_
    have own := now.occurs.named index found at'
    by_cases back : ∃ r, g.kind = .Roce r ∧ Bare input.privateState.rest.state.roce_selective g.flow
    · obtain ⟨r, kind, bare⟩ := back
      rw [own', ← own] at class'
      exact acked_link class' step kind (good (List.mem_of_getElem? at') r kind bare)
    · obtain ⟨_, _, _, _, _, _, _, _, _, link, _⟩ := step
      exact .other (respond_touches link) fun r kind _ bare => back ⟨r, kind, bare⟩
  | selectiveData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl
  | selectiveFeedback =>
    obtain ⟨_, _, position, _, g, out, _, _, _, _, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, rfl⟩ := unstaged_follows (by exact alone) rfl starts
    refine one _ position g out.generator at' rfl ?_
    have own := now.occurs.named index found at'
    obtain ⟨_, _, _, _, _, _, _, _, _, looks, _, link, _⟩ := step
    refine .other (unpark_touches link) fun r _ _ bare => ?_
    obtain ⟨back, borrow⟩ := bare
    rw [own] at borrow
    have := same (looks.symm.trans borrow)
    simp at this
  | hpccData => exact absurd (off.symm.trans does.1) (by simp)
  | hpccFeedback => exact absurd (off.symm.trans does.1) (by simp)
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, step, _, resumed, rfl, _⟩ := does
    have link' := old link port
    have ascends : ∀ c ∈ sets.val, Ascending c := ascending_after link'.sets fun mask before _ =>
      (commanded_sound remote low link'.sets step mask before).2.2
    intro l' is
    obtain rfl := Option.some.inj is
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', all, starts, _, is⟩ := resumed
      obtain ⟨order, sets'⟩ := released_class link'.order at' is
      rw [← positions_all all] at sets'
      exact LinkSound.revived link' sound plain (awakens (fun _ _ => rfl) starts) ascends order sets'
    · obtain ⟨_, _, rfl, rfl, _⟩ := resumed
      exact ⟨ascends, link'.order, link'.stalled⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after, _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    have link' := old link port
    obtain ⟨sets, parked⟩ : link1.paused_by_controller = link.paused_by_controller ∧ link1.pause_parked = link.pause_parked :=
      refund_sets refund
    intro l' is
    obtain rfl := Option.some.inj is
    obtain ⟨_, order, moves⟩ := unparks.wakes (parked ▸ link'.order)
    refine LinkSound.revived link' sound plain (awakens (fun _ _ => rfl) starts) (sets ▸ link'.sets) order fun c w' at' => ?_
    obtain ⟨w, there, rel⟩ := moves c w' at'
    exact ⟨w, parked ▸ there, fun j _ => rel j⟩
  | notice =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does
    obtain ⟨-, C, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
    have eq := unstaged_senders (fun is => alone (Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is))) starts
    exact still _ eq rfl

/-- **Each step of a host keeps its link in a good state.** -/
theorem Linked.step (flat : Unstaged r.net) (off : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (senders : Senders r.net ⟨id, .host, slot⟩ input) (old : Linked r.net ⟨id, .host, slot⟩ input) :
    Linked r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have sound := senders s₀ first
  have old : After r.net s₀ input.privateState.rest := old s₀ first
  change After r.net s₀ res.nextState.privateState.rest
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have alone := now.unstaged flat
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have runs : ∀ i, PfcControl.Host.activeAt s₀.stages.deref i = true := by
    intro i
    unfold PfcControl.Host.activeAt
    cases is : (s₀.stages.deref.val[i]?).join with
    | none => rfl
    | some s => exact absurd ⟨s, joined_mem (by simpa [alloc.vec.Vec.deref] using is)⟩ (flat s₀ (List.mem_of_getElem? first))
  have good : ∀ {g : image.FlowGeneratorState}, g ∈ input.privateState.rest.state.generators.val →
      ∀ r, g.kind = .Roce r → Bare input.privateState.rest.state.roce_selective g.flow → Good g r :=
    fun mem _ kind bare => senders.good now mem kind bare
  have still := old.still
  have moves := old.moves
  have one := old.one sound plain
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      After r.net s₀ res.nextState.privateState.rest := fun call =>
    old.serves (write := fun _ d => d) (by rw [writing_none rfl]; exact call)
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      After r.net s₀ res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact still _ rfl rfl
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨_, _, b, _, does, planned⟩ := call.does
    rw [planned]
    cases does with
    | preloaded => exact still _ rfl rfl
    | constant _ _ at' size step _ stored =>
      exact moves _ (stored ▸ .set at' (.none (constant_unpaired step))) rfl
    | tcp _ _ at' first _ _ prepares _ stored =>
      exact moves _ (stored ▸ .set at' (.none (prepared_unpaired prepares))) rfl
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact still _ rfl rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        refine one _ position g new.generator at' rfl ?_
        rw [own'] at step
        exact timeout_touches (now.occurs.named index found at') (good (List.mem_of_getElem? at')) step
    · rw [call.result]
      exact old.expires call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact After.replies flat off now call.remote (by rw [phase, call.remote]; rfl) senders first old call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | pair _ _ does =>
      obtain ⟨_, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
      refine one _ position g g' at' rfl ?_
      have mem := List.mem_of_getElem? at'
      rw [own'] at step
      exact tick_touches (runs _) (now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') (good mem) (counted g mem) which step
    | source _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
      exact moves _ (Path.at at' (.none (fixed_unpaired step.stepped.choose_spec.2.fixed fun r is => sourceless is step))) rfl
    | compute _ _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ends, _⟩ := does
      obtain ⟨s, _, is, _⟩ := ends.computes
      exact absurd ⟨s, joined_mem is⟩ alone
    | message _ _ _ does =>
      obtain ⟨_, _, _, g', _, _, _, _, _, _, _, _, _, _, at', ends, counts, _, starts, rfl, _⟩ := does
      obtain ⟨-, C, -, -⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) counts
      have eq := unstaged_senders (fun is => alone (Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is))) starts
      refine moves _ (show Path Quiet _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl
      rw [eq]
      exact Path.at at' (.none (notified_unpaired ends))
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **The link of each host is in a good state at the start**: the image has it so. -/
theorem Linked.start {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y} (checked : Start.Bound r.net)
    {B : model.TransitionHandler → Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts r.net mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, Linked r.net n (before.localState n) := by
  rintro ⟨id, role, slot⟩ mem
  cases role with
  | switch => trivial
  | host =>
    intro s₀ first l is
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
      rw [state, copy.1]; rfl
    have port : unrecorded s₀.pfc = some l := by
      rw [← is, state, copy.1]; rfl
    obtain ⟨l₀, was, sets, parked⟩ : ∃ l₀, s₀.pfc = some l₀ ∧ l.paused_by_controller = l₀.paused_by_controller ∧
        l.pause_parked = l₀.pause_parked := by
      rcases link : s₀.pfc with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> rw [link] at port <;> cases port <;> exact ⟨_, rfl, rfl, rfl⟩
    rw [same]
    exact LinkSound.quiet (checked.waits s₀ (List.mem_of_getElem? first) l₀ was) sets parked (.refl _)

/-- **The link of each host is in a good state in every state of a run.** -/
theorem linked {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (flat : Unstaged im) (off : r.HPCC = false) (own : r.net = im)
    (stop : r.image.stopTimeNs = im.stop_time_ns.val) {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Linked im f.node f.input := by
  have senders := senders_sound p checked flat own stop start run
  subst own
  refine (run.loop.always (Linked r.net) ?_ ?_).1
  · exact Linked.start checked start run
  · intro f mem old
    have senders := senders f mem
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called pending eq senders
    subst parent eq
    cases role with
    | switch => trivial
    | host => exact Linked.step flat off (occurs sync member) (phased sync pending) called senders old

end

end DispatchProof.OnSpec
