import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.OnSpec.Stalled
import Proof.Dispatch.OnSpec.SwitchPfc
import Proof.Dispatch.CreditWakes

/-! # The sets of waiting pairs at the link of a host

The link of a host keeps, for each class, the set of the queue pairs that wait for it. In each state of a run the
Go-back-N pairs and the HPCC pairs in these sets are exactly those that wait for the link (`LinkSound`). `Recovers` says the same of the
pairs with selective records. So a release starts the pairs again that the specification names, and no other one. This file has the steps of one sender and the restarts.
[StageLink.lean](StageLink.lean) puts them together for each call of a host. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {s₀ : image.HostState} {gens gens' : List image.FlowGeneratorState}
  {stages : Slice (Option image.CollectiveStage)} {l l' : image.HostPfcState}

/-- The sender is no RoCE pair. -/
def Unpaired (g : image.FlowGeneratorState) : Prop := ∀ r, g.kind ≠ .Roce r

/-- The sender never waits in a set of the link: it is no RoCE pair and no HPCC pair. -/
def Apart (g : image.FlowGeneratorState) : Prop := Unpaired g ∧ ∀ q, g.kind ≠ .Hpcc q

/-- The pair waits after the step exactly if it waited before it. -/
def Quiet (g g' : image.FlowGeneratorState) : Prop :=
  (∀ r', g'.kind = .Roce r' → ∃ r, g.kind = .Roce r ∧ (Stalled g' r' ↔ Stalled g r)) ∧
    ∀ q', g'.kind = .Hpcc q' → ∃ q, g.kind = .Hpcc q ∧ (Halted g' q' ↔ Halted g q)

theorem Quiet.none {g g' : image.FlowGeneratorState} (other : Apart g') : Quiet g g' :=
  ⟨fun r is => absurd is (other.1 r), fun q is => absurd is (other.2 q)⟩

/-- A step that moves no pair into a wait or out of one, and no set of the link. -/
theorem LinkSound.quiet (old : LinkSound net s₀ gens stages l) (sets : l'.paused_by_controller = l.paused_by_controller)
    (parked : l'.pause_parked = l.pause_parked) (path : Path Quiet gens gens') : LinkSound net s₀ gens' stages l' := by
  have one : ∀ {g g'}, Relation.ReflTransGen Quiet g g' → Quiet g g' := fun path => by
    induction path with
    | refl => exact ⟨fun r is => ⟨r, is, Iff.rfl⟩, fun q is => ⟨q, is, Iff.rfl⟩⟩
    | tail _ last ih =>
      refine ⟨fun r is => ?_, fun q is => ?_⟩
      · obtain ⟨r1, is1, same1⟩ := last.1 r is
        obtain ⟨r2, is2, same2⟩ := ih.1 r1 is1
        exact ⟨r2, is2, same1.trans same2⟩
      · obtain ⟨q1, is1, same1⟩ := last.2 q is
        obtain ⟨q2, is2, same2⟩ := ih.2 q1 is1
        exact ⟨q2, is2, same1.trans same2⟩
  have size : gens.length = gens'.length := List.Forall₂.length_eq path
  have back : ∀ {i : Nat} {g'}, gens'[i]? = some g' → ∃ g, gens[i]? = some g ∧ Quiet g g' := fun {i g'} at' => by
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
    have step := (List.forall₂_iff_get.mp path).2 i (size ▸ inside) inside
    simp only [List.get_eq_getElem, eq] at step
    exact ⟨_, List.getElem?_eq_getElem (size ▸ inside), one step⟩
  refine ⟨sets ▸ old.sets, parked ▸ old.order, fun i g₀ r₀ g' r' cls at₀ kind₀ bare class' at' kind' c w there => ?_,
    fun i g₀ q₀ g' q' cls at₀ kind₀ class' at' kind' c w there => ?_⟩ <;> obtain ⟨g, at1, step⟩ := back at'
  · obtain ⟨r, kind, same⟩ := step.1 r' kind'
    rw [same]
    exact old.stalled i g₀ r₀ g r cls at₀ kind₀ bare class' at1 kind c w (parked ▸ there)
  · obtain ⟨q, kind, same⟩ := step.2 q' kind'
    rw [same]
    exact old.halted i g₀ q₀ g q cls at₀ kind₀ class' at1 kind c w (parked ▸ there)

/-- What a step of the pair at `position` may do to the sets of the link: the set of its class changes at most there, and no other changes. -/
def Touches (link link' : Option image.HostPfcState) (position : Usize) (how : U8 → (Prop → Prop) → Rooms → Rooms → Prop) : Prop :=
  ∀ l', link' = some l' → ∃ l, link = some l ∧ l'.paused_by_controller = l.paused_by_controller ∧
    ∃ cls now, Edits l.pause_parked l'.pause_parked cls position.val now ∧ how cls now l.pause_parked l'.pause_parked

theorem Touches.any {link link' : Option image.HostPfcState} {position : Usize} {how}
    (touch : Touches link link' position how) : Touches link link' position fun _ _ _ _ => True := fun l' is => by
  obtain ⟨l, was, sets, cls, now, edit, _⟩ := touch l' is
  exact ⟨l, was, sets, cls, now, edit, trivial⟩

theorem Touches.rests (link : Option image.HostPfcState) (position : Usize) : Touches link link position fun _ _ _ _ => True :=
  fun l' is => ⟨l', is, rfl, 0#u8, id, .refl _ _ _, trivial⟩

/-- **The Go-back-N pair or HPCC pair `g` that becomes `g'` is in its set afterwards exactly if it waits.** The pair and the change of
    its set agree, or both stay. -/
structure Agrees (net : image.SimulationImage) (sel : Option roce_selective.HostSelectiveRoceState) (active : Prop)
    (g g' : image.FlowGeneratorState) (cls : U8) (now : Prop → Prop) (old new : Rooms) : Prop where
  pair : ∀ r r' cls₀, g.kind = .Roce r → Good g r → Bare sel g.flow → scalar.image_flow_priority net g.flow = ok (.Ok cls₀) →
    g'.kind = .Roce r' → new = old ∧ (Stalled g' r' ↔ Stalled g r) ∨ cls = cls₀ ∧ (now (active ∧ Stalled g r) ↔ active ∧ Stalled g' r')
  window : ∀ q q' cls₀, g.kind = .Hpcc q → Holding g q → scalar.image_flow_priority net g.flow = ok (.Ok cls₀) →
    g'.kind = .Hpcc q' → new = old ∧ (Halted g' q' ↔ Halted g q) ∨ cls = cls₀ ∧ (now (active ∧ Halted g q) ↔ active ∧ Halted g' q')

/-- **A step of one pair and its set.** -/
theorem LinkSound.one {sel : Option roce_selective.HostSelectiveRoceState} {link link' : Option image.HostPfcState} {position : Usize}
    {g g' : image.FlowGeneratorState} (old : ∀ l, link = some l → LinkSound net s₀ gens stages l)
    (sound : List.Forall₂ (Sound net s₀) s₀.generators.val gens)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (before : ∀ {i : Nat} {g}, gens[i]? = some g → ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow) (at' : gens[position.val]? = some g)
    (touch : Touches link link' position (Agrees net sel (PfcControl.Host.activeAt stages position.val = true) g g')) :
    ∀ l', link' = some l' → LinkSound net s₀ (gens.set position.val g') stages l' := by
  intro l' is
  obtain ⟨l, was, sets, cls, now, edit, agrees⟩ := touch l' is
  have old := old l was
  obtain ⟨order, moves⟩ := edit old.order
  /- What the change of the sets says of the pair at `position`. -/
  have mine : ∀ {p p' : Prop} {cls₀ : U8} {c : Nat} {w'}, l'.pause_parked.val[c]? = some w' →
      (∀ w, l.pause_parked.val[c]? = some w → (position.val ∈ members w ↔ c = cls₀.val ∧ PfcControl.Host.activeAt stages position.val = true ∧ p)) →
      (l'.pause_parked = l.pause_parked ∧ (p' ↔ p) ∨ cls = cls₀ ∧ (now (PfcControl.Host.activeAt stages position.val = true ∧ p) ↔
        PfcControl.Host.activeAt stages position.val = true ∧ p')) →
      (position.val ∈ members w' ↔ c = cls₀.val ∧ PfcControl.Host.activeAt stages position.val = true ∧ p') := by
    intro p p' cls₀ c w' there before agree
    rcases agree with ⟨same, still⟩ | ⟨rfl, agree⟩
    · rw [still]; exact before w' (same ▸ there)
    · obtain ⟨w, at2, rel⟩ := moves c w' there
      refine (rel _).trans ?_
      have before := before w at2
      by_cases mine : c = cls.val
      · rw [ite_eq_left ⟨mine, rfl⟩, show (position.val ∈ members w) = _ from propext before]
        simp only [mine, true_and]
        exact agree
      · rw [ite_eq_right (fun h => mine h.1), before]
        simp [mine]
  have away : ∀ {i c : Nat} {w'}, i ≠ position.val → l'.pause_parked.val[c]? = some w' →
      ∃ w, l.pause_parked.val[c]? = some w ∧ (i ∈ members w' ↔ i ∈ members w) := fun {i c w'} here there => by
    obtain ⟨w, at2, rel⟩ := moves c w' there
    exact ⟨w, at2, (rel i).trans (by rw [ite_eq_right (fun h => here h.2)])⟩
  have own : ∀ {g₀}, s₀.generators.val[position.val]? = some g₀ → Sound net s₀ g₀ g := fun {g₀} at₀ => by
    have both := (List.forall₂_iff_get.mp sound).2 position.val (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
    simpa only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] using both
  have size := (List.getElem?_eq_some_iff.mp at').1
  refine ⟨sets ▸ old.sets, order, fun i g₀ r₀ g1 r1 cls₀ at₀ kind₀ bare class' at1 kind1 c w' there => ?_,
    fun i g₀ q₀ g1 q1 cls₀ at₀ kind₀ class' at1 kind1 c w' there => ?_⟩ <;> by_cases here : i = position.val
  · subst here
    rw [List.getElem?_set_self size] at at1
    obtain rfl := Option.some.inj at1
    obtain ⟨r, kind, flow, good⟩ := (own at₀).pair r₀ kind₀ bare
    exact mine there (fun w => old.stalled position.val g₀ r₀ g r cls₀ at₀ kind₀ bare class' at' kind c w)
      (agrees.1 r r1 cls₀ kind good (flow ▸ plain _ bare) (flow ▸ class') kind1)
  · rw [List.getElem?_set_ne (Ne.symm here)] at at1
    obtain ⟨w, at2, rel⟩ := away here there
    exact rel.trans (old.stalled i g₀ r₀ g1 r1 cls₀ at₀ kind₀ bare class' at1 kind1 c w at2)
  · subst here
    rw [List.getElem?_set_self size] at at1
    obtain rfl := Option.some.inj at1
    obtain ⟨q, kind, holding⟩ := (own at₀).window q₀ kind₀
    obtain ⟨_, there₀, flow⟩ := before at'
    cases at₀.symm.trans there₀
    exact mine there (fun w => old.halted position.val g₀ q₀ g q cls₀ at₀ kind₀ class' at' kind c w)
      (agrees.2 q q1 cls₀ kind holding (flow ▸ class') kind1)
  · rw [List.getElem?_set_ne (Ne.symm here)] at at1
    obtain ⟨w, at2, rel⟩ := away here there
    exact rel.trans (old.halted i g₀ q₀ g1 q1 cls₀ at₀ kind₀ class' at1 kind1 c w at2)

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
  refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 _ _ c k2 => .inr ⟨?_, ?_⟩, fun _ _ _ k1 => nomatch kind.symm.trans k1⟩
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
  refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 _ _ c k2 => .inr ⟨?_, ?_⟩, fun _ _ _ k1 => nomatch kind.symm.trans k1⟩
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
  · refine ⟨l, was, by rw [same'], 0#u8, id, by rw [still]; exact .refl _ _ _, fun r1 r2 _ k1 good _ _ k2 => .inl ⟨still, ?_⟩,
      fun _ _ _ k1 => nomatch kind.symm.trans k1⟩
    cases kind.symm.trans k1
    cases kind'.symm.trans k2
    rw [waits good, none']
    simp [armed_awake armed]
  · refine ⟨l, was, by rw [same'], cls, _, edit, fun r1 r2 cls₀ k1 good _ c k2 => .inr ⟨?_, ?_⟩, fun _ _ _ k1 => nomatch kind.symm.trans k1⟩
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

/-- An HPCC pair stays one in a good state. If it is listed, it does not wait afterwards. If not, it stays the same. -/
theorem revived_window {ps : List Usize} {m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps gens m ts) {j : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator}
    (at' : gens[j]? = some g) (kind : g.kind = .Hpcc q) (holding : Holding g q) :
    ∃ g' q', m[j]? = some g' ∧ g'.kind = .Hpcc q' ∧ (Halted g' q' → Halted g q ∧ j ∉ ps.map UScalar.val) ∧ (j ∉ ps.map UScalar.val → g' = g) := by
  induction all generalizing g q with
  | done => exact ⟨g, q, at', kind, fun waits => ⟨waits, List.not_mem_nil⟩, fun _ => rfl⟩
  | @more p ps l m h o h' ts there one rest ih =>
    by_cases here : p.val = j
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      obtain ⟨_, _, step⟩ := one
      obtain ⟨q1, kind1, holding1, awake⟩ := holding.revives kind step
      obtain ⟨g2, q2, at2, kind2, waits, _⟩ := ih (List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1) kind1 holding1
      exact ⟨g2, q2, at2, kind2, fun h => absurd (waits h).1 awake, fun no => absurd List.mem_cons_self no⟩
    · obtain ⟨g2, q2, at2, kind2, waits, same⟩ := ih (by rw [List.getElem?_set_ne here]; exact at') kind holding
      refine ⟨g2, q2, at2, kind2, fun h => ⟨(waits h).1, ?_⟩, fun no => same fun h => no (List.mem_cons_of_mem _ h)⟩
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
  have own : ∀ {i : Nat} {g₀ g'}, s₀.generators.val[i]? = some g₀ → gens'[i]? = some g' → ∃ g, gens[i]? = some g ∧ Sound net s₀ g₀ g :=
    fun {i g₀ g'} at₀ at' => by
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
      have inside : i < gens.length := revived_length all ▸ inside
      have both := (List.forall₂_iff_get.mp sound).2 i (List.getElem?_eq_some_iff.mp at₀).1 inside
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2] at both
      exact ⟨_, List.getElem?_eq_getElem inside, both⟩
  have leaves : ∀ {i c : Nat} {cls : U8} {p p' : Prop} {w'}, l'.pause_parked.val[c]? = some w' →
      (∀ (c : Nat) w, l.pause_parked.val[c]? = some w → (i ∈ members w ↔ c = cls.val ∧ PfcControl.Host.activeAt stages i = true ∧ p)) →
      (p' → p ∧ i ∉ ps.map UScalar.val) → (i ∉ ps.map UScalar.val → p → p') →
      (i ∈ members w' ↔ c = cls.val ∧ PfcControl.Host.activeAt stages i = true ∧ p') := by
    intro i c cls p p' w' there before waits same
    obtain ⟨w, at2, rel⟩ := moves c w' there
    refine (rel i ⟨cls.val, fun c1 v at3 mem => ((before c1 v at3).mp mem).1⟩).trans ?_
    rw [before c w at2]
    exact ⟨fun ⟨⟨is, active, waits⟩, no⟩ => ⟨is, active, same no waits⟩, fun ⟨is, active, waits'⟩ => ⟨⟨is, active, (waits waits').1⟩, (waits waits').2⟩⟩
  refine ⟨sets, order, fun i g₀ r₀ g' r' cls at₀ kind₀ bare class' at' kind' c w' there => ?_,
    fun i g₀ q₀ g' q' cls at₀ kind₀ class' at' kind' c w' there => ?_⟩ <;> obtain ⟨g, here, both⟩ := own at₀ at'
  · obtain ⟨r, kind, flow, good⟩ := both.pair r₀ kind₀ bare
    obtain ⟨g1, r1, at1, kind1, _, _, waits, same⟩ := revived_pair all here kind good (flow ▸ plain _ bare)
    obtain rfl := Option.some.inj (at1.symm.trans at')
    cases kind1.symm.trans kind'
    exact leaves there (old.stalled i g₀ r₀ g r cls at₀ kind₀ bare class' here kind) waits fun no stalled => by
      obtain rfl := same no; cases kind.symm.trans kind1; exact stalled
  · obtain ⟨q, kind, holding⟩ := both.window q₀ kind₀
    obtain ⟨g1, q1, at1, kind1, waits, same⟩ := revived_window all here kind holding
    obtain rfl := Option.some.inj (at1.symm.trans at')
    cases kind1.symm.trans kind'
    exact leaves there (old.halted i g₀ q₀ g q cls at₀ kind₀ class' here kind) waits fun no waits => by
      obtain rfl := same no; cases kind.symm.trans kind1; exact waits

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

/-- A pair whose tick is due does not wait. -/
theorem Holding.awake {q : hpcc.HpccGenerator} (armed : q.pacer_armed = true) : ¬Halted g q := by
  rintro ⟨idle, _⟩
  have idle : HpccProof.pacerOf _ _ q = .idle := idle
  unfold HpccProof.pacerOf at idle
  rw [ite_eq_left armed] at idle; cases idle

/-- **The pacing tick of an HPCC pair**: on a closed link it enters its set if it has data to send. -/
theorem hpcc_ticked_link {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop} {q : hpcc.HpccGenerator} {node : event.NodeId}
    {count next sourced seq total : U64} {step : scalar.host.pair.Tick} (runs : active) (own : g.flow = flow) (kind : g.kind = .Hpcc q)
    (holding : Holding g q) (run : scalar.host.pair.hpcc
      { network := net, full := false, node := node, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc = ok (.Ok step, g', seq, total, pfc')) : Touches pfc pfc' position (Agrees net sel active g g') := by
  obtain ⟨armed, now, _⟩ := hpcc_due kind run
  obtain ⟨q0, g1, kind0, how⟩ := PairTick.hpcc_ticked run
  cases kind.symm.trans kind0
  have awake : ¬Halted g q := Holding.awake armed
  intro l' is
  rcases how with ⟨gate, _, rfl, _⟩ | ⟨gate, paced, q', pace, _⟩ <;>
    rcases HpccProof.gate_spec holding (holding.one armed) gate with ⟨no, same1, same2, _⟩ |
      ⟨no, host, host', cls, was, is', prio, _, state, _, kind2, still, park⟩ <;> cases no
  · cases is'.symm.trans is
    have after : Halted g' (HpccProof.disarmed q) ↔ (HpccProof.senderOf g q []).waits (HpccProof.flowOf q) = true := by
      unfold Halted; rw [state, still.same]; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    by_cases waits : (HpccProof.senderOf g q []).waits (HpccProof.flowOf q) = true
    · rw [ite_eq_left waits] at park
      obtain ⟨set, set', new, read, insert, rfl⟩ := park
      refine ⟨host, was, rfl, cls, _, stored (by
          have take : Array.index_mut_usize host.pause_parked (core.convert.num.FromUsizeU8.from cls) =
              ok (set, host.pause_parked.set (core.convert.num.FromUsizeU8.from cls)) := by
            unfold Array.index_mut_usize; rw [read, bind_tc_ok]
          rw [show lift (core.convert.num.FromUsizeU8.from cls) = ok (core.convert.num.FromUsizeU8.from cls) from rfl, bind_ok, take, bind_ok]
          dsimp only at insert
          simp [insert]), fun _ _ _ k1 => (nomatch kind.symm.trans k1),
        fun q1 q2 cls₀ k1 _ c k2 => .inr ⟨?_, ?_⟩⟩
      · rw [own] at c
        have := same (prio.symm.trans c); simpa using this
      · cases kind2.symm.trans k2
        exact ⟨fun _ => ⟨runs, after.mpr waits⟩, fun _ => trivial⟩
    · rw [ite_eq_right waits] at park
      subst park
      refine ⟨_, was, rfl, cls, id, .refl _ _ _, fun _ _ _ k1 => (nomatch kind.symm.trans k1), fun q1 q2 cls₀ k1 _ _ k2 => .inl ⟨rfl, ?_⟩⟩
      cases kind.symm.trans k1
      cases kind2.symm.trans k2
      exact ⟨fun h => absurd (after.mp h) waits, fun h => absurd h awake⟩
  · subst same1 same2
    obtain ⟨state, _, _, _, _, kind2, still, _⟩ := HpccProof.pace_spec holding armed now pace
    refine ⟨l', is, rfl, 0#u8, id, .refl _ _ _, fun _ _ _ k1 => (nomatch kind.symm.trans k1), fun q1 q2 cls₀ k1 _ _ k2 => .inl ⟨rfl, ?_⟩⟩
    cases kind.symm.trans k1
    cases kind2.symm.trans k2
    refine ⟨fun h => ?_, fun h => absurd h awake⟩
    unfold Halted at h
    rw [state, still.same] at h
    rw [tick_resting h.1] at h
    cases h.2

/-- **The timeout of an HPCC pair**: it goes back, so it does not wait, and it leaves its set. -/
theorem hpcc_expired_link {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop} {q : hpcc.HpccGenerator} {new : Renewal}
    (own : g.flow = flow) (kind : g.kind = .Hpcc q) (holding : Holding g q) (step : hpccQp net flow pfc sel position g a (some new)) :
    Touches pfc new.pfc position (Agrees net sel active g new.generator) := by
  obtain ⟨q0, kind0, live, cls, _, q', prio, late, free, _⟩ := step
  cases kind.symm.trans kind0
  obtain ⟨state, _, _, holds, kind2, still⟩ := HpccProof.timeout_spec holding live late
  have rests : Pending (HpccProof.flowOf q') (HpccProof.senderOf new.generator q' []) = false := by
    rw [state, still.same]; exact restart_pending _ _ _ _
  rw [waits_parks, parks_pending holds, rests, ite_eq_right (by simp)] at free
  intro l' is
  obtain ⟨l, was, same', edit⟩ := unparked (show scalar.host.timeout.unpark pfc cls position = ok new.pfc from free) l' is
  refine ⟨l, was, by rw [same'], cls, _, edit, fun _ _ _ k1 => (nomatch kind.symm.trans k1), fun q1 q2 cls₀ k1 _ c k2 => .inr ⟨?_, ?_⟩⟩
  · rw [own] at c
    have := same (prio.symm.trans c); simpa using this
  · cases kind2.symm.trans k2
    refine ⟨False.elim, fun h => ?_⟩
    rw [resting_pending h.2.1 h.2.2] at rests; cases rests

end

/-! ## The calls that write a sender without a queue pair -/

theorem stored_apart {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} (run : scalar.tcp.store g t = ok g') : Apart g' := by
  have all : Sizes.Holds (scalar.tcp.store g t) Apart := by
    unfold scalar.tcp.store
    unwind
    refine ⟨fun r is => ?_, fun r is => ?_⟩ <;> simp at is
  exact all _ run

theorem prepared_apart {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {cursor sourced cursor' sourced' : U64}
    {retry : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan}
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) : Apart g' := by
  have all : Sizes.Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res => ∀ t, res.1 = .Ok t → Apart res.2.1 := by
    unfold scalar.tcp.prepare
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_apart ‹_›
  exact all _ run _ rfl

theorem initial_apart {node : event.NodeId} {now sourced sourced' : U64}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) : Apart g' := by
  have all : Sizes.Holds (scalar.tcp.initial node now packet header g sourced) fun res => ∀ t, res.1 = .Ok t → Apart res.2.1 := by
    unfold scalar.tcp.initial
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_apart ‹_›
  exact all _ run _ rfl

theorem expired_apart {node : event.NodeId} {a : Raw} {g g' : image.FlowGeneratorState} {hit}
    (run : scalar.tcp.timeout g node a = ok (some hit, g')) : Apart g' := by
  have all : Sizes.Holds (scalar.tcp.timeout g node a) fun res => ∀ t, res.1 = some t → Apart res.2 := by
    unfold scalar.tcp.timeout
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (refine ⟨fun r is => ?_, fun r is => ?_⟩ <;> simp at is)
  exact all _ run _ rfl

theorem heard_apart {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack} {full : Bool}
    {g g' : image.FlowGeneratorState} {note}
    (run : scalar.tcp.feedback DCTCP node key flow h full g = ok (.Ok note, g')) : Apart g' := by
  have all : Sizes.Holds (scalar.tcp.feedback DCTCP node key flow h full g) fun res => ∀ t, res.1 = .Ok t → Apart res.2 := by
    unfold scalar.tcp.feedback
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | exact stored_apart ‹_›
  exact all _ run _ rfl

theorem constant_apart {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next next' nodes stop : U64} {o} (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : Apart g' := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → Apart res.2.1 := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (refine ⟨fun r is => ?_, fun r is => ?_⟩ <;> simp [*] at is)
  exact all _ run _ rfl

theorem notified_apart {host : event.NodeId} {flow : event.FlowId} {a : Raw} {g g' : image.FlowGeneratorState} {t}
    (run : scalar.stage.notify host flow a g = ok (.Ok t, g')) : Apart g' := by
  have all : Sizes.Holds (scalar.stage.notify host flow a g) fun res => ∀ t, res.1 = .Ok t → Apart res.2 := by
    unfold scalar.stage.notify
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (refine ⟨fun r is => ?_, fun r is => ?_⟩ <;> simp [*] at is)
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

theorem fixed_apart {g g' : image.FlowGeneratorState} (same : fixedOf g' = fixedOf g) (none' : Apart g) : Apart g' := by
  refine ⟨fun r is => ?_, fun q is => ?_⟩ <;>
    (have eq := congrArg Prod.snd same
     simp only [fixedOf, is] at eq
     cases kind : g.kind <;> rw [kind] at eq <;> try cases eq)
  exacts [none'.1 _ kind, none'.2 _ kind]

/-! ## The steps of any pair -/

section
variable {net : image.SimulationImage} {flow : event.FlowId} {pfc pfc' : Option image.HostPfcState} {position : Usize}
  {sel : Option roce_selective.HostSelectiveRoceState} {active : Prop} {g g' : image.FlowGeneratorState} {a : Raw}

/-- A step of a pair that is no Go-back-N pair and no HPCC pair. -/
theorem Touches.other (touch : Touches pfc pfc' position fun _ _ _ _ => True)
    (other : ∀ r, g.kind = .Roce r → Good g r → ¬Bare sel g.flow) (hpcc : ∀ q, g.kind ≠ .Hpcc q) :
    Touches pfc pfc' position (Agrees net sel active g g') := fun l' is => by
  obtain ⟨l, was, sets, cls, now, edit, _⟩ := touch l' is
  exact ⟨l, was, sets, cls, now, edit, fun r _ _ kind good bare _ _ => absurd bare (other r kind good), fun q _ _ kind => absurd kind (hpcc q)⟩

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
theorem timeout_touches {new : Renewal} (own : g.flow = flow) (window : ∀ q, g.kind = .Hpcc q → Holding g q)
    (step : anyQp net flow pfc sel position g a (some new)) :
    Touches pfc new.pfc position (Agrees net sel active g new.generator) := by
  rcases step with ⟨_, step⟩ | ⟨r, s, back, kind, found, _, cls, res, _, _, _, _, free, _⟩ | step |
    ⟨q, kind, _, _, _, _, _, _, rfl⟩
  · by_cases plain : ∃ r, g.kind = .Roce r ∧ Good g r
    · obtain ⟨r, kind, good⟩ := plain
      exact expired_link own step kind good
    · have ⟨_, kind0, _⟩ := step
      obtain ⟨_, _, _, cls, _, _, _, _, _, parked, record, _, _, _, finish, free, _⟩ := step
      refine .other ?_ (fun r kind good _ => plain ⟨r, kind, good⟩) fun q is => nomatch kind0.symm.trans is
      refine released_touches (cls := cls) ?_ free
      rcases finish_frees finish with rfl | rfl
      · exact .inl rfl
      · split <;> simp
  · refine .other (released_touches (by split <;> simp) free) (fun r _ _ bare => ?_) fun q is => nomatch kind.symm.trans is
    obtain ⟨back', borrow⟩ := bare
    rw [own] at borrow
    have := same (found.symm.trans borrow)
    simp at this
  · have ⟨q, kind, _⟩ := step
    exact hpcc_expired_link own kind (window q kind) step
  · exact .other (.rests _ _) (fun r is => absurd (kind.symm.trans is) (by simp)) fun q is => nomatch kind.symm.trans is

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
    (own : g.flow = flow) (sound : ∀ r, g.kind = .Roce r → Bare sel g.flow → Good g r) (window : ∀ q, g.kind = .Hpcc q → Holding g q)
    (counts : Counted sel g)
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
    exact hpcc_ticked_link runs own kind (window q kind) ran
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, ran, eq⟩ := bound run
    cases same eq
    obtain rfl := swift_leaves _ ran
    exact .other (.rests _ _) (fun r is => absurd (kind.symm.trans is) (by simp)) fun q is => hpcc ⟨q, is⟩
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
    · refine .other ?_ (fun r kind _ bare => plain ⟨r, kind, bare⟩) fun q is => hpcc ⟨q, is⟩
      obtain ⟨_, _, _, _, _, _, _, ⟨_, gate, _⟩ | ⟨gate, _⟩⟩ := PairTick.go_back_n_ticked ran
      all_goals
        intro l' is
        obtain ⟨l, was, same', edit⟩ := gate_edits gate l' is
        rcases edit with ⟨still, _⟩ | ⟨cls, _, edit⟩
        · exact ⟨l, was, by rw [same'], 0#u8, id, by rw [still]; exact .refl _ _ _, trivial⟩
        · exact ⟨l, was, by rw [same'], cls, _, edit, trivial⟩
  | some s =>
    rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at run
    refine .other (selective_touches _ run _ rfl) (fun r _ _ bare => ?_) fun q is => hpcc ⟨q, is⟩
    obtain ⟨back, borrow⟩ := bare
    rw [own] at borrow
    cases found_same which borrow

end

/-! ## The releases -/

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

end DispatchProof.OnSpec
