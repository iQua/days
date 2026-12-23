import Proof.Dispatch.OnSpec.HostLink
import Proof.Dispatch.OnSpec.SelectiveSteps
import Proof.Dispatch.PairSpares
import Proof.Dispatch.SelectiveData

/-! # The pairs with selective records in a whole run

`Recovers` says what holds of the queue pairs with selective records of a host: each record is in a valid state, the set of a
class holds exactly the pairs of the class that wait for the link, and each receiver is in a valid state. A step of one pair
keeps it (`Recovers.one`), and so do the restarts after a pause frame or a credit return (`Recovers.revived`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveProof (Live Held ReceiverInv CursorLeMin waitsOn)

/-- **The set of a class holds exactly the pairs with a record of the class that are active and wait for the link.** A pair is not active
    while its stage has not started. -/
def HeldSets (net : image.SimulationImage) (active : Nat → Prop) (gens : List image.FlowGeneratorState)
    (sel : Option roce_selective.HostSelectiveRoceState) (link : Option image.HostPfcState) : Prop :=
  ∀ l, link = some l → ∀ (i : Nat) g r s cls, gens[i]? = some g → g.kind = .Roce r → recordFor sel g.flow = some s →
    scalar.image_flow_priority net g.flow = ok (.Ok cls) → ∀ (c : Nat) w,
      l.pause_parked.val[c]? = some w → (i ∈ members w ↔ c = cls.val ∧ active i ∧ Held g r s)

/-- **The pairs with selective records of a host are in a good state.** `gens`, `sel` and `link` are the present senders, records
    and link. `active` says which places belong to no stage that waits. In a run with the telemetry of HPCC the sets of the link
    are left open. -/
structure Recovers (HPCC : Bool) (net : image.SimulationImage) (active : Nat → Prop) (gens : List image.FlowGeneratorState)
    (sel : Option roce_selective.HostSelectiveRoceState) (link : Option image.HostPfcState) : Prop where
  live : ∀ (i : Nat) g r s, gens[i]? = some g → g.kind = .Roce r → recordFor sel g.flow = some s → Live g r s
  order : HPCC = false → ∀ l, link = some l → Ordered8 l.pause_parked
  held : HPCC = false → HeldSets net active gens sel link
  receivers : ∀ state, sel = some state → ∀ p ∈ state.receivers.val, ReceiverInv p

/-! ## The records of a host -/

section
variable {sel sel' : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}

theorem recordFor_found {s : roce_selective.RoceSelectiveSenderState} (is : recordFor sel flow = some s) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (some s, back) := by
  unfold recordFor at is
  split at is
  · rename_i has
    obtain rfl := Option.some.inj is
    exact has.choose_spec
  · cases is

theorem bare_record (bare : Bare sel flow) : recordFor sel flow = none := recordFor_none bare.choose_spec

/-- The search reads only the senders. -/
theorem recordFor_senders {state : roce_selective.HostSelectiveRoceState} (receivers) :
    recordFor (some { state with receivers := receivers }) flow = recordFor (some state) flow := by
  have forth : ∀ {st st' : roce_selective.HostSelectiveRoceState}, st'.senders = st.senders → ∀ {o back},
      scalar.selective.find_sender_mut (some st) flow = ok (o, back) →
        ∃ back', scalar.selective.find_sender_mut (some st') flow = ok (o, back') := by
    intro st st' same' o back run
    unfold scalar.selective.find_sender_mut at run ⊢
    dsimp only at run ⊢
    rw [same']
    obtain ⟨p, look, run⟩ := bound run
    rw [look, bind_ok]
    cases p with
    | none => cases same run; exact ⟨_, rfl⟩
    | some p =>
      obtain ⟨⟨_, _⟩, take, run⟩ := bound run
      cases same run
      dsimp only
      rw [take, bind_ok]
      exact ⟨_, rfl⟩
  cases one : recordFor (some state) flow with
  | some s =>
    obtain ⟨_, look⟩ := recordFor_found one
    obtain ⟨_, look⟩ := forth (st := state) (st' := { state with receivers := receivers }) rfl look
    exact recordFor_some look
  | none =>
    cases two : recordFor (some { state with receivers := receivers }) flow with
    | none => rfl
    | some s =>
      obtain ⟨_, look⟩ := recordFor_found two
      obtain ⟨_, look⟩ := forth (st := { state with receivers := receivers }) (st' := state) rfl look
      rw [recordFor_some look] at one; cases one

/-- To write a record back changes no receiver. -/
theorem lent_receivers {o : Option roce_selective.RoceSelectiveSenderState} {back} (run : scalar.selective.find_sender_mut sel flow = ok (o, back))
    {o'} {state' : roce_selective.HostSelectiveRoceState} (is : back o' = some state') : ∃ state, sel = some state ∧ state'.receivers = state.receivers := by
  unfold scalar.selective.find_sender_mut at run
  cases sel with
  | none => cases same run; cases is
  | some state =>
  refine ⟨state, rfl, ?_⟩
  obtain ⟨p, look, run⟩ := bound run
  cases p with
  | none => cases same run; cases is; rfl
  | some p =>
    obtain ⟨⟨_, _⟩, take, run⟩ := bound run
    cases same run
    cases o' <;> (cases is; rfl)

/-- A sender with the fixed part of a queue pair is this pair. -/
theorem fixed_pair {g g' : image.FlowGeneratorState} (same : fixedOf g' = fixedOf g) {r' : image.RoceGenerator} (kind' : g'.kind = .Roce r') :
    g'.flow = g.flow ∧ ∃ r, g.kind = .Roce r := by
  refine ⟨congrArg Prod.fst same, ?_⟩
  have eq := congrArg Prod.snd same
  simp only [fixedOf, kind'] at eq
  cases kind : g.kind <;> rw [kind] at eq <;> first | exact ⟨_, rfl⟩ | cases eq

end

/-! ## The steps that leave the pairs alone -/

/-- The step changes nothing of a queue pair that its record or the link reads. -/
def Carry (g g' : image.FlowGeneratorState) : Prop := ∀ r', g'.kind = .Roce r' →
  ∃ r, g.kind = .Roce r ∧ g'.flow = g.flow ∧ ∀ s, (Live g r s → Live g' r' s) ∧ (Held g' r' s ↔ Held g r s)

theorem Carry.none {g g' : image.FlowGeneratorState} (other : Unpaired g') : Carry g g' := fun r is => absurd is (other r)

/-- A feedback packet that the host only counts. -/
theorem Carry.tallied {g : image.FlowGeneratorState} {count : U64} :
    Carry g { g with feedback := { g.feedback with arrivals := count } } := fun r is =>
  ⟨r, is, rfl, fun _ => ⟨fun l => ⟨⟨SelectiveProof.facts_iff.mpr { l.valid.inv.facts with }, l.valid.cursor, l.valid.parked⟩, l.ready⟩, Iff.rfl⟩⟩

section
variable {HPCC : Bool} {net : image.SimulationImage} {active : Nat → Prop} {gens gens' : List image.FlowGeneratorState}
  {sel sel' : Option roce_selective.HostSelectiveRoceState} {link link' : Option image.HostPfcState}

/-- What `Carry` says of the pair at one place. -/
theorem carried_back (path : Path Carry gens gens') {i : Nat} {g' : image.FlowGeneratorState} {r' : image.RoceGenerator} (at' : gens'[i]? = some g')
    (kind' : g'.kind = .Roce r') : ∃ g r, gens[i]? = some g ∧ g.kind = .Roce r ∧ g'.flow = g.flow ∧
      ∀ s, (Live g r s → Live g' r' s) ∧ (Held g' r' s ↔ Held g r s) := by
  have one : ∀ {g g'}, Relation.ReflTransGen Carry g g' → Carry g g' := fun path => by
    induction path with
    | refl => exact fun r is => ⟨r, is, rfl, fun _ => ⟨id, Iff.rfl⟩⟩
    | tail _ last ih =>
      intro r is
      obtain ⟨r1, is1, flow1, all1⟩ := last r is
      obtain ⟨r2, is2, flow2, all2⟩ := ih r1 is1
      exact ⟨r2, is2, flow1.trans flow2, fun s => ⟨(all1 s).1 ∘ (all2 s).1, (all1 s).2.trans (all2 s).2⟩⟩
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have size : gens.length = gens'.length := List.Forall₂.length_eq path
  have step := (List.forall₂_iff_get.mp path).2 i (size ▸ inside) inside
  simp only [List.get_eq_getElem, eq] at step
  obtain ⟨r, kind, rest⟩ := one step r' kind'
  exact ⟨_, r, List.getElem?_eq_getElem (size ▸ inside), kind, rest⟩

theorem HeldSets.carry (old : HeldSets net active gens sel link) (path : Path Carry gens gens') (records : ∀ flow, recordFor sel' flow = recordFor sel flow)
    (sets : ∀ l', link' = some l' → ∃ l, link = some l ∧ l'.pause_parked = l.pause_parked) : HeldSets net active gens' sel' link' := by
  intro l' is i g' r' s cls at' kind' look class' c w there
  obtain ⟨g, r, at1, kind, flow, all⟩ := carried_back path at' kind'
  obtain ⟨l, was, same'⟩ := sets l' is
  rw [(all s).2]
  exact old l was i g r s cls at1 kind (by rw [← flow, ← records]; exact look) (flow ▸ class') c w (same' ▸ there)

theorem Recovers.carry (old : Recovers HPCC net active gens sel link) (path : Path Carry gens gens')
    (records : ∀ flow, recordFor sel' flow = recordFor sel flow)
    (receivers : ∀ state, sel' = some state → ∀ p ∈ state.receivers.val, ReceiverInv p)
    (sets : HPCC = false → ∀ l', link' = some l' → ∃ l, link = some l ∧ l'.pause_parked = l.pause_parked) :
    Recovers HPCC net active gens' sel' link' := by
  refine ⟨fun i g' r' s at' kind' look => ?_, fun off l' is => ?_, fun off => (old.held off).carry path records (sets off), receivers⟩
  · obtain ⟨g, r, at1, kind, flow, all⟩ := carried_back path at' kind'
    exact (all s).1 (old.live i g r s at1 kind (by rw [← flow, ← records]; exact look))
  · obtain ⟨l, was, same'⟩ := sets off l' is
    rw [same']; exact old.order off l was

/-! ## A step of one pair -/

theorem Moves.touches {cls : U8} {position : Usize} {now : Prop → Prop} (moves : Moves link link' cls position now) :
    Touches link link' position fun _ _ _ _ => True := by
  intro l' is
  rcases moves with ⟨_, rfl⟩ | ⟨l, sets, was, rfl, edit⟩
  · cases is
  · cases is; exact ⟨l, was, rfl, cls, now, edit, trivial⟩

/-- **A step of the sender at `position`.** If it leaves a pair with a record, it found one, and the pair is in its set
    afterwards exactly if it waits. -/
theorem Recovers.one (old : Recovers HPCC net active gens sel link) {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : gens[position.val]? = some g) (single : ∀ (i j : Nat) g g', gens[i]? = some g → gens[j]? = some g' → g.flow = g'.flow → i = j)
    (others : ∀ flow, flow ≠ g.flow → recordFor sel' flow = recordFor sel flow)
    (receivers : ∀ state, sel' = some state → ∀ p ∈ state.receivers.val, ReceiverInv p)
    (touch : HPCC = false → Touches link link' position fun _ _ _ _ => True)
    (step : ∀ r' s', g'.kind = .Roce r' → recordFor sel' g'.flow = some s' → Live g' r' s' ∧
      (HPCC = false → ∀ cls, scalar.image_flow_priority net g'.flow = ok (.Ok cls) → ∃ r s now, g.kind = .Roce r ∧ g'.flow = g.flow ∧
        recordFor sel g.flow = some s ∧ Moves link link' cls position now ∧
        (now (active position.val ∧ Held g r s) ↔ active position.val ∧ Held g' r' s'))) :
    Recovers HPCC net active (gens.set position.val g') sel' link' := by
  have back : ∀ {i : Nat} {g1}, i ≠ position.val → (gens.set position.val g')[i]? = some g1 → gens[i]? = some g1 ∧
      recordFor sel' g1.flow = recordFor sel g1.flow := fun {i g1} away is => by
    rw [List.getElem?_set_ne (Ne.symm away)] at is
    exact ⟨is, others _ fun eq => away (single _ _ _ _ is at' eq)⟩
  have here : ∀ {g1}, (gens.set position.val g')[position.val]? = some g1 → g1 = g' := fun is => by
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at is
    exact (Option.some.inj is).symm
  refine ⟨fun i g1 r1 s1 at1 kind1 look => ?_, fun off l' is => ?_, fun off l' is i g1 r1 s1 cls at1 kind1 look class' c w' there => ?_, receivers⟩
  · by_cases mine : i = position.val
    · subst mine; obtain rfl := here at1
      exact (step r1 s1 kind1 look).1
    · obtain ⟨was, same'⟩ := back mine at1
      exact old.live i g1 r1 s1 was kind1 (same' ▸ look)
  · obtain ⟨l, was, _, _, _, edit, _⟩ := touch off l' is
    exact (edit (old.order off l was)).1
  · by_cases mine : i = position.val
    · subst mine; obtain rfl := here at1
      obtain ⟨r, s, now, kind, flow, was, moves, agree⟩ := (step r1 s1 kind1 look).2 off cls class'
      rcases moves with ⟨_, rfl⟩ | ⟨l, sets, was', rfl, edit⟩
      · cases is
      cases is
      obtain ⟨w, at2, rel⟩ := (edit (old.order off l was')).2 c w' there
      refine (rel _).trans ?_
      have before := old.held off l was' position.val g r s cls at' kind was (flow ▸ class') c w at2
      by_cases own : c = cls.val
      · rw [ite_eq_left ⟨own, rfl⟩, show (position.val ∈ members w) = _ from propext before]
        simp only [own, true_and]
        exact agree
      · rw [ite_eq_right (fun h => own h.1), before]
        simp [own]
    · obtain ⟨was, same'⟩ := back mine at1
      obtain ⟨l, was', _, cls', now, edit, _⟩ := touch off l' is
      obtain ⟨w, at2, rel⟩ := (edit (old.order off l was')).2 c w' there
      refine (rel i).trans ?_
      rw [ite_eq_right (fun h => mine h.2)]
      exact old.held off l was' i g1 r1 s1 cls was kind1 (same' ▸ look) class' c w at2

/-! ## The pairs that start again -/

/-- A pair that starts again does not wait. -/
theorem restarted_held {stop : U64} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {a : Raw} {o} (spec : SelectiveRestartedOnSpec stop g r s a o g' r') : ¬Held g' r' s := by
  obtain ⟨_, _, reacted, _⟩ := spec 0
  rw [reacted.held]
  rintro ⟨_, waits⟩
  exact SelectiveProof.restart_never _ _ _ _ _ (SelectiveProof.settle_waits waits)

variable {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C} {a : Raw} {stop : U64}

/-- A pair with a record keeps a valid state. If it is listed, it does not wait afterwards. If not, it stays the same. -/
theorem revived_record {ps : List Usize} {m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps gens m ts) (counted : ∀ g ∈ gens, Counted sel g) {j : Nat} {g : image.FlowGeneratorState}
    (at' : gens[j]? = some g) : ∃ g', m[j]? = some g' ∧ fixedOf g' = fixedOf g ∧ ∀ r s, g.kind = .Roce r → recordFor sel g.flow = some s →
      Live g r s → ∃ r', g'.kind = .Roce r' ∧ Live g' r' s ∧ (Held g' r' s ↔ Held g r s ∧ j ∉ ps.map UScalar.val) := by
  induction all generalizing g with
  | done => exact ⟨g, at', rfl, fun r s kind _ live => ⟨r, kind, live, (and_iff_left List.not_mem_nil).symm⟩⟩
  | @more p ps l m h o h' ts there one rest ih =>
    obtain ⟨_, _, step⟩ := one
    have kept := (restarted_one (counted h (List.mem_of_getElem? there)) step).1
    have counted' : ∀ x ∈ l.set p.val h', Counted sel x := fun x mem => by
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      exacts [counted x mem, kept.counted]
    by_cases here : p.val = j
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      obtain ⟨g2, at2, fixed2, rest'⟩ := ih counted' (List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1)
      refine ⟨g2, at2, fixed2.trans kept.fixed, fun r s kind look live => ?_⟩
      obtain ⟨_, found⟩ := recordFor_found look
      obtain ⟨r1, spec, kind1, live1⟩ := live.restarts kind found step
      have flow1 : h'.flow = g.flow := congrArg Prod.fst kept.fixed
      obtain ⟨r2, kind2, live2, held⟩ := rest' r1 s kind1 (flow1 ▸ look) live1
      exact ⟨r2, kind2, live2, ⟨fun h => absurd (held.mp h).1 (restarted_held spec), fun h => absurd List.mem_cons_self h.2⟩⟩
    · obtain ⟨g2, at2, fixed2, rest'⟩ := ih counted' (by rw [List.getElem?_set_ne here]; exact at')
      refine ⟨g2, at2, fixed2, fun r s kind look live => ?_⟩
      obtain ⟨r2, kind2, live2, held⟩ := rest' r s kind look live
      refine ⟨r2, kind2, live2, held.trans ?_⟩
      rw [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun h => ⟨h.1, Ne.symm here, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- **The listed pairs start again and leave their sets.** `moves` is about a pair that is in one set at most. -/
theorem Recovers.revived (old : Recovers HPCC net active gens sel link) (counted : ∀ g ∈ gens, Counted sel g) {ps : List Usize}
    {ts : List (event.PayloadId × U64)} (all : Awakens (Calls read a stop sel ctx) ps gens gens' ts)
    (moves : HPCC = false → ∀ l', link' = some l' → ∃ l, link = some l ∧ Ordered8 l'.pause_parked ∧
      ∀ (c : Nat) w', l'.pause_parked.val[c]? = some w' → ∃ w, l.pause_parked.val[c]? = some w ∧
        ∀ j, (∃ c₀, ∀ (c1 : Nat) v, l.pause_parked.val[c1]? = some v → j ∈ members v → c1 = c₀) →
          (j ∈ members w' ↔ j ∈ members w ∧ j ∉ ps.map UScalar.val)) : Recovers HPCC net active gens' sel link' := by
  have back : ∀ {i : Nat} {g' r' s}, gens'[i]? = some g' → g'.kind = .Roce r' → recordFor sel g'.flow = some s → ∃ g r, gens[i]? = some g ∧
      g.kind = .Roce r ∧ g'.flow = g.flow ∧ Live g' r' s ∧ (Held g' r' s ↔ Held g r s ∧ i ∉ ps.map UScalar.val) := by
    intro i g' r' s at' kind' look
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
    have here := List.getElem?_eq_getElem (revived_length all ▸ inside)
    obtain ⟨g1, at1, fixed, rest⟩ := revived_record all counted here
    obtain rfl := Option.some.inj (at1.symm.trans at')
    obtain ⟨flow, r, kind⟩ := fixed_pair fixed kind'
    obtain ⟨r1, kind1, live, held⟩ := rest r s kind (flow ▸ look) (old.live i _ r s here kind (flow ▸ look))
    cases kind1.symm.trans kind'
    exact ⟨_, r, here, kind, flow, live, held⟩
  refine ⟨fun i g' r' s at' kind' look => ?_, fun off l' is => ?_, fun off l' is i g' r' s cls at' kind' look class' c w' there => ?_, old.receivers⟩
  · obtain ⟨_, _, _, _, _, live, _⟩ := back at' kind' look; exact live
  · obtain ⟨_, _, order, _⟩ := moves off l' is; exact order
  · obtain ⟨g, r, at1, kind, flow, _, held⟩ := back at' kind' look
    obtain ⟨l, was, _, sets⟩ := moves off l' is
    obtain ⟨w, at2, rel⟩ := sets c w' there
    have before := old.held off l was i g r s cls at1 kind (flow ▸ look) (flow ▸ class')
    refine (rel i ⟨cls.val, fun c1 v at3 mem => ((before c1 v at3).mp mem).1⟩).trans ?_
    rw [before c w at2, held]
    tauto

end

end DispatchProof.OnSpec
