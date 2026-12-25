import Proof.Round.Turn
import Proof.Round.Telemetry

/-! # The state that the workers together have in a run with HPCC

In a run with HPCC the serial engine has the telemetry record of a packet at the next LP before the packet arrives there. So within a round the
workers together are not its state `g`, but the state `k` without the records on their way (`LocalProof.Ahead`). `Behind` says which records these are:
those of the messages that are sent and not merged yet. The two states have the same queues, transmissions, packets, image and results (`Alike`), so what
`Settled`, `Passes` and `Whole` say of one state holds for the other. In a run without HPCC the two states are the same one. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)

variable {m : Mark} {HPCC F : Bool} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {V V' : Way} {g k g' k' : State} {es : List Event}
  {flight fs rest : List Mail} {x y : Node → Seat} {n : Node} {horizon : Nat}

/-! ## Two states that differ in telemetry records only -/

/-- **The states have the same queues, transmissions, packets and results.** Only their telemetry records may differ. -/
structure Alike (g k : State) : Prop where
  image : k.image = g.image
  packets : packets k = packets g
  spray : k.spray = g.spray
  timers : k.superseded_timers = g.superseded_timers
  ledger : Completion.ledger k = Completion.ledger g
  lines : ∀ n, lines k n = lines g n
  serves : ∀ n q, serves k n q = serves g n q

theorem Alike.refl (g : State) : Alike g g := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem _root_.LocalProof.Ahead.host (A : Ahead V g k) (i : Nat) :
    (HostArm.states k.hosts)[i]? = ((HostArm.states g.hosts)[i]?).map fun s => { s with pfc := thinLink (V.host i) s.pfc } := by
  rw [A.hosts.rows, List.getElem?_mapIdx]

theorem _root_.LocalProof.Ahead.lines (A : Ahead V g k) (n : Node) : lines k n = lines g n := by
  unfold RoundProof.lines
  cases n.kind with
  | Host => simp only [A.host]; cases (HostArm.states g.hosts)[(home n).val]? <;> rfl
  | Switch =>
    dsimp only
    cases here : vec g.switch_states (home n).val with
    | none =>
      have : vec k.switch_states (home n).val = none := List.getElem?_eq_none (by rw [A.switches.size]; exact List.getElem?_eq_none_iff.mp here)
      rw [this]
    | some s =>
      obtain ⟨u, there, Q⟩ := A.switches.at' here
      rw [show vec k.switch_states (home n).val = _ from there]
      simp only [Option.elim_some, Q.rows]
      rw [List.mapIdx_eq_zipIdx_map, List.flatMap_map]
      conv_rhs => rw [← List.zipIdx_map_fst 0 s.queues.val, List.flatMap_map]

theorem _root_.LocalProof.Ahead.serves (A : Ahead V g k) (n : Node) (q : Nat) : serves k n q = serves g n q := by
  unfold RoundProof.serves
  cases n.kind with
  | Host => simp only [A.host]; cases (HostArm.states g.hosts)[(home n).val]? <;> rfl
  | Switch =>
    dsimp only
    cases here : vec g.switch_states (home n).val with
    | none =>
      have : vec k.switch_states (home n).val = none := List.getElem?_eq_none (by rw [A.switches.size]; exact List.getElem?_eq_none_iff.mp here)
      rw [this]
    | some s =>
      obtain ⟨u, there, Q⟩ := A.switches.at' here
      rw [show vec k.switch_states (home n).val = _ from there]
      simp only [Option.elim_some, Q.rows]
      rw [List.mapIdx_eq_zipIdx_map, List.countP_map]
      conv_rhs => rw [← List.zipIdx_map_fst 0 s.queues.val, List.countP_map]
      rfl

/-- **The state without the records on their way** has the same queues, transmissions, packets and results. -/
theorem _root_.LocalProof.Ahead.alike (A : Ahead V g k) : Alike g k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, A.lines, A.serves⟩ <;> rw [A.rest] <;> rfl

theorem Alike.untimed (A : Alike g k) : Alike (untimed g) (untimed k) := ⟨A.image, A.packets, A.spray, rfl, A.ledger, A.lines, A.serves⟩

theorem Alike.place (A : Alike g k) (q : Nat) (t : Place) : At left k es q t ↔ At left g es q t := by
  cases t with
  | line i => simp only [At, A.image, A.lines]
  | way => exact Iff.rfl
  | left => exact Iff.rfl

/-- What holds in one state between two events holds in the other. -/
theorem Alike.settled (A : Alike g k) (S : Settled left g es) : Settled left k es where
  order := S.order
  known := by rw [A.image]; exact S.known
  clean := by rw [A.timers]; exact S.clean
  every q x := by simp only [A.packets, A.place]; exact S.every q x
  one q s t := by simp only [A.place]; exact S.one q s t
  stored q s := by simp only [A.packets, A.place]; exact S.stored q s
  counted q x := by simp only [A.packets, A.serves, A.image]; exact S.counted q x
  rests := by simp only [A.image, A.lines, A.serves]; exact S.rests
  quiet := by simp only [A.image, A.serves]; exact S.quiet

/-- A step between the other two states. -/
def Step.on (s : Step) (k k' : State) : Step := { s with before := k, called := k' }

/-- What a step of the serial engine says about its event holds for the step between the other two states. -/
theorem Alike.passes {s : Step} (A : Alike s.before k) (B : Alike s.called k') (P : Passes F left n s) : Passes F left n (s.on k k') where
  wakes := P.wakes
  frees q := by simp only [Step.on, A.serves, B.serves]; exact P.frees q
  ends := by simp only [Step.on, B.serves]; exact P.ends
  starts q := by simp only [Step.on, A.serves, B.serves, B.packets]; exact P.starts q
  alone := by simp only [Step.on, A.serves, A.lines, B.serves, A.image]; exact P.alone
  timers := by simp only [Step.on, Step.timers, B.timers]; exact P.timers
  crosses := by simp only [Step.on, B.serves, B.spray]; exact P.crosses

/-- A worker has the same packets, events and results. Its telemetry records may differ. -/
structure Rested (a b : Seat) : Prop where
  events : b.events = a.events
  packets : packets b.state = packets a.state
  timers : b.state.superseded_timers = a.state.superseded_timers
  ledger : Completion.ledger b.state = Completion.ledger a.state
  seated : seats a.state.hosts 0 ≠ none → seats b.state.hosts 0 ≠ none
  form : swifted b.state = swifted a.state
  image : b.state.image = a.state.image
  spray : b.state.spray = a.state.spray

theorem Rested.refl (a : Seat) : Rested a a := ⟨rfl, rfl, rfl, rfl, id, rfl, rfl, rfl⟩
theorem Rested.trans {a b c : Seat} (one : Rested a b) (two : Rested b c) : Rested a c :=
  ⟨two.events.trans one.events, two.packets.trans one.packets, two.timers.trans one.timers, two.ledger.trans one.ledger, fun h => two.seated (one.seated h),
    two.form.trans one.form, two.image.trans one.image, two.spray.trans one.spray⟩

/-- **If all workers together are one state, they are also the other one**, as soon as each has its part of it. -/
theorem Whole.alike (W : Whole m left pin o k es flight x) (A : Alike g k) (same : ∀ n ∈ g.image.nodes.val, Rested (x n) (y n))
    (part : ∀ n ∈ g.image.nodes.val, Part n g (y n).state) : Whole m left pin o g es flight y := by
  have inside : ∀ {n}, n ∈ g.image.nodes.val → n ∈ k.image.nodes.val := fun h => A.image ▸ h
  refine ⟨part, fun n mem host => (same n mem).seated (W.seated n (inside mem) host), fun n mem => (same n mem).timers ▸ W.clean n (inside mem), fun n mem => (same n mem).events.trans (W.events n (inside mem)),
    fun n mem q => ?_, fun n mem q idle => ?_, fun n mem e => ?_, fun n mem q is => ?_, ⟨W.flies.1, fun f mem => ?_⟩, ?_⟩
  · rw [(same n mem).packets, W.counts n (inside mem), A.serves]
  · unfold Idle at idle
    rw [(same n mem).packets] at idle
    obtain ⟨t, is, at'⟩ := W.reason n (inside mem) q idle
    exact ⟨t, (A.place q t).mp is, at'⟩
  · rw [(same n mem).events, (same n mem).packets]; exact W.brought n (inside mem) e
  · have := W.pins n (inside mem) q is
    rwa [A.packets, A.spray, ← (same n mem).packets] at this
  · have := W.flies.2 f mem
    unfold Exact at this
    rwa [A.packets, A.spray] at this
  · obtain ⟨all, all', one, two, three, four⟩ := W.books
    rw [A.image] at three
    exact ⟨all, all', one.frame rfl A.ledger.symm, two, three, fun n mem => (four n (inside mem)).frame rfl (same n mem).ledger⟩

/-! ## The records on their way -/

/-- **The state `k` that the workers together have**, while the serial engine has `g`. In a run with HPCC it is `g` without the records on their way, `V`, and
    these are the records of the messages `flight`. Else no message has a record, and `k` is `g`. -/
def Behind (HPCC : Bool) (V : Way) (g : State) (flight : List Mail) (k : State) : Prop :=
  if HPCC then Ahead V g k ∧ Manifest g.image V (flight.filterMap Mail.record) ∧ ∀ f ∈ flight, f.Addressed else k = g ∧ ∀ f ∈ flight, f.record = none

theorem Behind.alike (B : Behind HPCC V g flight k) : Alike g k := by
  cases HPCC with
  | true => exact B.1.alike
  | false => rw [B.1]; exact .refl g

theorem Behind.untimed (B : Behind HPCC V g flight k) : Behind HPCC V (untimed g) flight (untimed k) := by
  cases HPCC with
  | true => exact ⟨⟨B.1.hosts, B.1.switches, by unfold RoundProof.untimed; conv_lhs => rw [B.1.rest]⟩, B.2⟩
  | false => exact ⟨by rw [B.1], B.2⟩

theorem Behind.perm (B : Behind HPCC V g fs k) (same : fs.Perm rest) : Behind HPCC V g rest k := by
  cases HPCC with
  | true => exact ⟨B.1, B.2.1.perm (same.filterMap _), fun f mem => B.2.2 f (same.mem_iff.mpr mem)⟩
  | false => exact ⟨B.1, fun f mem => B.2 f (same.mem_iff.mpr mem)⟩

/-- Between two rounds nothing is on its way. -/
def Clear (HPCC : Bool) (g : State) : Prop := HPCC = true → ∃ V, Ahead V g g

/-- **Without a message on its way both states are the serial one**, so a round can start. -/
theorem Clear.behind (C : Clear HPCC g) : ∃ V, Behind HPCC V g [] g ∧ ∀ horizon es, Ferried horizon g.image V es := by
  cases HPCC with
  | true =>
    obtain ⟨V, A⟩ := C rfl
    exact ⟨V.still, ⟨A.still, .nil (fun _ _ => rfl) fun _ _ _ => rfl, fun _ no => absurd no List.not_mem_nil⟩, fun _ _ => .still⟩
  | false => exact ⟨⟨fun _ _ => none, fun _ => ⟨fun _ _ => none, []⟩⟩, ⟨rfl, fun _ no => absurd no List.not_mem_nil⟩, fun _ _ => ⟨nofun, nofun⟩⟩

theorem Behind.clear (B : Behind HPCC V g flight k) : Clear HPCC g := fun on => by subst on; exact ⟨_, B.1.still⟩

/-- **The end of the merges.** If no message is on its way any more, all workers together are the serial state. -/
theorem Behind.over (B : Behind HPCC V g [] k) (W : Whole m left pin o k es flight x) : Whole m left pin o g es flight x := by
  cases HPCC with
  | true => exact W.alike B.1.alike (fun _ _ => .refl _) fun n mem => B.2.1.over B.1 (W.part n (B.1.alike.image ▸ mem))
  | false => rw [← B.1]; exact W

/-! ## The merge of the records -/

/-- **The installation of a record** changes only telemetry. -/
theorem installed {l l' : State} {packet : Packet} {rec : hpcc.HpccPacketInt} (mine : l.local_node = some n) (run : scalar.TransitionState.install_hpcc_int_at l n packet rec = ok (.Ok (), l')) (es : List Event) :
    Rested ⟨l, es⟩ ⟨l', es⟩ := by
  unfold scalar.TransitionState.install_hpcc_int_at at run
  obtain ⟨slot, place, run⟩ := bound run
  unfold scalar.TransitionState.local_state_slot at place
  rw [mine, local_slot_self] at place
  cases same place
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases kind : n.kind <;> simp only [kind] at run
  · obtain ⟨⟨u, back⟩, enter, run⟩ := bound run
    cases u with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run
    | some pair =>
    obtain ⟨s, j⟩ := pair
    have E := HostArm.entered enter
    obtain ⟨⟨u, back'⟩, _, run⟩ := bound run
    cases u with
    | none => cases same run
    | some state =>
    obtain ⟨⟨b, v⟩, _, run⟩ := bound run
    cases b with
    | false => cases same run
    | true =>
    cases same run
    refine ⟨rfl, rfl, rfl, rfl, fun _ => ?_, ?_, rfl, rfl⟩
    · dsimp only
      rw [seat_stored E]; exact fun no => by cases no
    · rw [swifted_tables, swifted_tables]; dsimp only
      rw [show HostArm.swiftTables _ = _ from congrArg Prod.snd (E.formed _ _)]; rfl
  · obtain ⟨way, _, run⟩ := bound run
    cases way with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok way =>
    simp only [bind_ok] at run
    obtain ⟨⟨s, back⟩, _, run⟩ := bound run
    obtain ⟨q, _, run⟩ := bound run
    split at run
    · cases same run
    obtain ⟨⟨u, back'⟩, _, run⟩ := bound run
    obtain ⟨⟨u', back''⟩, _, run⟩ := bound run
    cases u' with
    | none => cases same run
    | some state =>
    obtain ⟨⟨b, v⟩, _, run⟩ := bound run
    cases b with
    | false => cases same run
    | true => cases same run; exact ⟨rfl, rfl, rfl, rfl, id, rfl, rfl, rfl⟩

open Classical in
/-- **A worker installs the records of the messages `fs` for its LP `n`.** Then all workers together are the serial state without the records of the other
    messages. The packets and the events of `fs` are still to come (`Joins`). -/
theorem Behind.notes {y : Seat} (B : Behind HPCC V g (fs ++ rest) k) (W : Whole m left pin o k es flight x) (plain : HPCC = true → g.image.spray = none) (member : n ∈ g.image.nodes.val)
    (apart : ∀ t ∈ g.image.nodes.val, t ≠ n → Apart n t) (own : ∀ f ∈ fs, f.event.target = n.id) (merge : Merge m fs (x n) y) :
    ∃ V' k' a, Behind HPCC V' g rest k' ∧ Rested (x n) a ∧ Whole m left pin o k' es flight (Function.update x n a) ∧ Joins m fs a y := by
  obtain ⟨rs, l, perm, noted, joins⟩ := merge
  cases HPCC with
  | false =>
    have none' : ∀ f ∈ fs, f.record = none := fun f mem => B.2 f (List.mem_append_left _ mem)
    rw [no_records none', List.perm_nil] at perm
    subst perm
    cases noted
    exact ⟨V, k, x n, ⟨B.1, fun f mem => B.2 f (List.mem_append_right _ mem)⟩, .refl _, by rw [Function.update_eq_self]; exact W, joins⟩
  | true =>
    obtain ⟨A, M, own'⟩ := B
    have plain := plain rfl
    have mine : ∀ r ∈ rs, ∀ t ∈ g.image.nodes.val, t.id = r.target → t = n := fun r mem t inside is => by
      obtain ⟨f, mem, eq⟩ := List.mem_filterMap.mp (perm.mem_iff.mp mem)
      rw [own' f (List.mem_append_left _ mem) r eq, own f mem] at is
      by_contra ne
      exact (apart t inside ne).1 is.symm
    rw [List.filterMap_append] at M
    replace M := M.perm (perm.symm.append_right _)
    suffices main : ∀ {l₀ V k x}, Noted rs l₀ l → (x n).state = l₀ → Ahead V g k → Manifest g.image V (rs ++ rest.filterMap Mail.record) → Whole m left pin o k es flight x →
        ∃ V' k', Ahead V' g k' ∧ Manifest g.image V' (rest.filterMap Mail.record) ∧ Rested (x n) ⟨l, (x n).events⟩ ∧ Whole m left pin o k' es flight (Function.update x n ⟨l, (x n).events⟩) by
      obtain ⟨V', k', A', M', same', W'⟩ := main noted rfl A M W
      exact ⟨V', k', _, ⟨A', M', fun f mem => own' f (List.mem_append_right _ mem)⟩, same', W', joins⟩
    clear perm joins noted own' M W A
    intro l₀ V k x noted is A M W
    induction noted generalizing V k x with
    | nil l => subst is; exact ⟨V, k, A, M, .refl _, by rw [show (⟨(x n).state, (x n).events⟩ : Seat) = x n from rfl, Function.update_eq_self]; exact W⟩
    | @cons r rs l₀ l₁ l one _ ih =>
      subst is
      have here := W.part n (A.alike.image ▸ member)
      have run : scalar.TransitionState.install_hpcc_int_at (x n).state n r.packet r.record = ok (.Ok (), l₁) := by
        unfold scalar.TransitionState.install_hpcc_int at one
        rw [here.mine] at one
        simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] using one
      obtain ⟨V₁, k₁, A₁, P₁, M₁, others⟩ := here.receives A M plain (.refl _) (mine r List.mem_cons_self) run
      have rested := installed here.mine run (x n).events
      have W₁ : Whole m left pin o k₁ es flight (Function.update x n ⟨l₁, (x n).events⟩) := by
        have both : Alike k₁ k := by
          have a := A.alike; have b := A₁.alike
          exact ⟨a.image.trans b.image.symm, a.packets.trans b.packets.symm, a.spray.trans b.spray.symm, a.timers.trans b.timers.symm, a.ledger.trans b.ledger.symm,
            fun n => (a.lines n).trans (b.lines n).symm, fun n q => (a.serves n q).trans (b.serves n q).symm⟩
        refine W.alike both (fun t mem => ?_) fun t mem => ?_
        · by_cases eq : t = n
          · subst eq; rw [Function.update_self]; exact rested
          · rw [Function.update_of_ne eq]; exact .refl _
        · by_cases eq : t = n
          · subst eq; rw [Function.update_self]; exact P₁
          · rw [Function.update_of_ne eq]
            have mem : t ∈ g.image.nodes.val := A₁.alike.image ▸ mem
            exact others t _ (apart t mem eq) (W.part t (A.alike.image ▸ mem))
      obtain ⟨V₂, k₂, A₂, M₂, same₂, W₂⟩ := ih (fun r mem => mine r (List.mem_cons_of_mem _ mem)) (V := V₁) (k := k₁) (x := Function.update x n ⟨l₁, (x n).events⟩) (by rw [Function.update_self]) A₁ M₁ W₁
      rw [Function.update_self] at same₂ W₂
      rw [Function.update_idem] at W₂
      exact ⟨V₂, k₂, A₂, M₂, rested.trans same₂, W₂⟩

end RoundProof
