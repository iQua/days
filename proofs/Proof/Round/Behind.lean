import Proof.Round.Turn
import Proof.Round.Telemetry
import Proof.Round.Carried

/-! # The state that the workers together have within a round

In a run with HPCC the serial engine has the telemetry record of a packet at the next LP before the packet arrives there. So within a round the
workers together are not its state `g`, but the state `k` without the records on their way (`LocalProof.Ahead`). `Behind` says which records these are:
those of the messages that are sent and not merged yet. The two states have the same queues, transmissions, packets, image and results (`Alike`), so what
`Settled`, `Passes` and `Whole` say of one state holds for the other. In a run without HPCC the two states are the same one.

In a run with SACK the same is true of the blocks of an ACK (`LocalProof.Owing`, `Carried`). A run may have both, so `Behind` takes the blocks out first and then the
records. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets saved)

variable {m : Mark} {HPCC F : Bool} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {V V' : Way} {g k g' k' : State} {es : List Event}
  {flight fs rest : List Mail} {x y : Node → Seat} {n : Node} {horizon : Nat}

/-! ## Two states that differ in telemetry records only -/

/-- **The states have the same queues, transmissions, packets and results.** Only their telemetry records may differ. -/
structure Alike (g k : State) : Prop where
  image : k.image = g.image
  packets : packets k = packets g
  saves : ∀ q, saved k.packets q = saved g.packets q
  spray : k.spray = g.spray
  timers : k.superseded_timers = g.superseded_timers
  ledger : Completion.ledger k = Completion.ledger g
  lines : ∀ n, lines k n = lines g n
  serves : ∀ n q, serves k n q = serves g n q

theorem Alike.refl (g : State) : Alike g g := ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem _root_.LocalProof.Ahead.host (A : Ahead V g k) (i : Nat) :
    (HostArm.states k.hosts)[i]? = ((HostArm.states g.hosts)[i]?).map fun s => { s with pfc := thinLink (V.host i) s.pfc } := by
  rw [A.hosts.rows, List.getElem?_mapIdx]

theorem _root_.LocalProof.thin_waits {F : Moving} {q : image.SwitchQueueState} : Completion.waitingPackets { q with pfc := thinControl F q.pfc } = Completion.waitingPackets q := by
  obtain ⟨_, _, _, _, c, _, _, _⟩ := q
  rcases c with _ | c
  · rfl
  · cases c <;> rfl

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
      exact List.flatMap_congr fun a _ => by rw [show Completion.waitingPackets _ = _ from thin_waits (F := V.port (home n).val a.2) (q := a.1)]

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
  refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, A.lines, A.serves⟩ <;> rw [A.rest] <;> rfl

theorem Alike.trans {a b c : State} (one : Alike a b) (two : Alike b c) : Alike a c :=
  ⟨two.image.trans one.image, two.packets.trans one.packets, fun q => (two.saves q).trans (one.saves q), two.spray.trans one.spray, two.timers.trans one.timers, two.ledger.trans one.ledger,
    fun n => (two.lines n).trans (one.lines n), fun n q => (two.serves n q).trans (one.serves n q)⟩
theorem Alike.symm (A : Alike g k) : Alike k g :=
  ⟨A.image.symm, A.packets.symm, fun q => (A.saves q).symm, A.spray.symm, A.timers.symm, A.ledger.symm, fun n => (A.lines n).symm, fun n q => (A.serves n q).symm⟩

theorem _root_.LocalProof.Relinked.high {c c' : Option image.SwitchLinkControl} (R : Relinked c c') : Completion.high c' = Completion.high c := by
  rcases R with rfl | ⟨p, t, rfl, rfl⟩ <;> rfl

/-- **The state with other tables of SACK blocks** has the same queues, transmissions, packets and results. -/
theorem _root_.LocalProof.Rowed.alike (R : Rowed g k) : Alike g k := by
  have host (n : Node) : (∃ (s : image.HostState) (t : ReplyRows), (HostArm.states g.hosts)[(home n).val]? = some s ∧ (HostArm.states k.hosts)[(home n).val]? = some (reblock s t)) ∨
      (HostArm.states g.hosts)[(home n).val]? = none ∧ (HostArm.states k.hosts)[(home n).val]? = none := by
    cases there : (HostArm.states k.hosts)[(home n).val]? with
    | none => exact .inr ⟨List.getElem?_eq_none (R.many ▸ List.getElem?_eq_none_iff.mp there), rfl⟩
    | some s' => obtain ⟨s, t, here, rfl⟩ := R.rows _ _ there; exact .inl ⟨s, t, here, rfl⟩
  have port (n : Node) : (∃ s s' : image.SwitchState, vec g.switch_states (home n).val = some s ∧ vec k.switch_states (home n).val = some s' ∧
      s'.queues.val.map Completion.waitingPackets = s.queues.val.map Completion.waitingPackets ∧ s'.queues.val.map (·.in_service) = s.queues.val.map (·.in_service)) ∨
      vec g.switch_states (home n).val = none ∧ vec k.switch_states (home n).val = none := by
    cases there : vec k.switch_states (home n).val with
    | none => exact .inr ⟨List.getElem?_eq_none (R.size ▸ List.getElem?_eq_none_iff.mp there), rfl⟩
    | some s' =>
      obtain ⟨s, here, _, long, each⟩ := R.ports _ _ there
      refine .inl ⟨s, s', here, rfl, ?_, ?_⟩ <;> refine List.ext_getElem? fun q => ?_ <;> rw [List.getElem?_map, List.getElem?_map]
      all_goals
        cases one : s'.queues.val[q]? with
        | none => rw [show s.queues.val[q]? = none from List.getElem?_eq_none (long ▸ List.getElem?_eq_none_iff.mp one)]
        | some u' =>
          obtain ⟨u, c, two, rfl, same⟩ := each q _ one
          rw [two]
          simp only [Option.map_some, Completion.waitingPackets, same.high]
  refine ⟨(congrArg (·.image) R.rest).trans rfl, (congrArg (fun x : State => packets x) R.rest).trans rfl, fun q => (congrArg (fun x : State => saved x.packets q) R.rest).trans rfl, (congrArg (·.spray) R.rest).trans rfl, (congrArg (·.superseded_timers) R.rest).trans rfl,
    (congrArg (fun x : State => Completion.ledger x) R.rest).trans rfl, fun n => ?_, fun n q => ?_⟩
  · unfold RoundProof.lines
    cases n.kind with
    | Host => rcases host n with ⟨s, t, one, two⟩ | ⟨one, two⟩ <;> simp only [one, two] <;> rfl
    | Switch =>
      rcases port n with ⟨s, s', one, two, same, _⟩ | ⟨one, two⟩ <;> simp only [one, two]
      have by_row (l : List image.SwitchQueueState) : (l.flatMap fun u => (Completion.waitingPackets u).map (·.val)) = (l.map Completion.waitingPackets).flatMap fun ps => ps.map (·.val) := by rw [List.flatMap_map]
      simp only [Option.elim_some, by_row, same]
  · unfold RoundProof.serves
    cases n.kind with
    | Host => rcases host n with ⟨s, t, one, two⟩ | ⟨one, two⟩ <;> simp only [one, two] <;> rfl
    | Switch =>
      rcases port n with ⟨s, s', one, two, _, same⟩ | ⟨one, two⟩ <;> simp only [one, two]
      have by_row (l : List image.SwitchQueueState) : (l.countP fun u => u.in_service.map (·.val) = some q) = (l.map (·.in_service)).countP fun p => p.map (·.val) = some q := by rw [List.countP_map]; rfl
      simp only [Option.elim_some, by_row, same]

theorem Alike.untimed (A : Alike g k) : Alike (untimed g) (untimed k) := ⟨A.image, A.packets, A.saves, A.spray, rfl, A.ledger, A.lines, A.serves⟩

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
  single := by simp only [A.packets, A.saves]; exact S.single

/-- A step between the other two states. -/
def Step.on (s : Step) (k k' : State) : Step := { s with before := k, called := k' }

/-- What a step of the serial engine says about its event holds for the step between the other two states. -/
theorem Alike.passes {s : Step} (A : Alike s.before k) (B : Alike s.called k') (P : Passes F left n s) : Passes F left n (s.on k k') where
  wakes := P.wakes
  frees q := by simp only [Step.on, A.serves, B.serves]; exact P.frees q
  ends := by simp only [Step.on, B.serves]; exact P.ends
  starts q := by simp only [Step.on, A.serves, B.serves, B.packets]; exact P.starts q
  alone := by simpa only [Step.on, MayStamp, A.serves, A.lines, B.serves, A.image, B.packets] using P.alone
  timers := by simp only [Step.on, Step.timers, B.timers]; exact P.timers
  crosses := by simp only [Step.on, B.serves, B.spray]; exact P.crosses
  carries := by simp only [Step.on, B.spray]; exact P.carries
  overlap := by simp only [Step.on, A.image, A.serves]; exact P.overlap
  ordered := by simp only [Step.on, A.image]; exact P.ordered
  later := P.later
  marks := by simp only [Step.on, A.lines, A.packets, B.packets]; exact P.marks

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
    fun n mem q => ?_, fun n mem q idle => ?_, fun n mem e => ?_, fun n mem q is => ?_, ⟨W.flies.1, fun f mem => ?_⟩, ?_, fun n mem q old => ?_, ?_⟩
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
  · rw [(same n mem).spray, ← A.spray] at old
    simpa only [A.image] using W.earlier n (inside mem) q old
  · simpa only [A.image, A.spray] using W.unowned

/-! ## The records on their way -/

/-- **The state `k` that the workers together have**, while the serial engine has `g`. In a run with HPCC it is `g` without the records on their way, `V`, and
    these are the records of the messages `flight`. Else no message has a record, and `k` is `g`. -/
def Reported (HPCC : Bool) (V : Way) (g : State) (flight : List Mail) (k : State) : Prop :=
  if HPCC then Ahead V g k ∧ Manifest g.image V (flight.filterMap Mail.record) ∧ ∀ f ∈ flight, f.Addressed else k = g ∧ ∀ f ∈ flight, f.record = none

theorem Reported.alike (B : Reported HPCC V g flight k) : Alike g k := by
  cases HPCC with
  | true => exact B.1.alike
  | false => rw [B.1]; exact .refl g

theorem Reported.untimed (B : Reported HPCC V g flight k) : Reported HPCC V (untimed g) flight (untimed k) := by
  cases HPCC with
  | true => exact ⟨⟨B.1.hosts, B.1.switches, by unfold RoundProof.untimed; conv_lhs => rw [B.1.rest]⟩, B.2⟩
  | false => exact ⟨by rw [B.1], B.2⟩

theorem Reported.perm (B : Reported HPCC V g fs k) (same : fs.Perm rest) : Reported HPCC V g rest k := by
  cases HPCC with
  | true => exact ⟨B.1, B.2.1.perm (same.filterMap _), fun f mem => B.2.2 f (same.mem_iff.mpr mem)⟩
  | false => exact ⟨B.1, fun f mem => B.2 f (same.mem_iff.mpr mem)⟩

/-- **The end of the merges.** If no message is on its way any more, all workers together are the serial state. -/
theorem Reported.over (B : Reported HPCC V g [] k) (W : Whole m left pin o k es flight x) : Whole m left pin o g es flight x := by
  cases HPCC with
  | true => exact W.alike B.1.alike (fun _ _ => .refl _) fun n mem => B.2.1.over B.1 (W.part n (B.1.alike.image ▸ mem))
  | false => rw [← B.1]; exact W

/-- Between two rounds no record is on its way. -/
def Silent (HPCC : Bool) (g : State) : Prop := HPCC = true → ∃ V, Ahead V g g

theorem Silent.behind (C : Silent HPCC g) : ∃ V, Reported HPCC V g [] g ∧ ∀ horizon es, Ferried horizon g.image V es := by
  cases HPCC with
  | true =>
    obtain ⟨V, A⟩ := C rfl
    exact ⟨V.still, ⟨A.still, .nil (fun _ _ => rfl) fun _ _ _ => rfl, fun _ no => absurd no List.not_mem_nil⟩, fun _ _ => .still⟩
  | false => exact ⟨⟨fun _ _ => none, fun _ => ⟨fun _ _ => none, []⟩⟩, ⟨rfl, fun _ no => absurd no List.not_mem_nil⟩, fun _ _ => ⟨nofun, nofun⟩⟩

theorem Reported.clear (B : Reported HPCC V g flight k) : Silent HPCC g := fun on => by subst on; exact ⟨_, B.1.still⟩

/-! ## The records and the rows on their way -/

/-- **The state `k` that the workers together have**, while the serial engine has `g`: `g` without the SACK blocks on their way, `R`, which are those of the
    messages `rows`, and without the records of the messages `recs`. Between two calls both are the messages on their way. -/
def Behind (HPCC : Bool) (V : Way) (R : Owed) (g : State) (rows recs : List Mail) (k : State) : Prop :=
  ∃ g₁, Owing R g g₁ ∧ Carried g.image R (rows.filterMap Mail.row) ∧ Reported HPCC V g₁ recs k

variable {R R' : Owed} {rows recs : List Mail}

theorem _root_.LocalProof.Owing.image (O : Owing R g k) : k.image = g.image := by rw [O.rest]

theorem Behind.alike (B : Behind HPCC V R g rows recs k) : Alike g k := by
  obtain ⟨_, O, _, T⟩ := B; exact O.rowed.alike.trans T.alike

theorem _root_.LocalProof.Owing.untimed (O : Owing R g k) : Owing R (untimed g) (untimed k) :=
  ⟨O.whole, by unfold RoundProof.untimed; conv_lhs => rw [O.rest], O.hosts, O.laid, O.size, O.ports, O.hostHas, O.portHas⟩

theorem Behind.untimed (B : Behind HPCC V R g rows recs k) : Behind HPCC V R (untimed g) rows recs (untimed k) := by
  obtain ⟨_, O, C, T⟩ := B; exact ⟨_, O.untimed, C, T.untimed⟩

theorem Behind.perm {rows' recs' : List Mail} (B : Behind HPCC V R g rows recs k) (one : rows.Perm rows') (two : recs.Perm recs') : Behind HPCC V R g rows' recs' k := by
  obtain ⟨g₁, O, C, T⟩ := B; exact ⟨g₁, O, C.perm (one.filterMap _), T.perm two⟩

/-- Between two rounds nothing is on its way, and each table of blocks is in the order of the packets. -/
def Clear (HPCC : Bool) (g : State) : Prop := Owing Owed.none g g ∧ Silent HPCC g

/-- **Without a message on its way both states are the serial one**, so a round can start. -/
theorem Clear.behind (C : Clear HPCC g) : ∃ V, Behind HPCC V Owed.none g [] [] g ∧ ∀ horizon es, Ferried horizon g.image V es := by
  obtain ⟨V, T, F⟩ := C.2.behind; exact ⟨V, ⟨g, C.1, .nil, T⟩, F⟩

/-- With no row on its way, the tables of the serial state are the tables. -/
theorem _root_.LocalProof.Owing.still (O : Owing R g k) : Owing Owed.none g g := .start O.sorted O.whole

theorem Behind.clear (B : Behind HPCC V R g rows recs k) : Clear HPCC g := by
  obtain ⟨g₁, O, _, T⟩ := B
  refine ⟨O.still, fun on => ?_⟩
  obtain ⟨V', A⟩ := T.clear on
  obtain ⟨m, A', _⟩ := O.last A
  exact ⟨_, A'.still⟩

/-- **The end of the merges.** If no message is on its way any more, all workers together are the serial state. -/
theorem Behind.over (B : Behind HPCC V R g [] [] k) (W : Whole m left pin o k es flight x) : Whole m left pin o g es flight x := by
  obtain ⟨g₁, O, C, T⟩ := B
  cases Carried.over C
  exact O.none ▸ T.over W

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
/-- **A worker installs the records of the messages `fs` for its LP `n`.** Then all workers together are the state without the records of the other messages. -/
theorem Reported.notes {rs : List scalar.hpcc.OutboundHpccInt} {l : State} (B : Reported HPCC V g (fs ++ rest) k) (W : Whole m left pin o k es flight x) (plain : HPCC = true → g.image.spray = none) (member : n ∈ g.image.nodes.val)
    (apart : ∀ t ∈ g.image.nodes.val, t ≠ n → Apart n t) (own : ∀ f ∈ fs, f.event.target = n.id) (perm : rs.Perm (fs.filterMap Mail.record)) (noted : Noted rs (x n).state l) :
    ∃ V' k' a, Reported HPCC V' g rest k' ∧ Rested (x n) a ∧ Whole m left pin o k' es flight (Function.update x n a) ∧ a = ⟨l, (x n).events⟩ := by
  cases HPCC with
  | false =>
    have none' : ∀ f ∈ fs, f.record = none := fun f mem => B.2 f (List.mem_append_left _ mem)
    rw [no_records none', List.perm_nil] at perm
    subst perm
    cases noted
    exact ⟨V, k, x n, ⟨B.1, fun f mem => B.2 f (List.mem_append_right _ mem)⟩, .refl _, by rw [Function.update_eq_self]; exact W, rfl⟩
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
      exact ⟨V', k', _, ⟨A', M', fun f mem => own' f (List.mem_append_right _ mem)⟩, same', W', rfl⟩
    clear perm noted own' M W A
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
          exact A₁.alike.symm.trans A.alike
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

/-! ## The merge of the SACK blocks -/

/-- **A write of SACK blocks at the LP of a worker** changes only their table. -/
theorem _root_.LocalProof.Rowed.rested {l l' : State} (R : Rowed l l') (es : List Event) : Rested ⟨l, es⟩ ⟨l', es⟩ := by
  have A := R.alike
  refine ⟨rfl, A.packets, A.timers, A.ledger, fun some' => ?_, ?_, A.image, A.spray⟩
  · dsimp only at some' ⊢
    unfold seats at some' ⊢
    rw [show HostArm.indices l'.hosts = _ from HostArm.layout_indices R.laid]
    cases here : (HostArm.states l'.hosts)[0]? with
    | none => rw [show (HostArm.states l.hosts)[0]? = none from List.getElem?_eq_none (R.many ▸ List.getElem?_eq_none_iff.mp here)] at some'; exact some'
    | some s =>
      obtain ⟨s₀, _, there, _⟩ := R.rows _ _ here
      rw [there] at some'
      cases i : (HostArm.indices l.hosts)[0]? <;> simp [i] at some' ⊢
  · rw [swifted_tables, swifted_tables]
    exact congrArg (·.2.2.isSome) R.laid

theorem _root_.LocalProof.Rowed.took {bit} {l l₁ : State} {q : event.PayloadId} {row : image.SackReply} (run : scalar.sack.TransitionState.take_sack l n q bit = ok (.Ok row, l₁)) : Rowed l l₁ := by
  obtain ⟨_, _, u, live, _, rfl⟩ := take_parts run
  exact .live live _

theorem _root_.LocalProof.Rowed.put {l l₁ : State} {q : event.PayloadId} {row : image.SackReply} (run : scalar.sack.TransitionState.put_sack l n q row = ok (.Ok (), l₁)) : Rowed l l₁ := by
  obtain ⟨_, _, u, live, _, rfl⟩ := put_parts run
  exact .live live _

/-- **The owner of `n` writes the row of a message into its table.** Then the row is no longer on its way. -/
theorem Reported.puts {g₁ l l₁ : State} {q : event.PayloadId} {row : image.SackReply} (T : Reported HPCC V g₁ recs k) (O : Owing R g g₁) (due : R.table n (HostArm.SackTable.tagged row) q.val = some row) (P : Part n k l)
    (put : scalar.sack.TransitionState.put_sack l n q row = ok (.Ok (), l₁)) :
    ∃ g₂ k', Owing (R.drop n q.val row) g g₂ ∧ Reported HPCC V g₂ recs k' ∧ Part n k' l₁ ∧ ∀ j l', Apart n j → Part j k l' → Part j k' l' := by
  cases HPCC with
  | false =>
    obtain ⟨rfl, bare⟩ := T
    obtain ⟨k', O', P', others⟩ := P.puts_row O due put
    exact ⟨k', k', O', ⟨rfl, bare⟩, P', others⟩
  | true =>
    obtain ⟨A, M, named⟩ := T
    obtain ⟨m, A', O'⟩ := O.last A
    obtain ⟨k', O'', P', others⟩ := P.puts_row O' due put
    obtain ⟨g₂, O₂, A₂⟩ := Owing.first A' O''
    exact ⟨g₂, k', O₂, ⟨A₂, by rw [O₂.image, ← O.image]; exact M, named⟩, P', others⟩

open Classical in
/-- **A worker writes the records and the SACK blocks of the messages `fs` for its LP `n`.** Then all workers together are the serial state without those of the other
    messages. The path choices, packets and events of `fs` are still to come (`Joins`). -/
theorem Behind.notes {y : Seat} (B : Behind HPCC V R g (fs ++ rest) (fs ++ rest) k) (W : Whole m left pin o k es flight x) (plain : HPCC = true → g.image.spray = none) (member : n ∈ g.image.nodes.val)
    (apart : ∀ t ∈ g.image.nodes.val, t ≠ n → Apart n t) (own : ∀ f ∈ fs, f.event.target = n.id) (merge : Merge m n fs (x n) y) :
    ∃ V' R' k' a, Behind HPCC V' R' g rest rest k' ∧ Rested (x n) a ∧ Whole m left pin o k' es flight (Function.update x n a) ∧ Joins m fs a y := by
  obtain ⟨g₁, O, C, T⟩ := B
  obtain ⟨rs, l, bs, l', perm, noted, perm', blocks, joins⟩ := merge
  obtain ⟨V', k₁, a, T₁, same₁, W₁, rfl⟩ := T.notes W (fun on => by rw [O.image]; exact plain on) (by rw [O.image]; exact member) (by rw [O.image]; exact apart) own perm noted
  rw [List.filterMap_append, rows_blocks own] at C
  replace C := C.perm (((perm'.symm.map _).append_right _))
  suffices main : ∀ {l₀ R g₁ k x}, Blocks n bs l₀ l' → (x n).state = l₀ → Owing R g g₁ → Carried g.image R (bs.map (n.id, ·) ++ rest.filterMap Mail.row) → Reported HPCC V' g₁ rest k → Whole m left pin o k es flight x →
      ∃ R' g₂ k', Owing R' g g₂ ∧ Carried g.image R' (rest.filterMap Mail.row) ∧ Reported HPCC V' g₂ rest k' ∧ Rested (x n) ⟨l', (x n).events⟩ ∧ Whole m left pin o k' es flight (Function.update x n ⟨l', (x n).events⟩) by
    obtain ⟨R', g₂, k', O', C', T', same', W'⟩ := main blocks (by rw [Function.update_self]) O C T₁ W₁
    rw [Function.update_self] at same' W'
    rw [Function.update_idem] at W'
    exact ⟨V', R', k', _, ⟨g₂, O', C', T'⟩, same₁.trans same', W', joins⟩
  clear perm perm' joins noted blocks C W W₁ T T₁ O same₁
  intro l₀ R g₁ k x blocks is O C T W
  induction blocks generalizing R g₁ k x with
  | nil l => subst is; exact ⟨R, g₁, k, O, C, T, .refl _, by rw [show (⟨(x n).state, (x n).events⟩ : Seat) = x n from rfl, Function.update_eq_self]; exact W⟩
  | @cons b bs l₀ l₁ l one _ ih =>
    subst is
    have image : k.image = g.image := T.alike.image.trans O.image
    obtain ⟨due, C'⟩ := Carried.drop C apart member
    obtain ⟨g₂, k₁, O', T', P', others⟩ := T.puts O due (W.part n (image ▸ member)) one
    have rested := (Rowed.put one).rested (x n).events
    have image' : k₁.image = g.image := T'.alike.image.trans O'.image
    have W₁ : Whole m left pin o k₁ es flight (Function.update x n ⟨l₁, (x n).events⟩) := by
      refine W.alike ((O'.rowed.alike.trans T'.alike).symm.trans (O.rowed.alike.trans T.alike)) (fun t mem => ?_) fun t mem => ?_
      · by_cases eq : t = n
        · subst eq; rw [Function.update_self]; exact rested
        · rw [Function.update_of_ne eq]; exact .refl _
      · by_cases eq : t = n
        · subst eq; rw [Function.update_self]; exact P'
        · rw [Function.update_of_ne eq]
          exact others t _ (apart t (image' ▸ mem) eq) (W.part t (image ▸ image' ▸ mem))
    obtain ⟨R₂, g₃, k₂, O₂, C₂, T₂, same₂, W₂⟩ := ih (x := Function.update x n ⟨l₁, (x n).events⟩) (by rw [Function.update_self]) O' C' T' W₁
    rw [Function.update_self] at same₂ W₂
    rw [Function.update_idem] at W₂
    exact ⟨R₂, g₃, k₂, O₂, C₂, T₂, rested.trans same₂, W₂⟩

end RoundProof
