import Proof.Round.Behind

/-! # The SACK blocks of an ACK leave with its message

The serial engine moves the blocks of an ACK to the next LP within the call. A worker takes them out of its table after the call and sends them with the event.
`Behind.takes`: then all workers together are the serial state without the rows on their way, and the new row is one of them. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets)
open scalar.sack.TransitionState (live_sack take_sack put_sack)

variable {m : Mark} {HPCC : Bool} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {V : Way} {R : Owed} {g k y z z₁ l l₁ : State}
  {es : List Event} {flight fs recs : List Mail} {x : Node → Seat} {n t : Node} {q : event.PayloadId} {row : image.SackReply} {cs : List Raw}

/-! ## The list of replaced timers does not matter -/

theorem live_untimed {r b} (run : live_sack z n = ok (r, b)) : ∃ b', live_sack (untimed z) n = ok (r, b') ∧ ∀ v, b' v = untimed (b v) := by
  unfold live_sack at run ⊢
  obtain ⟨slot, place, run⟩ := bound run
  rw [show scalar.TransitionState.local_state_slot (untimed z) n = _ from place, bind_ok]
  cases slot with
  | Err e => cases same run; exact ⟨_, rfl, fun _ => rfl⟩
  | Ok slot =>
  cases kind : n.kind <;> simp only [kind] at run ⊢
  · obtain ⟨⟨u, back⟩, enter, run⟩ := bound run
    rw [show scalar.HostStore.entry_mut (untimed z).hosts slot = _ from enter, bind_ok]
    cases u with
    | none =>
      obtain ⟨_, bad, run⟩ := bound run
      cases same run
      opens at bad
      rw [bad, bind_ok]; exact ⟨_, rfl, fun _ => rfl⟩
    | some p =>
    opens at run
    obtain ⟨⟨u, back'⟩, lend, run⟩ := bound run
    rw [lend, bind_ok]
    cases u with
    | none =>
      obtain ⟨_, bad, run⟩ := bound run
      cases same run
      opens at bad
      rw [bad, bind_ok]; exact ⟨_, rfl, fun _ => rfl⟩
    | some table => cases same run; exact ⟨_, rfl, fun _ => rfl⟩
  · obtain ⟨⟨s, back⟩, enter, run⟩ := bound run
    rw [show alloc.vec.Vec.index_mut _ (untimed z).switch_states slot = _ from enter, bind_ok]
    opens at run
    obtain ⟨⟨c, back'⟩, lend, run⟩ := bound run
    rw [lend, bind_ok]
    opens at run
    rcases control : c.pfc with _ | c' <;> rw [control] at run
    · obtain ⟨_, bad, run⟩ := bound run
      cases same run
      opens at bad
      rw [bad, bind_ok]; exact ⟨_, rfl, fun _ => rfl⟩
    cases c'
    case Sack => cases same run; exact ⟨_, rfl, fun _ => rfl⟩
    all_goals
      obtain ⟨_, bad, run⟩ := bound run
      cases same run
      opens at bad
      rw [bad, bind_ok]; exact ⟨_, rfl, fun _ => rfl⟩

theorem take_untimed (run : take_sack z n q = ok (.Ok row, z₁)) : take_sack (untimed z) n q = ok (.Ok row, untimed z₁) := by
  unfold take_sack at run ⊢
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  obtain ⟨b', live', eq⟩ := live_untimed live
  rw [live', bind_ok]
  opens at run
  cases r with
  | Err e => cases same run
  | Ok table =>
  opens at run
  obtain ⟨⟨v, table'⟩, remove, run⟩ := bound run
  rw [remove, bind_ok]
  opens at run
  obtain ⟨r, found, run⟩ := bound run
  cases same run
  rw [found, bind_ok, eq]

theorem put_untimed (run : put_sack z n q row = ok (.Ok (), z₁)) : put_sack (untimed z) n q row = ok (.Ok (), untimed z₁) := by
  unfold put_sack at run ⊢
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  obtain ⟨b', live', eq⟩ := live_untimed live
  rw [live', bind_ok]
  opens at run
  cases r with
  | Err e => cases same run
  | Ok table =>
  opens at run
  obtain ⟨⟨v, table'⟩, insert, run⟩ := bound run
  rw [insert, bind_ok]
  cases v with
  | some _ => cases same run
  | none => cases same run; opens at insert; rw [eq]

theorem Passed.untimed (P : Passed n cs z y) : Passed n cs (untimed z) (untimed y) := by
  rcases P with ⟨rfl, plain⟩ | ⟨e, mem, t, node, row, z₁, x, away, named, here, is, take, put, others⟩
  · exact .inl ⟨rfl, plain⟩
  · exact .inr ⟨e, mem, t, node, row, _, x, away, named, here, is, take_untimed take, put_untimed put, others⟩

/-! ## The new row is on its way -/

/-- A row that is on its way is not in the table of the LP that gets it. So the row of a put is new. -/
theorem row_fresh (O : Owing R g y) (whole : g.local_node = none) (put : put_sack z₁ t q row = ok (.Ok (), y)) : R.at t q.val = none := by
  obtain ⟨a, back, b, live, insert, rfl⟩ := put_parts put
  have unchanged := (Rowed.live live b).rest
  have slots : z₁.local_node = none := by
    have h : (back (.Ok b)).local_node = none := by rw [O.rest]; exact whole
    rwa [unchanged] at h
  obtain ⟨u, held⟩ : ∃ u, lessRows (R.at t) u = b := by
    cases (live_write slots live b).symm with
    | host kind _ _ here _ =>
      rw [O.hosts, List.getElem?_mapIdx] at here
      obtain ⟨s, _, eq⟩ := Option.map_eq_some_iff.mp here
      exact ⟨hostRows s, by simp only [Owed.at, kind]; rw [← hostRows_less, eq]; rfl⟩
    | port kind _ here first _ _ =>
      obtain ⟨s, was⟩ : ∃ s, g.switch_states.val[(home t).val]? = some s :=
        ⟨_, List.getElem?_eq_getElem (O.size ▸ (List.getElem?_eq_some_iff.mp here).1)⟩
      obtain ⟨v, eq, mapped⟩ := O.ports _ _ _ was here
      have aligned := congrArg image.SwitchState.queues eq
      dsimp only at aligned
      subst v
      rw [mapped, List.getElem?_mapIdx] at first
      obtain ⟨u, _, same'⟩ := Option.map_eq_some_iff.mp first
      rw [ite_eq_left rfl] at same'
      exact ⟨portRows u, by simp only [Owed.at, kind]; rw [← portRows_less, same']; rfl⟩
  have found := (HostArm.SackTable.inserted insert).now
  rw [← held, less_lookup] at found
  split at found
  · assumption
  · cases found

/-- **The row of a packet that leaves `n` for `t` is on its way from then on.** -/
theorem Reported.leaves {g₁ : State} (T : Reported HPCC V g₁ recs y) (O : Owing R g g₁) (whole : g.local_node = none) (take : take_sack z n q = ok (.Ok row, z₁))
    (put : put_sack z₁ t q row = ok (.Ok (), y)) : R.at t q.val = none ∧ ∃ g₂, Owing (R.set t q.val (some row)) g g₂ ∧ Reported HPCC V g₂ recs z₁ := by
  cases HPCC with
  | false =>
    obtain ⟨rfl, bare⟩ := T
    exact ⟨row_fresh O whole put, z₁, O.unput put, rfl, bare⟩
  | true =>
    obtain ⟨A, M, named⟩ := T
    obtain ⟨m, A', O'⟩ := O.last A
    have whole' : m.local_node = none := by rw [A'.rest]; exact whole
    obtain ⟨g₂, O₂, A₂⟩ := Owing.first A' (O'.unput put)
    exact ⟨row_fresh O' whole' put, g₂, O₂, A₂, by rw [O₂.image, ← O.image]; exact M, named⟩

open Classical in
/-- If at most the ACK of event `e` has blocks, then its row is the only one that leaves the table. -/
theorem Takes.single {e : Raw} (T : Takes n l fs l₁) (once : (fs.map Mail.event).Nodup) (other : ∀ f ∈ fs, f.event ≠ e → HostArm.SackTable.carries f.packet.kind = false)
    (is : ∀ f ∈ fs, f.event = e → HostArm.SackTable.carries f.packet.kind = true) (mem : e ∈ fs.map Mail.event) :
    ∃ row, take_sack l n e.payload = ok (.Ok row, l₁) ∧ fs.filterMap Mail.row = [(e.target, e.payload, row)] ∧ ∀ f ∈ fs, f.option = if f.event = e then some row else none := by
  induction T with
  | nil => cases mem
  | @keep l f fs l' plain bare rest ih =>
    have ne : f.event ≠ e := fun eq => by rw [is f (.head _) eq] at plain; cases plain
    obtain ⟨row, run, rows, all⟩ := ih (List.nodup_cons.mp once).2 (fun f mem => other f (.tail _ mem)) (fun f mem => is f (.tail _ mem)) ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
    refine ⟨row, run, by rw [List.filterMap_cons, Mail.row_none bare]; exact rows, fun f' mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [bare, ite_eq_right ne]
    · exact all f' mem
  | @take l f fs v l₁ l' has own run rest ih =>
    obtain rfl : f.event = e := by by_contra ne; rw [other f (.head _) ne] at has; cases has
    have away : ∀ f' ∈ fs, f'.event ≠ f.event := fun f' mem eq => (List.nodup_cons.mp once).1 (eq ▸ List.mem_map_of_mem mem)
    obtain ⟨rfl, bare⟩ := rest.plain fun f' mem => other f' (.tail _ mem) (away f' mem)
    refine ⟨v, run, ?_, fun f' mem => ?_⟩
    · rw [List.filterMap_cons, List.filterMap_eq_nil_iff.mpr fun f' mem => Mail.row_none (bare f' mem)]
      unfold Mail.row; rw [own]; rfl
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [own, ite_eq_left rfl]
      · rw [bare f' mem, ite_eq_right (away f' mem)]

open Classical in
/-- **The worker of `n` takes the blocks of its messages `fs` out of its table.** Then all workers together are the serial state without the rows of all messages. `y` is the
    state where the serial call has moved the blocks, and `z` the one where they are still at `n`. -/
theorem Behind.takes (B : Behind HPCC V R g flight recs y) (pass : Passed n cs z y) (W : Whole m left pin o z es (flight ++ fs) x) (member : n ∈ g.image.nodes.val)
    (apart : ∀ n ∈ g.image.nodes.val, ∀ k ∈ g.image.nodes.val, k ≠ n → Apart n k) (sends : fs.map Mail.event = cs.filter fun b => b.target ≠ n.id) (once : (fs.map Mail.event).Nodup)
    (takes : Takes n (x n).state fs l) :
    ∃ R' z₁, Behind HPCC V R' g (flight ++ fs) recs z₁ ∧ Whole m left pin o z₁ es (flight ++ fs) (Function.update x n ⟨l, (x n).events⟩) ∧ Rowed (x n).state l := by
  obtain ⟨g₁, O, C, T⟩ := B
  have shown {f} (mem : f ∈ fs) : ∃ v, packets z f.event.payload.val = some v ∧ v.descriptor = f.packet := by
    obtain ⟨v, one, two, _⟩ := (W.flies.2 f (List.mem_append_right _ mem)).2.2; exact ⟨v, one, two⟩
  have inside {f} (mem : f ∈ fs) : f.event ∈ cs ∧ f.event.target ≠ n.id := by
    have := List.mem_filter.mp (sends ▸ List.mem_map_of_mem (f := Mail.event) mem); exact ⟨this.1, of_decide_eq_true this.2⟩
  rcases pass with ⟨rfl, plain⟩ | ⟨e, mem, t, node, row, z₁, v, away, named, here, is, take, put, others⟩
  · obtain ⟨rfl, bare⟩ : l = (x n).state ∧ ∀ f ∈ fs, f.option = none := by
      rcases plain with plain | lacks
      · exact takes.plain fun f mem => by
          obtain ⟨v, here, eq⟩ := shown mem
          exact eq ▸ plain _ (inside mem).1 (inside mem).2 v here
      · refine takes.lacking fun q row l₁ take => ?_
        have image : y.image = g.image := by rw [T.alike.image, O.image]
        obtain ⟨z₁, take, _⟩ := (W.part n (image ▸ member)).take_row take
        exact lacks.refuses (W.part n (image ▸ member)).whole take
    refine ⟨R, y, ⟨g₁, O, ?_, T⟩, by rw [show (⟨(x n).state, (x n).events⟩ : Seat) = x n from rfl, Function.update_eq_self]; exact W, .refl _⟩
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr fun f mem => Mail.row_none (bare f mem), List.append_nil]; exact C
  · have image : z.image = g.image := by
      have := ((Rowed.took take).trans (.put put)).alike.image
      rw [← this, T.alike.image, O.image]
    obtain ⟨row', took, rows, _⟩ := takes.single (e := e) once (fun f mem ne => by
        obtain ⟨v, here, eq⟩ := shown mem
        exact eq ▸ others _ (inside mem).1 (inside mem).2 ne v here) (fun f mem eq => by
        obtain ⟨v', here', eq'⟩ := shown mem
        rw [eq] at here'; cases here.symm.trans here'
        exact eq' ▸ is) (sends ▸ List.mem_filter.mpr ⟨mem, by simpa using away⟩)
    obtain ⟨rfl, P⟩ := (W.part n (image ▸ member)).takes take took
    have whole : g.local_node = none := by
      have away : z₁.local_node = none := P.whole
      have back : y.local_node = z₁.local_node := by rw [(Rowed.put put).rest]
      have there : g₁.local_node = y.local_node := by
        cases HPCC with
        | true => rw [T.1.rest]
        | false => rw [T.1]
      have here : g₁.local_node = g.local_node := by rw [O.rest]
      exact here.symm.trans (there.trans (back.trans away))
    obtain ⟨new, g₂, O', T'⟩ := T.leaves O whole take put
    have moved := Rowed.took take
    refine ⟨_, z₁, ⟨g₂, O', ?_, T'⟩, ?_, .took took⟩
    · rw [List.filterMap_append, rows, ← named]
      exact (C.add (apart t (image ▸ node)) (image ▸ node) new).perm (List.perm_append_comm (l₁ := [_]))
    · refine W.alike moved.alike.symm (fun u _ => ?_) fun u inside => ?_
      · by_cases eq : u = n
        · subst eq; rw [Function.update_self]; exact (Rowed.took took).rested _
        · rw [Function.update_of_ne eq]; exact .refl _
      · have inside : u ∈ g.image.nodes.val := by rw [← image, ← moved.alike.image]; exact inside
        by_cases eq : u = n
        · subst eq; rw [Function.update_self]; exact P
        · rw [Function.update_of_ne eq]
          exact (W.part u (image ▸ inside)).take_aside (apart n member u inside eq) take

end RoundProof
