import Proof.Fel.Select
import Proof.Fel.Retire
import Proof.Fel.Enqueue

/-! # The event list of one LP

`fel::FutureEvents` with its four calls: `peek_key`, `pop`, `insert` and `remove_superseded_timer`. The serial engine moves a list of more than
512 events into the radix queue, a worker never does. So `Rep` does not fit here. `Holding` has no bound, and it lets two events have the same
key: `insert` does not see this, but `pop` refuses it when the key is the least one. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live

variable {H M : Type} (c : Store H M) (m : Mark)

/-- The layout `q` holds the events `es`, which are in the order of their keys. No two timers have the same key. -/
structure Holding (q : Layout) (es : List Event) : Prop where
  shape : Shape q
  order : Ordered es
  once : (q.timers.map Event.key).Nodup
  perm : q.contents.Perm es

/-- **A push that returns has pushed.** -/
def Firm : Prop := ∀ h a h', c.heap.push h a = ok h' → Pushed a (c.hs h) (c.hs h')

variable {c m} {q next : Layout} {e : Event} {s out : Small H M} {es : List Event}

theorem small_flat (s : Small H M) : (c.small m s).contents = (c.small m s).heap ++ (c.small m s).timers := by simp [Layout.contents, Store.small]

theorem Ordered.least (o : Ordered es) {a e : Event} (head : es.head? = some e) (mem : a ∈ es) (least : ∀ x ∈ es, a.key ≤ x.key) : e.key = a.key := by
  cases es with
  | nil => cases head
  | cons b es => cases head; exact EventKey.le_antisymm (o.first a mem) (least _ List.mem_cons_self)

theorem Choice.mem (C : Choice q e next) (K : Holding q es) : e ∈ es ∧ ∀ x ∈ es, e.key ≤ x.key := by
  have all := C.perm.symm.trans K.perm
  refine ⟨all.subset List.mem_cons_self, fun x mem => ?_⟩
  rcases List.mem_cons.mp (all.symm.subset mem) with rfl | mem
  · exact EventKey.le_refl _
  · exact C.least x mem

theorem peekKey_choose (q : Layout) : peekKey q = (choose q).map (·.1.key) := by
  unfold peekKey choose
  cases q.heap <;> cases q.timers <;> try rfl
  dsimp only
  split <;> rfl

theorem choose_timers (h : choose q = some (e, next)) : next.timers.Sublist q.timers := by
  unfold choose at h
  split at h
  · cases h
  · cases h; exact .refl _
  · next t rest eq => cases h; rw [eq]; exact List.sublist_cons_self ..
  · next eq =>
    split at h <;> cases h
    · rw [eq]; exact List.sublist_cons_self ..
    · exact .refl _

/-- `peek_key` returns the key of the first event. -/
theorem peeks (K : Holding (c.small m s) es) : ∃ k, fel.FutureEvents.peek_key c.heap c.map s = ok k ∧ k.map key = es.head?.map Event.key := by
  obtain ⟨k, run, is⟩ := small_peek c m s
  refine ⟨k, run, is.trans ?_⟩
  have spec := choose_spec K.shape (.inr (.inl rfl))
  rw [peekKey_choose]
  cases h : choose (c.small m s) with
  | none =>
    rw [h] at spec
    have none' : es = [] := List.Perm.eq_nil (spec.1 ▸ K.perm.symm)
    rw [none']; rfl
  | some pair =>
    obtain ⟨a, after⟩ := pair
    rw [h] at spec
    obtain ⟨mem, least⟩ := Choice.mem spec K
    cases first : es.head? with
    | none => rw [List.head?_eq_none_iff.mp first] at mem; cases mem
    | some b => exact congrArg some (Ordered.least K.order first mem least).symm

/-- **`pop` takes the first event.** It refuses a second event with the same key. -/
theorem pops {item : Option Raw} (K : Holding (c.small m s) es) (run : fel.FutureEvents.pop c.heap c.map s = ok (.Ok item, out)) :
    item.map (project m) = es.head? ∧ Holding (c.small m out) es.tail := by
  obtain ⟨it, h', t', take, chosen, nil⟩ := take_min c m (c.small m s) s.heap s.timers
  have check := check_heads c m (c.small m s) s.heap h' s.timers t' it take
  have spec := choose_spec K.shape (.inr (.inl rfl))
  change choose (c.small m s) = _ at chosen
  simp only [fel.FutureEvents.pop, fel.FutureEvents.pop_hot, check, bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨reply, rfl⟩ := run
  change checked (c.small m ⟨h', t'⟩) it = _ at reply
  rw [chosen] at spec
  cases it with
  | none =>
    cases reply
    obtain rfl : es = [] := List.Perm.eq_nil (spec.1 ▸ K.perm.symm)
    have same : c.small m ⟨h', t'⟩ = c.small m s := nil rfl
    exact ⟨rfl, same ▸ K⟩
  | some a =>
    have C : Choice (c.small m s) (project m a) (c.small m ⟨h', t'⟩) := spec
    obtain ⟨mem, least⟩ := Choice.mem C K
    have single : key a.key ∉ (c.small m ⟨h', t'⟩).contents.map Event.key := fun twice => by
      rw [(check_duplicate m _ _ a C).mpr twice] at reply; cases reply
    have : checked (c.small m ⟨h', t'⟩) (some a) = .Ok item := reply
    unfold checked at this
    simp only at this
    split at this
    · cases this
    cases this
    cases es with
    | nil => cases mem
    | cons b es =>
      have all := C.perm.symm.trans K.perm
      have same : b = project m a := by
        by_contra ne
        have inside : b ∈ (c.small m ⟨h', t'⟩).contents := (List.mem_cons.mp (all.symm.subset List.mem_cons_self)).resolve_left ne
        exact single (List.mem_map.mpr ⟨b, inside, Ordered.least K.order rfl mem least⟩)
      subst same
      refine ⟨rfl, C.shape, (List.pairwise_cons.mp K.order).2, ?_, all.cons_inv⟩
      exact K.once.sublist ((choose_timers chosen).map _)

/-- **`insert` adds the event.** It refuses a second timer with the same key. -/
theorem inserts (firm : Firm c) {a : Raw} (K : Holding (c.small m s) es) (run : fel.FutureEvents.insert c.heap c.map s a = ok (.Ok (), out)) :
    Holding (c.small m out) (insertEvent (project m a) es) := by
  have low : (c.small m s).base ≤ (project m a).key.timeNs := Nat.zero_le _
  have shape := K.shape.put (project m a) low (fits m a)
  have perm := (put_contents (c.small m s) (project m a)).trans ((K.perm.cons _).trans (insertEvent_perm_cons ..).symm)
  by_cases timer : kind a.kind = .retransmissionTimeout
  · by_cases there : key a.key ∈ keys (c.ts s.timers)
    · obtain ⟨old, t, call⟩ := c.replace _ a there
      simp [fel.FutureEvents.insert, timeout, timer, call, core.option.Option.is_some] at run
    · obtain ⟨t, call, now⟩ := c.add _ a there
      simp [fel.FutureEvents.insert, timeout, timer, call, core.option.Option.is_some] at run
      subst run
      have same : c.small m { s with timers := t } = (c.small m s).put (project m a) := by simp [Layout.put, Store.small, timer, now, place_project]
      refine same ▸ ⟨shape, K.order.insert _, ?_, perm⟩
      simp only [Layout.put, project_kind, timer, ite_true]
      refine ((insertEvent_perm_cons ..).map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, K.once⟩)
      simpa only [Store.small, project_keys, project_key] using there
  · simp only [fel.FutureEvents.insert, timeout, timer, bind_ok, decide_false, Bool.false_eq_true, ite_false] at run
    cases push : c.heap.push s.heap a with
    | ret h =>
      change _ = ok h at push
      simp only [push, bind_ok, ok.injEq, Prod.mk.injEq, true_and] at run
      subst run
      have P := firm _ _ _ push
      have put : (c.small m s).put (project m a) = { c.small m s with heap := (place a (c.hs s.heap)).map (project m) } := by
        simp [Layout.put, Store.small, timer, place_project]
      rw [put] at shape perm
      have moved : ((c.hs h).map (project m)).Perm ((place a (c.hs s.heap)).map (project m)) := P.perm.map _
      exact ⟨⟨P.order m shape.heap, shape.timers, fun e mem => shape.current e (moved.subset mem), shape.timeout, shape.future⟩, K.order.insert _,
        K.once, (moved.append_right _).trans perm⟩
    | div | vis => simp [push] at run

/-- The event that a replaced timer names. -/
def Names (t : scalar.SupersededTimer) (e : Event) : Prop := e.kind = .retransmissionTimeout ∧ e.target = t.target.val ∧ e.payload = t.payload.val ∧
  e.key.timeNs = t.deadline_ns.val ∧ e.key.phase = eventPhase .retransmissionTimeout ∧ e.key.originNode = t.target.val
instance (t e) : Decidable (Names t e) := by unfold Names; infer_instance

/-- **`remove_superseded_timer` removes the first event that the timer names.** It refuses a timer that names none. -/
theorem removes (search : Search c.ts) {t : scalar.SupersededTimer} {x : Raw} (K : Holding (c.small m s) es)
    (run : fel.FutureEvents.remove_superseded_timer search.ops s t = ok (.Ok x, out)) : Holding (c.small m out) (es.eraseP fun e => Names t e) := by
  let parent : Event := ⟨⟨0, 0, 0, 0⟩, t.target.val, .txReady, 0, false⟩
  let timer : ArmedTimer := ⟨.tcp t.payload.val, t.deadline_ns.val⟩
  obtain ⟨result, t', call, done⟩ := retire_map c m search t parent timer ⟨rfl, rfl, rfl⟩ s.timers (c.small m s) rfl K.once
  simp only [fel.FutureEvents.remove_superseded_timer, call, bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have names : ∀ e, timer.carries parent.target e ↔ Names t e := fun e => by
    simp only [ArmedTimer.carries, Names, timer, parent, TimerToken.payload]; tauto
  cases found : lookup (c.small m s) parent timer with
  | none => rw [found] at done; cases done.1
  | some e =>
  rw [found] at done
  obtain ⟨_, _, _, now⟩ := done
  have mem := List.mem_of_find?_eq_some found
  have is : Names t e := (names e).mp (of_decide_eq_true (List.find?_some (p := fun a => decide (timer.carries parent.target a)) found))
  have gone : c.small m { s with timers := t' } = removeTimer (c.small m s) e := by unfold removeTimer; rw [← now]; rfl
  rw [gone]
  have sub : ((c.small m s).timers.erase e).Sublist (c.small m s).timers := List.erase_sublist ..
  have inside : e ∈ es := K.perm.subset (List.mem_append_right _ (List.mem_append_left _ mem))
  -- The list has the same first match as the map.
  have first : es.eraseP (fun e => Names t e) = es.erase e := by
    obtain ⟨b, before, rest, no, isB, split, eq⟩ := List.exists_of_eraseP (p := fun e => decide (Names t e)) inside (decide_eq_true is)
    have isB := of_decide_eq_true isB
    have memB : b ∈ (c.small m s).timers := by
      have there : b ∈ (c.small m s).contents := K.perm.symm.subset (by rw [split]; simp)
      rw [small_flat] at there
      exact (List.mem_append.mp there).resolve_left fun h => (K.shape.current b h).1 isB.1
    have one : b.key ≤ e.key := by
      have order := K.order
      rw [split] at order inside
      rcases List.mem_append.mp inside with h | h
      · exact absurd (decide_eq_true is) (no e h)
      · exact Ordered.first (List.pairwise_append.mp order).2.1 e h
    have two : e.key ≤ b.key := by
      obtain ⟨before', rest', split', none'⟩ : ∃ xs ys, (c.small m s).timers = xs ++ e :: ys ∧ ∀ x ∈ xs, ¬Names t x := by
        obtain ⟨_, xs, ys, is, no⟩ := List.find?_eq_some_iff_append.mp found
        exact ⟨xs, ys, is, fun x mem yes => by simpa [(names x).mpr yes] using no x mem⟩
      have order := K.shape.timers
      rw [split'] at order memB
      rcases List.mem_append.mp memB with h | h
      · exact absurd isB (none' b h)
      · exact Ordered.first (List.pairwise_append.mp order).2.1 b h
    obtain rfl : b = e := List.inj_on_of_nodup_map K.once memB mem (EventKey.le_antisymm one two)
    rw [eq, split, List.erase_append_right _ fun h => no b h (decide_eq_true isB), List.erase_cons_head]
  rw [first]
  have all : (c.small m s).contents.Perm (e :: (removeTimer (c.small m s) e).contents) :=
    (((List.perm_cons_erase mem).append_right _).append_left _).trans List.perm_middle
  exact ⟨⟨K.shape.heap, K.shape.timers.sublist sub, K.shape.current, fun x h => K.shape.timeout x (sub.subset h), K.shape.future⟩,
    K.order.sublist (List.erase_sublist ..), K.once.sublist (sub.map _),
    (all.symm.trans (K.perm.trans (List.perm_cons_erase inside))).cons_inv⟩

end RoundCode
