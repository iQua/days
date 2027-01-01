import Proof.Dispatch.SwitchReadyBase
import Proof.Dispatch.SwitchRound

/-! # `switch_tx_ready` at every port without PFC or credits

`bare_at` covers all five disciplines. FIFO, static priority and WFQ serve the
head of the queue. DRR and WRR serve the packet that `RoundSpec.choose` selects. A port that
trims serves the packets of its high FIFO first (`trimmed`). -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (Known Wired Listed pathsOf)
open scoped HostArm

/-- Whether the port serves the head of its queue. -/
def byHead (kept : Kept) : Bool :=
  match kept.queues with
  | [q] => servesHead q
  | _ => true

/-- **The data packets of a port without PFC or credits**, under its own discipline. -/
noncomputable def bare : Policy where
  pick kept := if byHead kept then heads.pick kept else rounds.pick kept
  start kept := if byHead kept then heads.start kept else rounds.start kept

/-- No PFC and no credits. A port without PFC has no class order. -/
def Bare (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → pfcOf q.pfc = none ∧ creditOf q.pfc = none ∧ kept.order = none

variable {sentBits : SentBits} {HPCC SPRAY TRIM : Bool}

/-- **The effect at a port without PFC or credits.** -/
theorem bare_at {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (good : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Bare r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (trimmed bare) x y node parent before out node.state_slot.val R N := by
  by_cases low : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → headers r.rest = 0
  swap
  · simp only [not_forall] at low
    obtain ⟨R', here', full⟩ := low
    obtain ⟨R, N, T⟩ := high_took real ordinary switch fitted (fun r here => by
      obtain rfl := Option.some.inj (here'.symm.trans here); exact full) single ahead run
    obtain rfl := Option.some.inj (here'.symm.trans T.moved.old)
    exact ⟨_, N, T.policy (by simp only [trimmed, full, ite_false]) (by simp only [trimmed, full, ite_false])
      (by simp only [trimmed, full, ite_false]) (by simp only [trimmed, full, ite_false])⟩
  by_cases head : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      byHead r.rest = true
  · obtain ⟨R, N, T⟩ := head_took real ordinary switch fitted low (fun r here q one => by
      obtain ⟨noPfc, noCredit, _⟩ := good r here q one
      have := head r here
      simp only [byHead, one] at this
      exact ⟨noPfc, noCredit, this⟩) single ahead run
    have := head R T.moved.old
    have none' := low R T.moved.old
    exact ⟨R, N, T.policy (by simp only [trimmed, none', bare, this, ite_true]) (by simp only [trimmed, none', bare, this, ite_true])
      (by simp only [trimmed, none', ite_true]; rfl) (by simp only [trimmed, none', ite_true]; rfl)⟩
  · simp only [not_forall] at head
    obtain ⟨R', here', round⟩ := head
    have round : byHead R'.rest = false := by simpa using round
    obtain ⟨R, N, T⟩ := round_took real ordinary switch fitted low (fun r here q one => by
      obtain rfl := Option.some.inj (here'.symm.trans here)
      obtain ⟨noPfc, noCredit, unordered⟩ := good _ here q one
      simp only [byHead, one] at round
      exact ⟨noPfc, noCredit, round, unordered⟩) single ahead run
    obtain rfl := Option.some.inj (here'.symm.trans T.moved.old)
    have none' := low _ here'
    exact ⟨_, N, T.policy (by simp only [trimmed, none', bare, round, Bool.false_eq_true, ite_true, ite_false])
      (by simp only [trimmed, none', bare, round, Bool.false_eq_true, ite_true, ite_false])
      (by simp only [trimmed, none', ite_true]; rfl) (by simp only [trimmed, none', ite_true]; rfl)⟩

/-- A start changes the byte counter, the records and, under DRR and WRR, the scheduler. -/
theorem bare_start (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    bare.start kept seen i parent = leaving kept seen i ∨
      ∃ q scheduler, kept.queues = [q] ∧ servesHead q = false ∧
        servesHead { q with scheduler := scheduler } = false ∧
        bare.start kept seen i parent =
          { leaving kept seen i with queues := [{ q with scheduler := scheduler }] } := by
  by_cases head : byHead kept = true
  · left; simp only [bare, head, ite_true]; rfl
  · have head : byHead kept = false := by simpa using head
    simp only [bare, head, Bool.false_eq_true, ite_false, rounds]
    split
    · rename_i q service one some'
      refine .inr ⟨q, _, one, by simpa only [byHead, one] using head, ?_, rfl⟩
      have old : servesHead q = false := by simpa only [byHead, one] using head
      unfold installed
      split
      · rename_i found
        have := found.choose_spec
        revert this
        generalize found.choose = k
        cases k <;> simp [roundOf, servesHead]
      · exact old
    · exact .inl rfl

/-- The discipline's own step keeps the priorities and the finish tags. -/
theorem bare_order {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {q : RustTime.image.SwitchQueueState}
    (one : (bare.start kept seen i parent).queues = [q]) :
    ∃ q0, kept.queues = [q0] ∧ (q.scheduler = q0.scheduler ∨ Unsorted q.scheduler) := by
  rcases bare_start kept seen i parent with eq | ⟨q0, scheduler, one', _, new, eq⟩ <;> rw [eq] at one
  · exact ⟨q, one, .inl rfl⟩
  · obtain rfl := List.singleton_inj.mp one
    exact ⟨q0, one', .inr (unsorted new)⟩

/-- The discipline's own step keeps the link and whether the port has link control. -/
theorem bare_wires (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    HostArm.wiresOf (bare.start kept seen i parent).queues = HostArm.wiresOf kept.queues := by
  rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, _, _, eq⟩ <;> rw [eq]
  · rfl
  · rw [one]; rfl

/-! ## A packet of the high FIFO leaves -/

theorem high_shortened (size : U64) (control : Option image.SwitchLinkControl) :
    high (shortened size control) = (high control).tail := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rfl

theorem pfc_shortened (size : U64) (control : Option image.SwitchLinkControl) :
    pfcOf (shortened size control) = pfcOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem credit_shortened (size : U64) (control : Option image.SwitchLinkControl) :
    creditOf (shortened size control) = creditOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem compatible_shortened (size : U64) (control : Option image.SwitchLinkControl) :
    SwitchArm.Compatible (shortened size control) ↔ SwitchArm.Compatible control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> simp [shortened, SwitchArm.Compatible]

theorem tuning_shortened (size : U64) (q : image.SwitchQueueState) :
    tuningOf { q with pfc := shortened size q.pfc } = tuningOf q := by
  unfold tuningOf
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rfl

theorem shortened_isSome (size : U64) (control : Option image.SwitchLinkControl) :
    (shortened size control).isSome = control.isSome := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- The FIFO loses its head at most. -/
theorem headersFirst_start (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    (headersFirst.start kept seen i parent).order = kept.order ∧ (headersFirst.start kept seen i parent).net = kept.net ∧
      ((headersFirst.start kept seen i parent).queues = kept.queues ∨
        ∃ size, (headersFirst.start kept seen i parent).queues = kept.queues.map fun q => { q with pfc := shortened size q.pfc }) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [headersFirst]
  rcases seen[i]?.join with _ | ⟨_, packet⟩
  · exact .inl (List.map_id' _)
  · exact .inr ⟨_, rfl⟩

/-- The data packets stay in order. -/
theorem headersFirst_order (kept : Kept) (seen : List Seen) (parent : event.Event) :
    (∀ rest, SameOrder kept (headersFirst.start kept seen 0 parent) rest) ∧
      (behind (headersFirst.start kept seen 0 parent) (seen.eraseIdx 0)).Sublist (behind kept seen) := by
  obtain ⟨_, _, same⟩ := headersFirst_start kept seen 0 parent
  refine ⟨fun rest => .of ?_ rest, ?_⟩
  · rcases same with same | ⟨size, same⟩ <;> rw [same]
    rw [List.map_map]; rfl
  have less : headers kept - 1 ≤ headers (headersFirst.start kept seen 0 parent) := by
    rcases same with same | ⟨size, same⟩ <;> simp only [headers, same]
    · split <;> omega
    · rcases kept.queues with _ | ⟨q, _ | ⟨_, _⟩⟩ <;> try exact Nat.zero_le _
      simp only [List.map_cons, List.map_nil, high_shortened, List.length_tail]; exact Nat.le_refl _
  have shift : behind kept seen = (seen.eraseIdx 0).drop (headers kept - 1) ∨ headers kept = 0 := by
    cases none' : headers kept with
    | zero => exact .inr rfl
    | succ h =>
      left
      rw [behind, none']
      cases seen <;> simp
  rcases shift with shift | none'
  · rw [shift, behind, ← Nat.sub_add_cancel less, Nat.add_comm, ← List.drop_drop]
    exact List.drop_sublist _ _
  · exact behind_low none' _ _ _

/-- **What a port without PFC or credits keeps when it starts a packet**, of the high FIFO or of its discipline. -/
theorem bare_starts : Starts (trimmed bare) Bare where
  keeps := by
    intro kept seen i parent good
    simp only [trimmed]
    split
    · rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, _, _, eq⟩ <;> rw [eq]
      · exact good
      · intro q' one'
        obtain rfl := List.singleton_inj.mp one'
        exact good q one
    · obtain ⟨order, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent <;> intro q' one' <;> rw [same] at one' <;> rw [order]
      · exact good q' one'
      · obtain ⟨q, one, rfl⟩ := List.map_eq_singleton_iff.mp one'
        rw [pfc_shortened, credit_shortened]; exact good q one
  clock := by
    intro kept seen i parent good
    simp only [trimmed]
    split
    · rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, old, new, eq⟩ <;> rw [eq]
      · rfl
      · simp only [wfqOf, one]
        simp only [servesHead] at old new
        cases h : q.scheduler <;> cases h' : scheduler <;> simp_all
    · obtain ⟨_, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent <;> simp only [wfqOf, same]
      rcases kept.queues with _ | ⟨q, _ | ⟨_, _⟩⟩ <;> rfl
  order := by
    intro kept queue seen i parent good mix picks
    simp only [trimmed] at picks ⊢
    split at picks
    · rename_i low
      rw [ite_eq_left low]
      exact ⟨.turn fun _ => bare_order, behind_low low _ _ _⟩
    · rename_i full
      rw [ite_eq_right full]
      obtain rfl : 0 = i := Option.some.inj picks
      exact headersFirst_order kept seen parent
  mixed := by
    intro kept seen i parent good mix
    simp only [trimmed]
    split
    · rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, _, _, eq⟩ <;> rw [eq]
      · exact mix
      · intro q' one'
        obtain rfl := List.singleton_inj.mp one'
        exact mix q one
    · obtain ⟨_, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent <;> intro q' one' <;> rw [same] at one'
      · exact mix q' one'
      · obtain ⟨q, one, rfl⟩ := List.map_eq_singleton_iff.mp one'
        exact (compatible_shortened _ _).mpr (mix q one)
  wires := by
    intro kept seen i parent _
    simp only [trimmed]
    split
    · exact bare_wires ..
    · obtain ⟨_, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent <;> rw [same]
      simp only [HostArm.wiresOf, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, tuning_shortened, shortened_isSome]
  classes := by
    intro kept queue seen i parent cursor later good _ _ _ _ _ _ q control one which
    have same : ∃ q', kept.queues = [q'] ∧ pfcOf q.pfc = pfcOf q'.pfc := by
      simp only [trimmed] at one
      split at one
      · rcases bare_start kept seen i parent with eq | ⟨q', scheduler, one', _, _, eq⟩ <;> rw [eq] at one
        · exact ⟨q, one, rfl⟩
        · obtain rfl := List.singleton_inj.mp one
          exact ⟨q', one', rfl⟩
      · obtain ⟨_, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent <;> rw [same] at one
        · exact ⟨q, one, rfl⟩
        · obtain ⟨q', one', rfl⟩ := List.map_eq_singleton_iff.mp one
          exact ⟨q', one', pfc_shortened _ _⟩
    obtain ⟨q', one', pfc⟩ := same
    rw [pfc, (good q' one').1] at which
    cases which

end DispatchProof.SwitchReady
