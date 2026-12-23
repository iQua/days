import Proof.Dispatch.SwitchReadyArm
import Proof.Dispatch.SwitchRound

/-! # `switch_tx_ready` at every port without PFC or credits

`bare_at` covers all five disciplines. FIFO, static priority and WFQ serve the
head of the queue. DRR and WRR serve the packet that `RoundSpec.choose` selects. -/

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

/-- **A port without PFC or credits**, under its own discipline. -/
noncomputable def bare : Policy where
  pick kept := if byHead kept then heads.pick kept else rounds.pick kept
  start kept := if byHead kept then heads.start kept else rounds.start kept

/-- No PFC and no credits. A port without PFC has no class order. -/
def Bare (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → pfcOf q.pfc = none ∧ creditOf q.pfc = none ∧ kept.order = none

variable {sentBits : SentBits} {HPCC SPRAY : Bool}

theorem Took.policy {policy policy' : Policy} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {before out : alloc.vec.Vec event.Event} {slot : Nat} {R N : Row Kept}
    (T : Took sentBits HPCC SPRAY policy x y node parent before out slot R N)
    (pick : policy.pick R.rest = policy'.pick R.rest) (start : policy.start R.rest = policy'.start R.rest)
    (sends : policy.sends R.rest = policy'.sends R.rest) (owes : policy.owes R.rest = policy'.owes R.rest) :
    Took sentBits HPCC SPRAY policy' x y node parent before out slot R N := by
  have counts : (counting HPCC policy).start R.rest = (counting HPCC policy').start R.rest := by
    funext seen i a; simp only [counting, start]
  cases T with
  | idle moved free nothing after packets none records silent =>
    exact .idle moved free (pick ▸ nothing) after packets none records silent
  | serve moved free picks at' fits after stored named store frame novel table source choice path arrives departs
      started prior send records handed settled silent =>
    exact .serve moved free (pick ▸ picks) at' fits (counts ▸ after) stored named store (sends ▸ frame) novel table
      source choice path arrives departs started prior send records handed (owes ▸ settled) silent

/-- **The effect at a port without PFC or credits.** -/
theorem bare_at {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x)
    (good : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Bare r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue) (ahead : Ahead sentBits SPRAY x node)
    (run : step HPCC SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY bare x y node parent before out node.state_slot.val R N := by
  by_cases head : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      byHead r.rest = true
  · obtain ⟨R, N, T⟩ := head_took real (fun r here q one => by
      obtain ⟨noPfc, noCredit, _⟩ := good r here q one
      have := head r here
      simp only [byHead, one] at this
      exact ⟨noPfc, noCredit, this⟩) single ahead run
    have := head R T.moved.old
    exact ⟨R, N, T.policy (by simp only [bare, this, ite_true]) (by simp only [bare, this, ite_true]) rfl rfl⟩
  · simp only [not_forall] at head
    obtain ⟨R', here', round⟩ := head
    have round : byHead R'.rest = false := by simpa using round
    obtain ⟨R, N, T⟩ := round_took real (fun r here q one => by
      obtain rfl := Option.some.inj (here'.symm.trans here)
      obtain ⟨noPfc, noCredit, unordered⟩ := good _ here q one
      simp only [byHead, one] at round
      exact ⟨noPfc, noCredit, round, unordered⟩) single ahead run
    obtain rfl := Option.some.inj (here'.symm.trans T.moved.old)
    exact ⟨_, N, T.policy (by simp only [bare, round, Bool.false_eq_true, ite_false])
      (by simp only [bare, round, Bool.false_eq_true, ite_false]) rfl rfl⟩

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

theorem bare_starts : Starts bare Bare where
  keeps := by
    intro kept seen i parent good
    rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, _, _, eq⟩ <;> rw [eq]
    · exact good
    · intro q' one'
      obtain rfl := List.singleton_inj.mp one'
      exact good q one
  clock := by
    intro kept seen i parent good
    rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, old, new, eq⟩ <;> rw [eq]
    · rfl
    · simp only [wfqOf, one]
      simp only [servesHead] at old new
      cases h : q.scheduler <;> cases h' : scheduler <;> simp_all
  order _ := .turn fun _ => bare_order
  wires _ := bare_wires ..
  classes := by
    intro kept queue seen i parent cursor later good _ _ _ _ _ _ q control one which
    have same : ∃ q', kept.queues = [q'] ∧ q.pfc = q'.pfc := by
      rcases bare_start kept seen i parent with eq | ⟨q', scheduler, one', _, _, eq⟩ <;> rw [eq] at one
      · exact ⟨q, one, rfl⟩
      · obtain rfl := List.singleton_inj.mp one
        exact ⟨q', one', rfl⟩
    obtain ⟨q', one', pfc⟩ := same
    rw [pfc, (good q' one').1] at which
    cases which

end DispatchProof.SwitchReady
