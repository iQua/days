import Proof.Bbr.Host
import Proof.Bbr.Pacer

/-!
# The history of one sender with BBR

The theorems of [Host](../../Bbr/Host.lean) are about one step. This file joins them.

* `Known` is what holds between two events of a flow: the relation to the sender of the specification, the resend timer, and the
  departure events that are in the event list.
* `Dormant` is a flow before its start, with or without its first packet.
* `begins`, `ticks`, `expires` and `hears` go from one event to the next. Each premise that is left is about the run and not about the
  state: the time is that of the earliest event, and the four limits `Within`, `RateOk`, `Paces` and `Whole.Ack`.

The number of departure events that are later than the last step is at most one (`Known.one_tick`), and the event for a departure that
waits is always there (`Known.waits`).
-/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime
open BbrProof BbrProof.Host
open SackProof (ackOf)
open BbrSpec (Sender)
open RustTime.image (HostState TcpAckHeader)
open RustTime.scalar.host.bbr (Step Input)

variable {src : Source} {host host' : HostState} {pos : Usize} {a : Rows} {step : Step} {T n : ℕ} {s s' : Sender} {armed : ℕ}
  {pending left : List ℕ}

/-! ## The departure events -/

/-- The event that a step adds. -/
def added (step : Step) : List ℕ := (step.departure.map (·.time_ns.val)).toList

/-- **The departure events after an event at `now`.** `left` are those that are still in the list. `moves` is `act_due`. -/
theorem Ticks.after {now : ℕ} (front : ∀ t ∈ left, now ≤ t)
    (one : left.filter (fun t => decide (now < t)) = if now < armed then [armed] else [])
    (past : armed = s.due ∨ armed ≤ now)
    (moves : (s'.due = s.due ∧ ∀ d, s'.departure = some d → now < d) ∨ (s.due ≤ now ∧ now < s'.due)) :
    let new := s'.departure.filter fun d => decide (d ≠ armed)
    Ticks (new.getD armed) s' now (left ++ new.toList) := by
  dsimp only
  have is : ∀ d, s'.departure = some d → now < d ∧ d = s'.due := by
    intro d e
    have same : d = s'.due := by
      unfold BbrSpec.Sender.departure at e
      split at e
      · exact (Option.some.inj e).symm
      · cases e
    rcases moves with ⟨-, m⟩ | ⟨-, m⟩
    · exact ⟨m d e, same⟩
    · exact ⟨by omega, same⟩
  have old : armed = s'.due ∨ armed ≤ now := by
    rcases past with p | p
    · rcases moves with ⟨m, -⟩ | ⟨m, -⟩
      · exact .inl (p.trans m.symm)
      · exact .inr (by omega)
    · exact .inr p
  cases e : s'.departure with
  | none =>
    refine ⟨?_, ?_, ?_, old⟩
    · intro t mem; exact front t (by simpa using mem)
    · simpa using one
    · intro d e'; rw [e] at e'; cases e'
  | some d =>
    obtain ⟨later, same⟩ := is d e
    by_cases c : d = armed
    · have none' : Option.filter (fun d => decide (d ≠ armed)) (some d) = none := by simp [Option.filter, c]
      rw [none']
      refine ⟨?_, ?_, ?_, old⟩
      · intro t mem; exact front t (by simpa using mem)
      · simpa using one
      · intro d' e'
        rw [e] at e'
        cases e'
        exact ⟨later, c⟩
    · have some' : Option.filter (fun d => decide (d ≠ armed)) (some d) = some d := by simp [Option.filter, c]
      rw [some']
      have gone : ¬ now < armed := by
        intro lt
        rcases old with o | o
        · exact c (same.trans o.symm)
        · omega
      refine ⟨?_, ?_, ?_, .inl same⟩
      · intro t mem
        rcases List.mem_append.mp mem with m | m
        · exact front t m
        · have : t = d := by simpa using m
          omega
      · rw [List.filter_append, one, ite_eq_right gone]
        show [] ++ List.filter _ [d] = if now < d then [d] else []
        simp [later]
      · intro d' e'
        rw [e] at e'
        cases e'
        exact ⟨later, rfl⟩

/-- What an earlier step left, seen at the time of the next event. -/
theorem Ticks.at_ {now : ℕ} (is : Ticks armed s T pending) (later : T ≤ now) :
    pending.filter (fun t => decide (now < t)) = (if now < armed then [armed] else []) ∧ (armed = s.due ∨ armed ≤ now) := by
  refine ⟨?_, is.past.imp id fun h => h.trans later⟩
  have two : pending.filter (fun t => decide (now < t)) = (pending.filter fun t => decide (T < t)).filter fun t => decide (now < t) := by
    rw [List.filter_filter]
    refine List.filter_congr fun t _ => ?_
    by_cases h : now < t
    · simp [h, show T < t by omega]
    · simp [h]
  rw [two, is.one]
  by_cases h : T < armed
  · rw [ite_eq_left h]
    by_cases h' : now < armed
    · simp [h']
    · simp [h']
  · rw [ite_eq_right h, ite_eq_right (show ¬ now < armed by omega)]; rfl

/-! ## What is known between two events -/

/-- **Between two events of the flow.** The last one was at `T`. `pending` are the times of the departure events in the list. -/
structure Known (T : ℕ) (a : Rows) (pending : List ℕ) (n : ℕ) (s : Sender) : Prop where
  holds : Holds a.tcp a.board a.row (deadline a.tcp) n s
  timed : Timed s
  ticks : Ticks a.row.armed_ns.val s T pending

/-- **Before the start.** `sent` says that the first packet has left. -/
structure Dormant (a : Rows) (sent : Bool) : Prop where
  opens : Opens a.tcp a.board a.row sent
  timer : a.tcp.active_timer = none
  armed : a.row.armed_ns.val = 0

/-- At most one event is later than the last step. -/
theorem Known.one_tick (k : Known T a pending n s) : (pending.filter fun t => decide (T < t)).length ≤ 1 := by
  rw [k.ticks.one]; split <;> simp

/-- **A departure that waits has its event.** -/
theorem Known.waits (k : Known T a pending n s) {d : ℕ} (e : s.departure = some d) : d ∈ pending ∧ T < d := by
  obtain ⟨later, same⟩ := k.ticks.next d e
  have : d ∈ pending.filter fun t => decide (T < t) := by
    rw [k.ticks.one, ite_eq_left (by omega : T < a.row.armed_ns.val), same]; exact List.mem_singleton.mpr rfl
  exact ⟨(List.mem_filter.mp this).1, later⟩

private theorem known_of {old : Option Timer} {live : Replies} {k : ℕ} {completed : Option TcpAckHeader} {list : List SackSpec.Segment} {o : Rows}
    {now : ℕ} (d : Done src host pos a old live k completed n s' list step host' o)
    (is : Ticks ((s'.departure.filter fun d => decide (d ≠ a.row.armed_ns.val)).getD a.row.armed_ns.val) s' now
      (left ++ (s'.departure.filter fun d => decide (d ≠ a.row.armed_ns.val)).toList)) :
    Known now o (left ++ added step) n s' := by
  refine ⟨d.holds, d.timed, ?_⟩
  unfold added
  rw [d.departure]
  have : o.row.armed_ns.val = (s'.departure.filter fun d => decide (d ≠ a.row.armed_ns.val)).getD a.row.armed_ns.val := by
    rw [d.armed, ← d.departure]
    cases step.departure <;> rfl
  rw [this]
  exact is

/-! ## The four events -/

/-- **The flow starts.** Its first packet has left before (`sent`), or it leaves now. -/
theorem begins {sent : Bool} (w : At src host pos a) (d : Dormant a sent) (early : src.now.val ≤ lastTime)
    (pace : Paces (opens a.tcp a.row src.now.val) src.now.val)
    (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    let r := BbrSpec.Sender.begin a.row.seed.val a.row.key.val a.tcp.mss_bytes.val a.tcp.total_bytes.val (knownOf a.row) src.now.val
    let n := startBudget a.tcp.mss_bytes.val + a.tcp.mss_bytes.val + 1
    ∃ list o, before a.tcp sent ++ list = r.2 ∧ Done src host pos a none a.table.live 0 none n r.1 list step host' o ∧ At src host' pos o ∧
      Known src.now.val o (added step) n r.1 := by
  obtain ⟨list, o, sends, done⟩ := start_spec w d.opens d.timer early pace run
  refine ⟨list, o, sends, done, done.at w, ?_⟩
  refine known_of (left := []) done (Ticks.after (s := opens a.tcp a.row src.now.val) (by simp) ?_ ?_ ?_)
  · rw [d.armed]; simp
  · exact .inr (by rw [d.armed]; omega)
  · rw [begin_opens]; exact act_due _ _ _

/-- **A departure event comes.** If the sender has no departure now, nothing of it changes. The event is gone. -/
theorem ticks (w : At src host pos a) (k : Known T a pending n s) (later : T ≤ src.now.val) (front : ∀ t ∈ pending, src.now.val ≤ t)
    (fits : Within s n (sendCost s) src.now.val) (pace : Paces s src.now.val)
    (run : scalar.host.bbr.step src host pos .Tick = ok (.Ok step, host')) :
    let r := s.onTick src.now.val
    ∃ o, Done src host pos a a.tcp.active_timer a.table.live 0 none (n + sendCost s) r.1 r.2 step host' o ∧ At src host' pos o ∧
      Known src.now.val o (pending.erase src.now.val ++ added step) (n + sendCost s) r.1 := by
  obtain ⟨o, done⟩ := tick_spec w k.holds k.timed fits pace run
  refine ⟨o, done, done.at w, ?_⟩
  obtain ⟨one, past⟩ := Ticks.at_ k.ticks later
  refine known_of done (Ticks.after (s := s) (fun t m => front t (List.mem_of_mem_erase m)) ?_ past ?_)
  · rw [← one, ← List.erase_filter]
    exact List.erase_of_not_mem (by simp)
  · unfold BbrSpec.Sender.onTick
    split
    · exact act_due _ _ _
    · rename_i c
      refine .inl ⟨rfl, fun d e => ?_⟩
      have := front d (k.waits e).1
      have : d ≠ src.now.val := fun h => c (h ▸ e)
      omega

/-- **The resend timer runs out.** -/
theorem expires (w : At src host pos a) (k : Known T a pending n s) (later : T ≤ src.now.val) (front : ∀ t ∈ pending, src.now.val ≤ t)
    (due : deadline a.tcp = some src.now.val) (fits : Within s n (timeoutCost s) src.now.val) (pace : Paces (expired s src.now.val) src.now.val)
    (run : scalar.host.bbr.step src host pos .Expiry = ok (.Ok step, host')) :
    let r := s.onTimeout src.now.val
    ∃ o, Done src host pos a none a.table.live 0 none (n + timeoutCost s) r.1 r.2 step host' o ∧ At src host' pos o ∧
      Known src.now.val o (pending ++ added step) (n + timeoutCost s) r.1 := by
  obtain ⟨o, done⟩ := expiry_spec w k.holds k.timed due fits pace run
  refine ⟨o, done, done.at w, ?_⟩
  obtain ⟨one, past⟩ := Ticks.at_ k.ticks later
  refine known_of done (Ticks.after (s := s) front one past ?_)
  have runs : s.tcp.timer = some src.now.val := by rw [k.holds.tcp]; exact due
  rw [onTimeout_eq runs]
  rw [← due_congr (expired_unpaced s src.now.val)]
  exact act_due _ _ _

/-- **An ACK comes.** -/
theorem hears {p : Packet} (w : At src host pos a) (k : Known T a pending n s) (later : T ≤ src.now.val)
    (front : ∀ t ∈ pending, src.now.val ≤ t)
    (good : ∀ header blocks live, Decoded p a.table.live live header blocks →
      let ack := ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩
      Whole.Ack s ack ∧ RateOk s ack src.now.val ∧
      Paces ((judged s ack src.now.val).updateOnAck (heard s ack src.now.val).2 s.checkAppLimited.conn.inflight src.now.val) src.now.val)
    (fits : Within s n (ackCost s) src.now.val)
    (run : scalar.host.bbr.step src host pos (.Feedback p) = ok (.Ok step, host')) :
    ∃ header blocks live o, Decoded p a.table.live live header blocks ∧
      let r := s.onAck (ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩) src.now.val
      Done src host pos a a.tcp.active_timer live 1
        (if a.tcp.highest_ack < a.tcp.total_bytes ∧ o.tcp.highest_ack = a.tcp.total_bytes then some { header with acknowledgment := a.tcp.total_bytes } else none)
        (n + ackCost s) r.1 r.2 step host' o ∧ At src host' pos o ∧
      Known src.now.val o (pending ++ added step) (n + ackCost s) r.1 := by
  obtain ⟨header, blocks, live, o, decoded, done⟩ := feedback_spec w k.holds good fits run
  refine ⟨header, blocks, live, o, decoded, done, done.at w, ?_⟩
  obtain ⟨one, past⟩ := Ticks.at_ k.ticks later
  refine known_of done (Ticks.after (s := s) front one past ?_)
  rw [onAck_eq]
  generalize ackOf ⟨header.acknowledgment, header.echoed_sent_time_ns, p.ecn_marked, blocks⟩ = ack
  rw [← due_congr (ack_unpaced s src.now.val ack (heard s ack src.now.val).2 s.checkAppLimited.conn.inflight)]
  exact act_due _ _ _

end DispatchProof.OnSpec.Bbr
