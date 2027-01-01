import Proof.Round.SackShort.Open

/-! # The source hands one packet to the switch -/

open DispatchProof.Accept.Reno.Whole (timer ending arrival port3 message)
open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (seated)

namespace DispatchProof.Accept.SackShort

/-! ## The round -/

variable (m : FelProof.Live.Mark)

theorem first_children : one.children.val = [timer, two.event] := (vec_lit _ rfl).trans rfl
theorem second_children : two.children.val = [ending, arrival] := (vec_lit _ rfl).trans rfl

/-- The start of the transmission and its end are before the timer. -/
theorem order : EventProof.key two.event.key ≤ EventProof.key timer.key ∧ EventProof.key ending.key ≤ EventProof.key timer.key := by decide +kernel

/-- The host after the round. -/
noncomputable def sender : Seat := ⟨{ second.state with packets := second.handed.2 }, [FelProof.Live.project m ending, FelProof.Live.project m timer]⟩

theorem before_round (n : image.NodeDescriptor) : (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n).events =
    if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := by
  rw [events_is, vec_val]
  change (here m [FelProof.Live.project m one.event] [] n) = _
  unfold here
  by_cases at' : n.id.val = 0
  · rw [ite_eq_left at', List.filter_cons_of_pos (by simp [FelProof.Live.project, EventProof.wire, one.event, at'])]; rfl
  · rw [ite_eq_right at', List.filter_cons_of_neg (by simp [FelProof.Live.project, EventProof.wire, one.event, Ne.symm at'])]; rfl

/-- **The host with the sender handles its two events before the horizon**, and sends one message. -/
theorem host_turns : Turns m false false false true 1 (fun _ => False) one.node ⟨local0, [FelProof.Live.project m one.event]⟩ ([] ++ ([message] ++ [])) (sender m) := by
  refine .turn (a := one.event) (y := ⟨first.state, [FelProof.Live.project m two.event, FelProof.Live.project m timer]⟩) (by decide)
    ⟨first.after, first.after, first.state, none, one.node, one.children.val, rfl,
      ⟨⟨one.handler, first.children, one.target_eq, ⟨_, first.shown_eq⟩, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩, .inr ⟨id, rfl, rfl⟩, ?_, .nil _, ?_⟩
    (.turn (a := two.event) (y := sender m) (by decide)
      ⟨second.after, second.after, (sender m).state, none, two.node, two.children.val, rfl,
        ⟨⟨two.handler, second.children, two.target_eq, ⟨_, second.shown_eq⟩, rfl⟩, fun f h => by rw [List.mem_singleton.mp h]; rfl⟩, .inr ⟨id, rfl, rfl⟩, ?_, .keep rfl rfl (.nil _), ?_⟩
      (.over ?_))
  · have : (one.children.val.filter fun b => b.target ≠ one.node.id) = [] := by rw [first_children]; rfl
    rw [this]; exact .nil _
  · have own : (one.children.val.filter fun b => b.target = one.node.id) = [timer, two.event] := by rw [first_children]; rfl
    have none' : first.after.superseded_timers.val = [] := by simp [first.after, vec_lit]
    rw [own, none', RoundProof.settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m two.event) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m two.event).key ≤ (FelProof.Live.project m timer).key from order.1)]
  · have : (two.children.val.filter fun b => b.target ≠ one.node.id) = [arrival] := by rw [second_children]; rfl
    rw [this]
    exact .cons second.handed_eq rfl (.nil _)
  · have own : (two.children.val.filter fun b => b.target = one.node.id) = [ending] := by rw [second_children]; rfl
    have none' : second.after.superseded_timers.val = [] := by simp [second.after, vec_lit]
    rw [own, none', RoundProof.settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m ending) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m ending).key ≤ (FelProof.Live.project m timer).key from order.2)]; rfl
  · intro e mem
    simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, Reno.Whole.ending, Reno.Whole.timer]

/-- An LP without an event has nothing to do before the horizon. -/
theorem quiet_turns {n : image.NodeDescriptor} (other : n.id.val ≠ 0) :
    Turns m false false false true 1 (fun _ => False) n (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) []
      (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) := by
  refine .over fun e mem => ?_
  rw [before_round, ite_eq_right other] at mem; cases mem

theorem all_nodes : compiled.nodes.val = [one.node, ⟨1#u64, .Host, 1#u32⟩, ⟨2#u64, .Switch, 0#u32⟩, port3, ⟨4#u64, .Switch, 2#u32⟩, ⟨5#u64, .Switch, 3#u32⟩] := by
  rw [nodes_is, vec_val]; rfl


end DispatchProof.Accept.SackShort
