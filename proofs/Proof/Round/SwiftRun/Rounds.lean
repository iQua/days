import Proof.Round.SwiftRun.HostTwo
import Proof.Round.SwiftRun.Run

/-! # The rounds of a concrete run with Swift

`swift_multicore` is a case for `accepted_multicore` with `SWIFT = true`: the accepted image of [SwiftShort.lean](../../Accept/Images/SwiftShort.lean), the serial run of two events, the six workers
that `new_local` starts, and one round. In the round the host handles the pacing timer of its Swift sender with the shipped handlers for Swift. The timer packet is pinned, so the worker puts it back.
Then the host starts to send the first Swift packet, which goes to a switch port in a message, and the worker of this port merges it. After the round `next_horizon` returns no further horizon,
because the next event is at 1000 ns and the run stops at 499 ns. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (Handed seated waitsAt sendsAt seeds)
open LocalProof (home owns fits lined)

namespace DispatchProof.Accept.Swift.Whole

/-! ## The workers at the start -/

/-- The packets of an LP: the host with the sender has the one of its pacing timer, and the host with the receiver the one of its drain timer. -/
def given (n : image.NodeDescriptor) : List image.PacketDescriptor := if n.id.val = 0 then [packets[0]] else if n.id.val = 1 then [packets[1]] else []

/-- What `new_local` returns for each LP. -/
noncomputable def locals (n : image.NodeDescriptor) : Start.State := match n.id.val with
  | 0 => local0 | 1 => local1 | 2 => local2 | 3 => local3 | 4 => local4 | _ => local5

/-- Each host pins its timer packet. -/
abbrev pins : image.NodeDescriptor → Nat → Prop := fun n q => n.id.val = 0 ∧ q = 0 ∨ n.id.val = 1 ∧ q = 1

theorem opened_ok {n : image.NodeDescriptor} {ps : List image.PacketDescriptor} {x : Start.State} (run : opened n ps = ok x) :
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n ps (lit []) .Summary = ok (.Ok x) := by
  unfold opened at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

theorem starts : ∀ n ∈ compiled.nodes.val, TcpProof.Bank.Reads (TcpProof.Bank.Model.iterator image.PacketDescriptor) (given n) (given n) ∧ (given n).length ≤ 2 ^ 30 ∧
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n (given n) (lit []) .Summary = ok (.Ok (locals n)) := by
  intro n mem
  refine ⟨TcpProof.Bank.Model.reads _, ?_, ?_⟩
  · unfold given; split <;> [skip; split] <;> simp
  rw [nodes_is, vec_val] at mem
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact opened_ok local0_eq
  · exact opened_ok local1_eq
  · exact opened_ok local2_eq
  · exact opened_ok local3_eq
  · exact opened_ok local4_eq
  · exact opened_ok local5_eq

/-- Both timer packets go nowhere, so the serial engine keeps them for the whole run. -/
theorem loose : ∀ q ∈ packets, q ∈ imported compiled ∧ Loose compiled q := by
  intro q mem
  simp only [packets, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
  all_goals look [imported, isTcpData, heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held, HostArm.kindOf, Deferred]

theorem handed {left : Nat → Prop} (stays : ∀ p ∈ imported compiled, (left p.id.val ↔ Loose compiled p)) : Handed compiled left given pins fun _ => lit [] where
  known n _ p here := by
    refine (loose p ?_).1
    unfold given at here
    split at here <;> [skip; split at here]
    · rw [List.mem_singleton.mp here]; exact List.getElem_mem _
    · rw [List.mem_singleton.mp here]; exact List.getElem_mem _
    · cases here
  waits := by
    have : ∀ n ∈ compiled.nodes.val, waitsAt compiled n = [] := by look [waitsAt, lined, home]
    intro n mem q here
    rw [this n mem] at here; cases here
  reason n _ p here := by
    refine .inr (.inr (.inr ?_))
    unfold given at here
    split at here <;> [skip; split at here]
    next at' => rw [List.mem_singleton.mp here]; exact .inl ⟨at', rfl⟩
    next at' => rw [List.mem_singleton.mp here]; exact .inr ⟨at', rfl⟩
    next => cases here
  brings n _ e listed target _ := by
    rw [events_is, vec_val] at listed
    cases List.mem_singleton.mp listed
    have at' : n.id.val = 0 := (congrArg UScalar.val target).symm
    exact ⟨_, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  pins n _ q pinned := by
    rcases pinned with ⟨at', rfl⟩ | ⟨at', rfl⟩
    · have := loose packets[0] (List.getElem_mem _)
      exact ⟨(stays _ this.1).mpr this.2, _, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
    · have := loose packets[1] (List.getElem_mem _)
      exact ⟨(stays _ this.1).mpr this.2, _, by unfold given; rw [ite_eq_right (by omega), ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  tokens := by
    look [Paces]
  hosts on := by rw [spray_is] at on; cases on
  segments := by
    have : ∀ n ∈ compiled.nodes.val, n.kind = .Host → [] = seeds compiled n := by
      look [seeds, isTcpData, owns, LocalProof.hosts, fits]
    intro n mem kind
    rw [lit_val _ rfl]
    exact this n mem kind

/-! ## The round -/

variable (m : FelProof.Live.Mark)

/-- The three events that wait at the end: the timer of the sender, the end of the transmission, and the arrival at the switch port. -/
def timer : event.Event := ⟨⟨50000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 0#u64⟩
def ending : event.Event := ⟨⟨1000#u64, 1#u16, 0#u64, 3#u64⟩, 0#u64, .TxComplete, 6#u64⟩
def arrival : event.Event := ⟨⟨1000#u64, 0#u16, 0#u64, 4#u64⟩, 3#u64, .RemoteArrival, 6#u64⟩

theorem first_children : one.children.val = [timer, two.event] := (vec_lit _ rfl).trans rfl
theorem second_children : two.children.val = [ending, arrival] := (vec_lit _ rfl).trans rfl

/-- The start of the transmission and its end are before the timer. -/
theorem order : EventProof.key two.event.key ≤ EventProof.key timer.key ∧ EventProof.key ending.key ≤ EventProof.key timer.key := by decide +kernel

/-- The host after the round. -/
noncomputable def sender : Seat := ⟨{ second.state with packets := second.handed.2 }, [FelProof.Live.project m ending, FelProof.Live.project m timer]⟩

/-- The message to the switch port. The host has marked the packet as departed. -/
def message : Mail := ⟨arrival, ⟨6#u64, 0#u64, 1000#u64, false, .SwiftData { psn := 0#u64, t1_ns := 0#u64, retransmission := false, departed := true }⟩, none, none⟩

theorem before_round (n : image.NodeDescriptor) : (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n).events =
    if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := by
  rw [events_is, vec_val]
  change (here m [FelProof.Live.project m one.event] [] n) = _
  unfold here
  by_cases at' : n.id.val = 0
  · rw [ite_eq_left at', List.filter_cons_of_pos (by simp [FelProof.Live.project, EventProof.wire, one.event, at'])]; rfl
  · rw [ite_eq_right at', List.filter_cons_of_neg (by simp [FelProof.Live.project, EventProof.wire, one.event, Ne.symm at'])]; rfl

/-- A worker that has a packet keeps its copy when the packet enters again. -/
theorem puts_back {l : Start.State} {d : image.PacketDescriptor} (there : SwitchArm.packets l d.id.val ≠ none) : Puts l l d :=
  ⟨l.packets, rfl, fun inv => ⟨inv, fun q => by rw [ite_eq_right (fun h : q = d.id.val ∧ _ => there (h.1 ▸ h.2))]⟩⟩

/-- The packet of the pacing timer is in the table of the host, before the handler runs and after it. -/
theorem timer_kept : (∃ y, SwitchArm.packets local0 0 = some y ∧ y.descriptor = packets[0]) ∧ SwitchArm.packets first.after 0 ≠ none := by
  constructor <;>
    simp [SwitchArm.packets, StoreProof.specOf, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, StoreProof.entryOf, local0, first.after, vec_lit, packets]

/-- **The host with the Swift sender handles its two events before the horizon** with the handlers for Swift, and sends one message. -/
theorem host_turns : Turns m false false true 64 (pins one.node) one.node ⟨local0, [FelProof.Live.project m one.event]⟩ ([] ++ ([message] ++ [])) (sender m) := by
  refine .turn (a := one.event) (y := ⟨first.state, [FelProof.Live.project m two.event, FelProof.Live.project m timer]⟩) (by decide)
    ⟨first.after, first.after, some 0#u64, one.node, one.children.val, rfl,
      ⟨⟨one.handler, first.children, one.target_eq, first.shown_eq, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩,
      .inl ⟨.inl ⟨rfl, rfl⟩, packets[0], rfl, fun _ => timer_kept.1, puts_back timer_kept.2⟩, ?_, ?_⟩
    (.turn (a := two.event) (y := sender m) (by decide)
      ⟨second.after, second.after, none, two.node, two.children.val, rfl,
        ⟨⟨two.handler, second.children, two.target_eq, second.shown_eq, rfl⟩, fun f h => by rw [List.mem_singleton.mp h]; rfl⟩, .inr ⟨?free, rfl, rfl⟩, ?_, ?_⟩
      (.over ?_))
  case free => rintro (⟨_, no⟩ | ⟨no, _⟩) <;> cases no
  · have : (one.children.val.filter fun b => b.target ≠ one.node.id) = [] := by rw [first_children]; rfl
    rw [this]; exact .nil _
  · have own : (one.children.val.filter fun b => b.target = one.node.id) = [timer, two.event] := by rw [first_children]; rfl
    have none' : first.after.superseded_timers.val = [] := by simp [first.after, vec_lit]
    rw [own, none', settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m two.event) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m two.event).key ≤ (FelProof.Live.project m timer).key from order.1)]
  · have : (two.children.val.filter fun b => b.target ≠ one.node.id) = [arrival] := by rw [second_children]; rfl
    rw [this]
    exact .cons second.handed_eq rfl (.nil _)
  · have own : (two.children.val.filter fun b => b.target = one.node.id) = [ending] := by rw [second_children]; rfl
    have none' : second.after.superseded_timers.val = [] := by simp [second.after, vec_lit]
    rw [own, none', settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m ending) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m ending).key ≤ (FelProof.Live.project m timer).key from order.2)]; rfl
  · intro e mem
    simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, ending, timer]

/-- An LP without an event has nothing to do before the horizon. -/
theorem quiet_turns {n : image.NodeDescriptor} (W : Bool) (other : n.id.val ≠ 0) :
    Turns m false false W 64 (pins n) n (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) []
      (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) := by
  refine .over fun e mem => ?_
  rw [before_round, ite_eq_right other] at mem; cases mem

/-- The switch port that gets the packet. -/
def port3 : image.NodeDescriptor := ⟨3#u64, .Switch, 1#u32⟩

theorem all_nodes : compiled.nodes.val = [one.node, ⟨1#u64, .Host, 1#u32⟩, ⟨2#u64, .Switch, 0#u32⟩, port3, ⟨4#u64, .Switch, 2#u32⟩, ⟨5#u64, .Switch, 3#u32⟩] := by
  rw [nodes_is, vec_val]; rfl

/-- `next_horizon` for the reports before the round and after it. -/
theorem first_horizon : cpu.next_horizon (lit [some 0#u64]) (some 64#u64) 500#u128 = ok (some (0#u64, 64#u128)) := by
  obtain ⟨r, run, none', some'⟩ := HorizonProof.next_horizon_refines (lit [some 0#u64]) (some 64#u64) 500#u128
  rw [lit_val _ rfl] at none' some'
  cases r with
  | none => exact absurd (none'.mp rfl 0#u64 (List.mem_singleton.mpr rfl)) (by decide)
  | some r =>
    obtain ⟨first, horizon⟩ := r
    obtain ⟨least, is⟩ := some' first horizon rfl
    have zero : first = 0#u64 := by simpa using least.1
    subst zero
    rw [run]
    exact congrArg (fun h => ok (some (0#u64, h))) (UScalar.eq_of_val_eq (is.trans (by simp [HorizonProof.horizonFrom])))
theorem no_horizon : cpu.next_horizon (lit [some 1000#u64]) (some 64#u64) 500#u128 = ok none := by
  obtain ⟨r, run, none', _⟩ := HorizonProof.next_horizon_refines (lit [some 1000#u64]) (some 64#u64) 500#u128
  rw [lit_val _ rfl] at none'
  rw [run, none'.mpr fun t mem => by rw [Option.some.inj (List.mem_singleton.mp mem)]; decide]

open Classical in
/-- **The workers make one round**, and then no horizon is left. -/
theorem one_round : ∃ w, Rounds m false false compiled.nodes.val pins (some 64#u64) 500#u128
    (seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals) w := by
  generalize start' : seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals = x
  have pending : ∀ n, (x n).events = if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := fun n => by rw [← start']; exact before_round m n
  have states : ∀ n, (x n).state = locals n := fun n => by rw [← start']; rfl
  have host : x one.node = ⟨local0, [FelProof.Live.project m one.event]⟩ := by
    have a := states one.node; have b := pending one.node
    generalize x one.node = s at a b
    cases s; simp only at a b; subst a; subst b; rfl
  obtain ⟨l', puts⟩ := Reno.Whole.enters (l := local3) rfl message.packet
  let y : image.NodeDescriptor → Seat := fun n => if n.id.val = 0 then sender m else x n
  let z : image.NodeDescriptor → Seat := Function.update y port3 ⟨l', [FelProof.Live.project m arrival]⟩
  let fs : image.NodeDescriptor → List Mail := fun n => if n.id.val = 0 then [message] else []
  have mail : compiled.nodes.val.flatMap fs = [message] := by rw [all_nodes]; rfl
  refine ⟨z, .round (y := y) (z := z) (fs := fs) (minima := lit [some 0#u64]) ⟨?_, ?_⟩ first_horizon (fun n mem => ?_) (mail ▸ ?_)
    (.over (minima := lit [some 1000#u64]) ⟨?_, ?_⟩ no_horizon)⟩
  · intro t mem
    rw [lit_val _ rfl] at mem
    cases Option.some.inj (List.mem_singleton.mp mem)
    exact ⟨_, List.mem_flatMap.mpr ⟨one.node, by rw [all_nodes]; exact List.mem_cons_self, by rw [host]; exact List.mem_singleton.mpr rfl⟩, rfl⟩
  · intro e _
    exact ⟨0#u64, by rw [lit_val _ rfl]; exact List.mem_singleton.mpr rfl, Nat.zero_le _⟩
  · by_cases zero : n.id.val = 0
    · have : n = one.node := by
        rw [all_nodes] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exact absurd zero (by decide))
      subst this
      rw [host, show RoundProof.flag false local0 = true from rfl]; exact host_turns m
    · simp only [y, fs, ite_eq_right zero]
      have quiet := quiet_turns m (RoundProof.flag false (x n).state) zero
      rwa [start'] at quiet
  · refine .more (n := port3) (fs := [message]) (rest := []) (y := ⟨l', [FelProof.Live.project m arrival]⟩) (.refl _) (by rw [all_nodes]; simp) (fun f mem => by rw [List.mem_singleton.mp mem]; rfl) ?_ .done
    have at3 : y port3 = ⟨local3, []⟩ := by
      have a := states port3; have b := pending port3
      change x port3 = _
      generalize x port3 = s at a b
      cases s; simp only at a b; subst a; subst b; rfl
    rw [at3]
    exact ⟨[], local3, .refl _, .nil _, [], local3, .refl _, .nil _, .cons puts (.nil _)⟩
  · intro t mem
    rw [lit_val _ rfl] at mem
    cases Option.some.inj (List.mem_singleton.mp mem)
    exact ⟨FelProof.Live.project m arrival, List.mem_flatMap.mpr ⟨port3, by rw [all_nodes]; simp, by simp [z]⟩, rfl⟩
  · intro e mem
    refine ⟨1000#u64, by rw [lit_val _ rfl]; exact List.mem_singleton.mpr rfl, ?_⟩
    obtain ⟨n, inside, mem⟩ := List.mem_flatMap.mp mem
    by_cases three : n = port3
    · subst three
      simp only [z, Function.update_self, List.mem_singleton] at mem
      rw [mem]; exact Nat.le_refl _
    · simp only [z, Function.update_of_ne three, y] at mem
      split at mem
      · simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, ending, timer]
      · next zero => rw [pending, ite_eq_right zero] at mem; cases mem

/-- **A case for `accepted_multicore` with Swift**: all its premises hold for this run, so after the round the workers together have the last state of the serial engine. -/
theorem swift_multicore :
    let r := (launch true compiled 500#u64 start.state log).setting
    ∃ w after, Rounds r.c.marks false false compiled.nodes.val pins (some 64#u64) 500#u128
        (seated r.c.marks (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project r.c.marks))) locals) w ∧
      RoundProof.Point r two.out two.state two.state after [] ∧ Whole r.c.marks (Left r) pins (start.state, locals) two.state after.pending [] w := by
  intro r
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  have small := checks.packets
  have wire := checks.placed
  have started : Start.Starts compiled .Summary start.state := new_starts small wire new
  obtain ⟨w, rounds⟩ := one_round r.c.marks
  obtain ⟨calls, memory⟩ := ran (marking compiled start.state log)
  let _ : Ord FelProof.Live.Lists.L := ⟨fun _ _ => .eq⟩
  obtain ⟨_, V⟩ := SetupProof.passed_of accepts
  have stays : ∀ p ∈ imported compiled, (Left r p.id.val ↔ Loose compiled p) := fun p mem => V.spare_iff (l := launch true compiled 500#u64 start.state log) started mem
  obtain ⟨after, point, whole⟩ := accepted_multicore accepts small wire new (checks.driven accepts) (checks.agree accepts) rfl
    (checks.fallback (HPCC := false) (SPRAY := false) (SWIFT := true) (horizon := 500#u64) (x := start.state) (log := log)) (started_up (HPCC := false) (SPRAY := false) (SWIFT := true) (horizon := 500#u64) (log := log) started start.out_eq)
    calls memory starts (handed stays) (fun on => by rw [spray_is] at on; cases on) (fun t cut => by cases cut; decide) (delay := some 64#u64) (stop := 500#u128) (by rw [channels_is]; rfl) rfl rounds
  exact ⟨w, after, rounds, point, whole⟩

end DispatchProof.Accept.Swift.Whole
