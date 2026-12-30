import Proof.Round.Code.Tables
import Proof.Round.Multicore
import Proof.Round.RenoRounds
import Proof.Round.SprayTcp.Checks
import Proof.Round.SprayTcp.Run
import Proof.Round.SprayTcp.Entered
import Proof.Round.SprayTcp.Workers2
import Proof.Round.SprayTcp.HostTwo

/-! # The rounds of a concrete run with spraying

`spray_multicore` is a case for `accepted_multicore` with `SPRAY = true`: the accepted image `SprayTcp`, the serial run of two events, the twelve workers that `new_local` starts, and one round.
In the round the host with the sender draws the path choices of its first two packets and starts to send the first one. This packet goes to a switch port in a message, together with its choice, and the worker of
this port merges both. Then `next_horizon` returns no further horizon, because the next event is at 1000 ns and the run stops at 499 ns. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (Handed waitsAt sendsAt seeds)
open LocalProof (home owns fits lined)

namespace DispatchProof.Accept.SprayTcp.Whole

/-! ## The workers at the start -/

/-- The hosts and switch ports start with empty SACK reply tables. -/
theorem ordered_is : SackOrdered compiled := by
  look [SackOrdered, LocalProof.hostRows, LocalProof.portRows, HostArm.optionsOf, SwitchArm.optionsOf]

/-- The packets of an LP: the first packet is at its source. -/
def given (n : image.NodeDescriptor) : List image.PacketDescriptor := if n.id.val = 0 then packets else []

/-- What `new_local` returns for each LP. -/
noncomputable def locals (n : image.NodeDescriptor) : Start.State := match n.id.val with
  | 0 => local0 | 1 => local1 | 2 => local2 | 3 => local3 | 4 => local4 | 5 => local5 | 6 => local6 | 7 => local7 | 8 => local8 | 9 => local9 | 10 => local10 | _ => local11

/-- No worker pins a packet. -/
abbrev none' : image.NodeDescriptor → Nat → Prop := fun _ _ => False

theorem opened_ok {n : image.NodeDescriptor} {ps segments : List image.PacketDescriptor} {x : Start.State} (run : opened n ps segments = ok x) :
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n ps (lit segments) .Summary = ok (.Ok x) := by
  unfold opened at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

theorem starts : ∀ n ∈ compiled.nodes.val, TcpProof.Bank.Reads (TcpProof.Bank.Model.iterator image.PacketDescriptor) (given n) (given n) ∧
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n (given n) (lit (given n)) .Summary = ok (.Ok (locals n)) := by
  intro n mem
  refine ⟨TcpProof.Bank.Model.reads _, ?_⟩
  rw [nodes_is, vec_val] at mem
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact opened_ok local0_eq
  · exact opened_ok local1_eq
  · exact opened_ok local2_eq
  · exact opened_ok local3_eq
  · exact opened_ok local4_eq
  · exact opened_ok local5_eq
  · exact opened_ok local6_eq
  · exact opened_ok local7_eq
  · exact opened_ok local8_eq
  · exact opened_ok local9_eq
  · exact opened_ok local10_eq
  · exact opened_ok local11_eq

theorem handed {left : Nat → Prop} : Handed compiled left given none' fun n => lit (given n) where
  known n _ p here := by
    have : imported compiled = packets := by look [imported, Start.placed, arriving, hostWire, switchWire, isTcpData, port]
    rw [this]; unfold given at here; split at here <;> [exact here; cases here]
  waits := by
    have : ∀ n ∈ compiled.nodes.val, waitsAt compiled n = [] := by
      look [waitsAt, lined, Completion.waitingPackets, Completion.high, home]
    intro n mem q here
    rw [this n mem] at here; cases here
  reason n _ p here := by
    unfold given at here
    split at here <;> [skip; cases here]
    next at' =>
    refine .inr (.inr (.inl ⟨one.event, by rw [events_is, vec_val]; exact List.mem_singleton.mpr rfl, UScalar.eq_of_val_eq at'.symm, .inr (.inl rfl), ?_⟩))
    simp only [packets, List.mem_singleton] at here
    rw [here]; rfl
  brings n _ e listed target _ := by
    rw [events_is, vec_val] at listed
    cases List.mem_singleton.mp listed
    have at' : n.id.val = 0 := (congrArg UScalar.val target).symm
    exact ⟨_, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  pins _ _ _ no := no.elim
  tokens n _ _ h _ v _ p mem kind := by
    rw [packets_is, vec_val] at mem
    simp only [packets, List.mem_singleton] at mem
    rw [mem] at kind; rcases kind with kind | kind | kind <;> cases kind
  hosts _ _ _ _ no := no.elim
  segments := by
    have plain : ∀ f, sacked compiled f = false := RoundProof.Opening.unsacked (by look [image.TcpReceivers.sack])
    have : ∀ n ∈ compiled.nodes.val, n.kind = .Host → given n = seeds compiled n := by
      simp only [seeds, seeding, plain, Bool.not_false, Bool.and_true]
      look [given, isTcpData, owns, LocalProof.hosts, fits]
    intro n mem kind
    rw [lit_val _ (by unfold given; split <;> rfl)]
    exact this n mem kind

/-! ## The round -/

variable (m : FelProof.Live.Mark)

/-- The three events that wait at the end: the timer of the sender, the end of the transmission, and the arrival at the switch port. -/
def timer : event.Event := ⟨⟨1000000000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 12#u64⟩
def ending : event.Event := ⟨⟨1000#u64, 1#u16, 0#u64, 3#u64⟩, 0#u64, .TxComplete, 0#u64⟩
def arrival : event.Event := ⟨⟨1100#u64, 0#u16, 0#u64, 4#u64⟩, 3#u64, .RemoteArrival, 0#u64⟩

theorem first_children : one.children.val = [timer, two.event] := (vec_lit _ rfl).trans rfl
theorem second_children : two.children.val = [ending, arrival] := (vec_lit _ rfl).trans rfl

/-- The start of the transmission and its end are before the timer. -/
theorem order : EventProof.key two.event.key ≤ EventProof.key timer.key ∧ EventProof.key ending.key ≤ EventProof.key timer.key := by decide +kernel

/-- The host after the round. -/
noncomputable def sender : Seat := ⟨{ second.state with packets := second.handed.2 }, [FelProof.Live.project m ending, FelProof.Live.project m timer]⟩

/-- The path choice of the first packet: path 0. -/
def choice : scalar.SprayPacketEntry := ⟨0#u64, 0#u32⟩

/-- The message to the switch port. It has the packet and its path choice. -/
def message : Mail where
  event := arrival
  packet := {
    id := 0#u64, flow := 0#u64, size_bytes := 1000#u64, ecn_marked := false,
    kind := .TcpData { sequence := 0#u64, sent_time_ns := 0#u64, retransmission := false } }
  choice := some choice
  record := none
  option := none

/-- The worker of the host has this choice when it hands the packet over. -/
theorem host_choice : some choice = LocalProof.picked second.state.spray 0 := by
  simp only [second.state]
  change some choice = StoreProof.lookup DispatchProof.Completion.choiceOf (alloc.vec.Vec.val _) 0
  rw [vec_lit _ rfl]; rfl

theorem before_round (n : image.NodeDescriptor) : (Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n).events =
    if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := by
  rw [events_is, vec_val]
  change (here m [FelProof.Live.project m one.event] [] n) = _
  unfold here
  by_cases at' : n.id.val = 0
  · rw [ite_eq_left at', List.filter_cons_of_pos (by simp [FelProof.Live.project, EventProof.wire, one.event, at'])]; rfl
  · rw [ite_eq_right at', List.filter_cons_of_neg (by simp [FelProof.Live.project, EventProof.wire, one.event, Ne.symm at'])]; rfl

/-- **The host with the sender handles its two events before the horizon**, and sends one message. -/
theorem host_turns : Turns m false true false 101 (fun _ => False) one.node ⟨local0, [FelProof.Live.project m one.event]⟩ ([] ++ ([message] ++ [])) (sender m) := by
  refine .turn (a := one.event) (y := ⟨first.state, [FelProof.Live.project m two.event, FelProof.Live.project m timer]⟩) (by decide)
    ⟨first.after, first.after, first.state, none, one.node, one.children.val, rfl,
      ⟨⟨one.handler, first.children, one.target_eq, ⟨_, first.shown_eq⟩, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩,
      .inr ⟨id, rfl, rfl⟩, ?_, .nil _, ?_⟩
    (.turn (a := two.event) (y := sender m) (by decide)
      ⟨second.after, second.after, (sender m).state, none, two.node, two.children.val, rfl,
        ⟨⟨two.handler, second.children, two.target_eq, ⟨_, second.shown_eq⟩, rfl⟩, fun f h => by rw [List.mem_singleton.mp h]; rfl⟩,
        .inr ⟨id, rfl, rfl⟩, ?_, .keep rfl rfl (.nil _), ?_⟩
      (.over ?_))
  · have : (one.children.val.filter fun b => b.target ≠ one.node.id) = [] := by rw [first_children]; rfl
    rw [this]; exact .nil _
  · have own : (one.children.val.filter fun b => b.target = one.node.id) = [timer, two.event] := by rw [first_children]; rfl
    have none' : first.after.superseded_timers.val = [] := by simp [first.after, vec_lit]
    rw [own, none', settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m two.event) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m two.event).key ≤ (FelProof.Live.project m timer).key from order.1)]
  · have : (two.children.val.filter fun b => b.target ≠ one.node.id) = [arrival] := by rw [second_children]; rfl
    rw [this]
    exact .cons second.handed_eq (fun _ => host_choice) (.nil _)
  · have own : (two.children.val.filter fun b => b.target = one.node.id) = [ending] := by rw [second_children]; rfl
    have none' : second.after.superseded_timers.val = [] := by simp [second.after, vec_lit]
    rw [own, none', settle, List.erase_cons_head]
    change _ = insertEvent (FelProof.Live.project m ending) [FelProof.Live.project m timer]
    rw [insertEvent, ite_eq_left (show (FelProof.Live.project m ending).key ≤ (FelProof.Live.project m timer).key from order.2)]; rfl
  · intro e mem
    simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, ending, timer]

/-- An LP without an event has nothing to do before the horizon. -/
theorem quiet_turns {n : image.NodeDescriptor} (other : n.id.val ≠ 0) :
    Turns m false true false 101 (fun _ => False) n (Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) []
      (Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals n) := by
  refine .over fun e mem => ?_
  rw [before_round, ite_eq_right other] at mem; cases mem

/-- The switch port that gets the packet: the first link of path 0. -/
def port3 : image.NodeDescriptor := ⟨3#u64, .Switch, 1#u32⟩

theorem all_nodes : compiled.nodes.val = [one.node, ⟨1#u64, .Host, 1#u32⟩, ⟨2#u64, .Switch, 0#u32⟩, port3, ⟨4#u64, .Switch, 2#u32⟩, ⟨5#u64, .Switch, 3#u32⟩, ⟨6#u64, .Switch, 4#u32⟩, ⟨7#u64, .Switch, 5#u32⟩, ⟨8#u64, .Switch, 6#u32⟩, ⟨9#u64, .Switch, 7#u32⟩, ⟨10#u64, .Switch, 8#u32⟩, ⟨11#u64, .Switch, 9#u32⟩] := by
  rw [nodes_is, vec_val]; rfl

/-- `next_horizon` for the reports before the round and after it. -/
theorem first_horizon : cpu.next_horizon (lit [some 0#u64]) (some 101#u64) 500#u128 = ok (some (0#u64, 101#u128)) := by
  obtain ⟨r, run, none', some'⟩ := HorizonProof.next_horizon_refines (lit [some 0#u64]) (some 101#u64) 500#u128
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
theorem no_horizon : cpu.next_horizon (lit [some 1000#u64]) (some 101#u64) 500#u128 = ok none := by
  obtain ⟨r, run, none', _⟩ := HorizonProof.next_horizon_refines (lit [some 1000#u64]) (some 101#u64) 500#u128
  rw [lit_val _ rfl] at none'
  rw [run, none'.mpr fun t mem => by rw [Option.some.inj (List.mem_singleton.mp mem)]; decide]

open Classical in
/-- **The workers make one round**, and then no horizon is left. -/
theorem one_round : ∃ w, Rounds m false true compiled.nodes.val none' (some 101#u64) 500#u128
    (Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals) w := by
  generalize start' : Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals = x
  have pending : ∀ n, (x n).events = if n.id.val = 0 then [FelProof.Live.project m one.event] else [] := fun n => by rw [← start']; exact before_round m n
  have states : ∀ n, (x n).state = locals n := fun n => by rw [← start']; rfl
  have host : x one.node = ⟨local0, [FelProof.Live.project m one.event]⟩ := by
    have a := states one.node; have b := pending one.node
    generalize x one.node = s at a b
    cases s; simp only at a b; subst a; subst b; rfl
  obtain ⟨l', puts⟩ := Reno.Whole.enters (l := chosen3) rfl message.packet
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
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exact absurd zero (by decide))
      subst this
      rw [host]; exact host_turns m
    · have quiet := quiet_turns m zero
      rw [start'] at quiet
      simp only [y, fs, ite_eq_right zero]
      have flag' : RoundProof.flag false (x n).state = false := by
        rw [states]
        rw [all_nodes] at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [flag']; exact quiet
  · refine .more (n := port3) (fs := [message]) (rest := []) (y := ⟨l', [FelProof.Live.project m arrival]⟩) (.refl _) (by rw [all_nodes]; simp) (fun f mem => by rw [List.mem_singleton.mp mem]; rfl) ?_ .done
    have at3 : y port3 = ⟨local3, []⟩ := by
      have a := states port3; have b := pending port3
      change x port3 = _
      generalize x port3 = s at a b
      cases s; simp only at a b; subst a; subst b; rfl
    rw [at3]
    exact ⟨[], local3, [], local3, .refl _, .nil _, .refl _, .nil _,
      [choice], chosen3, .refl _, .cons (RoundCode.picks chosen3_eq) (.nil _), .cons puts (.nil _)⟩
  · intro t mem
    rw [lit_val _ rfl] at mem
    cases Option.some.inj (List.mem_singleton.mp mem)
    have same : z one.node = sender m := by
      have other : one.node ≠ port3 := fun h => absurd (congrArg (·.id.val) h) (by decide)
      simp only [z, Function.update_of_ne other, y]
      rfl
    exact ⟨FelProof.Live.project m ending, List.mem_flatMap.mpr ⟨one.node, by rw [all_nodes]; exact List.mem_cons_self, by rw [same]; exact List.mem_cons_self⟩, rfl⟩
  · intro e mem
    refine ⟨1000#u64, by rw [lit_val _ rfl]; exact List.mem_singleton.mpr rfl, ?_⟩
    obtain ⟨n, inside, mem⟩ := List.mem_flatMap.mp mem
    by_cases three : n = port3
    · subst three
      simp only [z, Function.update_self, List.mem_singleton] at mem
      rw [mem]; simp [FelProof.Live.project, EventProof.wire, EventProof.key, arrival]
    · simp only [z, Function.update_of_ne three, y] at mem
      split at mem
      · simp only [sender, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [FelProof.Live.project, EventProof.wire, EventProof.key, ending, timer]
      · next zero => rw [pending, ite_eq_right zero] at mem; cases mem

/-- **A case for `accepted_multicore`**: all its premises hold for this run, so after the round the workers together have the last state of the serial engine. -/
theorem spray_multicore :
    let r := (launch false compiled 500#u64 start.state log (SPRAY := true)).setting
    ∃ w after, Rounds r.c.marks false true compiled.nodes.val none' (some 101#u64) 500#u128
        (Opening.seated r.c.marks (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project r.c.marks))) locals) w ∧
      RoundProof.Point r two.out two.state two.state after [] ∧ Whole r.c.marks (Left r) none' (start.state, locals) two.state after.pending [] w := by
  intro r
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  have started : Start.Starts compiled .Summary start.state := new_starts new
  obtain ⟨w, rounds⟩ := one_round r.c.marks
  obtain ⟨calls, memory⟩ := ran (marking compiled start.state log)
  let _ : Ord FelProof.Live.Lists.L := ⟨fun _ _ => .eq⟩
  obtain ⟨after, point, whole⟩ := accepted_multicore accepts ordered_is new (checks.driven accepts) (checks.agree accepts) rfl
    (started_up (HPCC := false) (SPRAY := true) (SWIFT := false) (horizon := 500#u64) (log := log) started start.out_eq)
    calls memory starts handed (fun t cut => by cases cut; decide) (delay := some 101#u64) (stop := 500#u128) (by rw [channels_is]; rfl) rfl rounds
  exact ⟨w, after, rounds, point, whole⟩

end DispatchProof.Accept.SprayTcp.Whole
