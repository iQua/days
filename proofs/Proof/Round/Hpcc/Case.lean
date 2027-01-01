import Proof.Round.Multicore
import Proof.Round.Setup.Timers
import Proof.Round.Threads.Case
import Proof.Round.Hpcc.Checks
import Proof.Round.Hpcc.Leader
import Proof.Round.Hpcc.Serial

/-! # The rounds of a concrete run with HPCC

`hpcc_multicore` is a case for `accepted_multicore` with `HPCC = true`, and for `ThreadCode.threads`: an accepted image, the serial run of six events, the six LPs that `new_local` starts, two workers and
the coordinator. The shipped loops of the three threads run, and what they send and receive agrees. In the second round port 3 starts to send a packet and makes a telemetry record for port 4. The record
goes through a batch to the other worker, and this worker installs it at the barrier (`record_travels`). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open RoundProof
open RoundProof.Opening (Handed waitsAt sendsAt seeds)
open LocalProof (home owns fits lined)
open RoundCase (v)
open ThreadCase (desk leads each both)

namespace DispatchProof.Accept.Hpcc.Whole

/-! ## The workers at the start -/

/-- The packets of an LP: the timer packet of the queue pair is at its sender. -/
def given (n : image.NodeDescriptor) : List image.PacketDescriptor := if n.id.val = 0 then packets else []

/-- What `new_local` returns for each LP. -/
noncomputable def locals (n : image.NodeDescriptor) : Start.State := match n.id.val with
  | 0 => local0 | 1 => local1 | 2 => local2 | 3 => local3 | 4 => local4 | _ => local5

/-- The worker of host 0 pins the timer packet. -/
def pinned' (n : image.NodeDescriptor) (q : Nat) : Prop := n.id.val = 0 ∧ q = 0

theorem opened_ok {n : image.NodeDescriptor} {ps segments : List image.PacketDescriptor} {x : Start.State} (run : opened n ps segments = ok x) :
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n ps (lit segments) .Summary = ok (.Ok x) := by
  unfold opened at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

theorem all_nodes : compiled.nodes.val = nodes := by rw [nodes_is, vec_val]

theorem starts : ∀ n ∈ compiled.nodes.val, TcpProof.Bank.Reads (TcpProof.Bank.Model.iterator image.PacketDescriptor) (given n) (given n) ∧
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n (given n) (lit []) .Summary = ok (.Ok (locals n)) := by
  intro n mem
  refine ⟨TcpProof.Bank.Model.reads _, ?_⟩
  rw [all_nodes] at mem
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact opened_ok local0_eq
  · exact opened_ok local1_eq
  · exact opened_ok local2_eq
  · exact opened_ok local3_eq
  · exact opened_ok local4_eq
  · exact opened_ok local5_eq

/-- The timer packet of the queue pair. -/
def timer : image.PacketDescriptor := ⟨0#u64, 0#u64, 0#u64, false, .HpccPacingTimer⟩

theorem stored : imported compiled = packets := by look [imported, Start.placed, arriving, hostWire, switchWire, isTcpData, port]
theorem given_is {n : image.NodeDescriptor} {p : image.PacketDescriptor} (here : p ∈ given n) : n.id.val = 0 ∧ p = timer := by
  unfold given at here
  split at here <;> [skip; cases here]
  next at' => exact ⟨at', by simpa [packets, timer] using here⟩

/-- The timer packet goes nowhere: the tick has its id, but the packet is no segment that waits for its pacing. -/
theorem timer_loose : Loose compiled timer := by
  refine ⟨?_, fun e listed kind => ?_⟩
  · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, timer]
  · rw [events_is, vec_val] at listed
    cases List.mem_singleton.mp listed
    rcases kind with h | h | ⟨_, h | h⟩ <;> cases h

theorem handed {left : Nat → Prop} (stays : left 0) : Handed compiled left given pinned' fun _ => lit [] where
  known n _ p here := by rw [stored, (given_is here).2]; exact List.mem_singleton.mpr rfl
  waits := by
    have : ∀ n ∈ compiled.nodes.val, waitsAt compiled n = [] := by look [waitsAt, lined, home]
    intro n mem q here
    rw [this n mem] at here; cases here
  reason n _ p here := .inr (.inr (.inr ⟨(given_is here).1, by rw [(given_is here).2]; rfl⟩))
  brings n _ e listed target _ := by
    rw [events_is, vec_val] at listed
    cases List.mem_singleton.mp listed
    have at' : n.id.val = 0 := (congrArg UScalar.val target).symm
    exact ⟨_, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  pins n _ q pin := by
    obtain ⟨at', rfl⟩ := pin
    exact ⟨stays, timer, by unfold given; rw [ite_eq_left at']; exact List.mem_singleton.mpr rfl, rfl⟩
  tokens n mem host h at' v inside p listed kind flow := by
    have : ∀ n ∈ compiled.nodes.val, n.kind = .Host → n.id.val ≠ 0 → ∀ h, compiled.host_states.val[n.state_slot.val]? = some h → h.generators.val = [] := by
      rw [hosts_is, vec_val]; look [hosts]
    rw [packets_is, vec_val] at listed
    refine ⟨Classical.not_not.mp fun other => ?_, by rw [List.mem_singleton.mp listed]; rfl⟩
    rw [this n mem host other h at'] at inside; cases inside
  hosts on := by cases on
  segments := by
    have : ∀ n ∈ compiled.nodes.val, n.kind = .Host → [] = seeds compiled n := by look [seeds, seeding, isTcpData, owns, LocalProof.hosts, LocalProof.fits]
    intro n mem kind
    rw [lit_val _ rfl]; exact this n mem kind

/-! ## The threads -/

variable (m : FelProof.Live.Mark)

/-- The LPs of the workers at the start, with the events of the image. -/
noncomputable abbrev seats : image.NodeDescriptor → Seat := Opening.seated m (canonicalizeEvents (compiled.initial_events.val.map (FelProof.Live.project m))) locals

theorem before_round (n : image.NodeDescriptor) : (seats m n).events = if n.id.val = 0 then [FelProof.Live.project m tick] else [] := by
  unfold seats
  rw [events_is, vec_val]
  change (here m [FelProof.Live.project m tick] [] n) = _
  unfold here
  by_cases at' : n.id.val = 0
  · rw [ite_eq_left at', List.filter_cons_of_pos (by simp [FelProof.Live.project, EventProof.wire, tick, at'])]; rfl
  · rw [ite_eq_right at', List.filter_cons_of_neg (by simp [FelProof.Live.project, EventProof.wire, tick, Ne.symm at'])]; rfl

theorem pushes : Pushes (containers m) := fun _ _ _ run => by
  cases Completion.same run; exact ⟨.refl _, fun _ order => order, fun _ => rfl⟩

/-- A sorted list without a timeout is the event list of an LP. -/
theorem listed_is {l : List event.Event} (order : FelProof.Ordered (l.map (FelProof.Live.project m))) (plain : ∀ e ∈ l.map (FelProof.Live.project m), e.kind ≠ .retransmissionTimeout) :
    Lists (containers m) ⟨l, []⟩ (l.map (FelProof.Live.project m)) := by
  have contents : (Store.small (containers m).store (containers m).marks ⟨l, []⟩).contents = l.map (FelProof.Live.project m) := by
    change l.map (FelProof.Live.project m) ++ ([] ++ []) = _
    simp
  refine ⟨⟨order, .nil, fun e mem => ⟨plain e mem, .inl rfl⟩, nofun, nofun⟩, order, by rw [contents], ?_⟩
  rw [List.filter_eq_nil_iff.mpr fun e mem => by simpa using plain e mem]
  exact .nil

/-- What each thread heard, sent and said. -/
noncomputable def heard₀ : Worker.History Lists.L Lists.L := ⟨comes₀, end₀.2.2.out, [.Ready 0#usize (some 0#u64), .Round reply₀, .Round reply₁, .Finished report₀]⟩
noncomputable def heard₁ : Worker.History Lists.L Lists.L := ⟨comes₁, end₁.2.2.out, [.Ready 1#usize none, .Round reply₂, .Round reply₃, .Finished report₁]⟩
noncomputable def led : Coordinator.History Lists.L Lists.L := ⟨done₁.2.2.told, replies⟩

theorem placed₀ : Placed (containers m) shares 0#usize (v lps₀) (seats m) pinned' := by
  intro s lp at'
  rw [vec_lit _ rfl] at at'
  obtain ⟨n, is⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
  rw [is] at at'
  rcases n with _ | _ | _ | n
  · cases UScalar.eq_of_val_eq (show s.val = (0#usize).val from is)
    cases at'
    refine ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := [tick]) (by simp [FelProof.Ordered]) (by simp [tick, FelProof.Live.project, EventProof.wire, kind]), fun q => ?_⟩
    change (_ ∧ q.val = 0) ↔ q ∈ [0#u64]
    exact ⟨fun h => List.mem_singleton.mpr (UScalar.eq_of_val_eq h.2), fun h => ⟨rfl, by rw [List.mem_singleton.mp h]; rfl⟩⟩
  · cases UScalar.eq_of_val_eq (show s.val = (1#usize).val from is)
    cases at'
    exact ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := []) (by simp [FelProof.Ordered]) (by simp), fun q => ⟨fun h => absurd h.1 (by decide), nofun⟩⟩
  · cases UScalar.eq_of_val_eq (show s.val = (2#usize).val from is)
    cases at'
    exact ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := []) (by simp [FelProof.Ordered]) (by simp), fun q => ⟨fun h => absurd h.1 (by decide), nofun⟩⟩
  · simp [lps₀] at at'

theorem placed₁ : Placed (containers m) shares 1#usize (v lps₁) (seats m) pinned' := by
  intro s lp at'
  rw [vec_lit _ rfl] at at'
  obtain ⟨n, is⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
  rw [is] at at'
  rcases n with _ | _ | _ | n
  · cases UScalar.eq_of_val_eq (show s.val = (0#usize).val from is)
    cases at'
    exact ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := []) (by simp [FelProof.Ordered]) (by simp), fun q => ⟨fun h => absurd h.1 (by decide), nofun⟩⟩
  · cases UScalar.eq_of_val_eq (show s.val = (1#usize).val from is)
    cases at'
    exact ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := []) (by simp [FelProof.Ordered]) (by simp), fun q => ⟨fun h => absurd h.1 (by decide), nofun⟩⟩
  · cases UScalar.eq_of_val_eq (show s.val = (2#usize).val from is)
    cases at'
    exact ⟨by runs [shares], rfl, by rw [before_round]; exact listed_is m (l := []) (by simp [FelProof.Ordered]) (by simp), fun q => ⟨fun h => absurd h.1 (by decide), nofun⟩⟩
  · simp [lps₁] at at'

theorem thread₀ : Worker.Thread (containers m) shares true false ThreadCase.wires (·.out) (·.said) (·.heard) 2#usize 0#usize (v lps₀) heard₀ end₀.2.1 :=
  ⟨false, began₀, least₀.2, some 0#u64, ⟨comes₀, [], [], []⟩, end₀.2.2, by
    rw [vec_lit _ rfl]
    simp only [lps₀, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> exact worker_ports accepts,
    opened₀_eq, least₀_eq, rfl, rfl, rfl, runs₀, rfl⟩

theorem thread₁ : Worker.Thread (containers m) shares true false ThreadCase.wires (·.out) (·.said) (·.heard) 2#usize 1#usize (v lps₁) heard₁ end₁.2.1 :=
  ⟨false, began₁, least₁.2, none, ⟨comes₁, [], [], []⟩, end₁.2.2, by
    rw [vec_lit _ rfl]
    simp only [lps₁, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    and_intros <;> exact worker_ports accepts,
    opened₁_eq, least₁_eq, rfl, rfl, rfl, runs₁, rfl⟩

theorem thread₂ : Coordinator.Thread desk (·.told) (·.took) 2#usize (some 80#u64) 1500#u128 led done₁.2.1 :=
  ⟨leads, ⟨replies, [], []⟩, done₁.2.2, vec_lit _ rfl, vec_lit _ rfl, vec_lit _ rfl, rfl, vec_lit _ rfl, rfl, rfl, runs₂, rfl⟩

/-- The channels deliver what the threads sent. -/
theorem delivered : Delivered 2#usize (each heard₀ heard₁) led where
  commands := both ⟨[], rfl⟩ ⟨[], rfl⟩
  batches := both ⟨[(⟨0, by decide⟩, own₀), (⟨0, by decide⟩, own₁)], rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩ ⟨[(⟨0, by decide⟩, across)], rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩
  replies := ⟨List.zip ([0, 1, 1, 0, 1, 0, 1, 0].map fun k => if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) replies, rfl, both ⟨[], rfl⟩ ⟨[], rfl⟩⟩

theorem links_are : compiled.links.deref.val = links := vec_val links (by decide)
/-- No route of the image comes back to an LP. -/
theorem straight : Straight compiled where
  links := by rw [links_are]; decide +kernel
  routes := by
    have : compiled.flows.deref.val = flows := vec_val flows (by decide)
    rw [this]; look [flows, links, Route.lps, Route.sourceOf]

theorem own_image : ∀ n ∈ compiled.nodes.val, (locals n).image = compiled := by
  rw [all_nodes]
  intro n mem
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The threads make the rounds**: a case for `ThreadCode.threads` with `HPCC = true`. -/
theorem threads_run : ∃ w, Rounds m true false compiled.nodes.val pinned' (some 80#u64) 1500#u128 (seats m) w ∧ Holds (containers m) shares end₀.2.1 w pinned' ∧ Holds (containers m) shares end₁.2.1 w pinned' := by
  obtain ⟨w, rounds, holds, _⟩ := ThreadCode.threads (c := containers m) (p := shares) (HPCC := true) (S := false) ThreadCase.wires (·.out) (·.said) (·.heard) desk (·.told) (·.took)
    (n := 2#usize) (lps := each (v lps₀) (v lps₁)) (nodes := compiled.nodes.val) (h := each heard₀ heard₁) (ends := each end₀.2.1 end₁.2.1)
    (pushes m) ThreadCase.hears ThreadCase.leading (by scalar_tac) (both (placed₀ m) (placed₁ m)) (by
      change List.Perm _ ((v lps₀).val.map (·.node) ++ ((v lps₁).val.map (·.node) ++ []))
      rw [vec_lit _ rfl, vec_lit _ rfl, all_nodes]; simp only [nodes, lps₀, lps₁, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
      exact ((List.perm_middle (l₁ := [_, _])).symm).cons _)
    (fun _ => ⟨rfl, fun n mem => ⟨by change Straight (locals n).image; rw [own_image n mem]; exact straight, fun e inside => by
      rw [before_round] at inside
      split at inside <;> [skip; cases inside]
      next at' => rw [List.mem_singleton.mp inside, at']; rfl⟩⟩)
    (PORTS := false) (fun n mem => by
      change workerPorts (locals n).image = ok false
      rw [own_image n mem]
      exact worker_ports accepts)
    (both (thread₀ m) (thread₁ m)) thread₂ delivered
  exact ⟨w, rounds, holds ⟨0, by decide⟩, holds ⟨1, by decide⟩⟩

/-! ## The theorem -/

/-- **A case for `accepted_multicore` with HPCC**: the shipped loops of the two workers and of the coordinator make two rounds, a telemetry record goes through a batch (`record_travels`), and then the workers
    together have the last state of the serial engine. -/
theorem hpcc_multicore :
    let r := (launch false compiled 1500#u64 start.state log (HPCC := true)).setting
    ∃ w after, Rounds r.c.marks true false compiled.nodes.val pinned' (some 80#u64) 1500#u128 (seats r.c.marks) w ∧
      Holds r.c shares end₀.2.1 w pinned' ∧ Holds r.c shares end₁.2.1 w pinned' ∧
      RoundProof.Point r six.out six.state six.state after [] ∧ Whole r.c.marks (Left r) pinned' (start.state, locals) six.state after.pending [] w := by
  intro r
  have new : scalar.TransitionState.new compiled .Summary = ok (.Ok start.state) := by
    have run := start.state_eq
    unfold Accept.started at run
    obtain ⟨r, new, same⟩ := Start.bound run
    cases r with
    | Err => simp at same
    | Ok => cases Start.same same; exact new
  have started : Start.Starts compiled .Summary start.state := new_starts new
  let _ : Ord FelProof.Live.Lists.L := ⟨fun _ _ => .eq⟩
  obtain ⟨_, V⟩ := accepts.passed
  have stays : Left r 0 := (V.spare_iff (l := Start.first true false false r.c r.d (sides compiled) compiled start.state log) started Start.first_whole (d := timer) (by change timer ∈ imported compiled; rw [stored]; exact List.mem_singleton.mpr rfl)).mpr timer_loose
  obtain ⟨w, rounds, one', two'⟩ := threads_run r.c.marks
  obtain ⟨calls, memory⟩ := ran (marking compiled start.state log (HPCC := true))
  obtain ⟨after, point, whole⟩ := accepted_multicore accepts new (checks.driven accepts) (checks.agree accepts) rfl
    (started_up (HPCC := true) (SPRAY := false) (SWIFT := false) (horizon := 1500#u64) (log := log) started start.out_eq)
    calls memory starts (handed stays) (fun t cut => by cases cut; decide) (delay := some 80#u64) (stop := 1500#u128) (by rw [channels_is]; rfl) rfl rounds
  exact ⟨w, after, rounds, one', two', point, whole⟩

/-! ## The telemetry record -/

/-- The telemetry records in the table of a switch port. -/
def records_of (x : Start.State) : List hpcc.HpccPacketInt := x.switch_states.val.flatMap fun s => s.queues.val.flatMap fun q => match q.pfc with
  | some (.Int t) => t.live_int.val
  | _ => []

/-- **The record goes through a batch and is installed at the barrier.** Worker 0 sent the batch `across` to worker 1, and it carries one record. Worker 1 received it. Port 4 had no record at the start, and it
    has this one at the end, as at the end of the serial run. -/
theorem record_travels : (1#usize, across) ∈ end₀.2.2.out ∧ .Batch across ∈ end₁.2.2.heard ∧ telemetry across = [record] ∧
    records_of local4 = [] ∧ (end₁.2.1.lps.val.map fun lp => records_of lp.transitions) = [[], [record.record], []] ∧ records_of six.state = [record.record] := by
  refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_, ?_, ?_, ?_⟩
  · change (v [record]).val = _
    exact vec_lit _ rfl
  all_goals simp [records_of, local4, end₁, taken₂_state0, local1, local5, six.state, vec_lit, record]

end DispatchProof.Accept.Hpcc.Whole
