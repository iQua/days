import Proof.Dispatch.OnSpec.BbrSourced

/-! # A TCP packet arrives at a host, seen from a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Sizes

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}

theorem Merges.with_sack {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t : image.TcpReceivers} {position : Usize}
    {r r' : image.TcpReceiverState} {advance : U64} {found : Option sack.SackBlocks} (M : Merges node flow start size table position r t r' advance found)
    (mode : ∃ rows, table = .WithSack rows) : ∃ rows, t = .WithSack rows := by
  obtain ⟨rows, rfl⟩ := mode
  cases M with
  | plain => exact ⟨_, rfl⟩
  | sack => exact ⟨_, rfl⟩

/-- A flow with a scoreboard is a sender with SACK. -/
theorem boardOf.on {table : image.TcpReceivers} {flow : event.FlowId} {x : SackProof.Board} (has : boardOf (scores table) flow = some x) :
    sacked table flow true = true := by
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp has
  have mem := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  cases rows : scores table with
  | none => rw [rows] at mem; cases mem
  | some rows' =>
    rw [rows] at mem
    exact sacked_sender.mpr ⟨rows', e.2, rows, by rw [← of_decide_eq_true same]; exact mem⟩

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

variable (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op)
include loc ops

/-- **A segment arrives.** If it is one of the flow, the receiver takes it, and the answer names boundaries of packets. -/
theorem tcpData (remote : a.kind = .RemoteArrival) (does : tcpDataReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, header, i, advance, first, ms, board, takes, arrived, rfl⟩ := does
  rw [c.now.occurs.image] at arrived
  cases takes with
  | @takes flow _ position r r' _ nodes count total cursor id' table found reply blocks brought kind route index first receiver receives many minted counts attached =>
  have other : Else run p id slot a input := .remote remote brought fun _ _ => by unfold heardAck; rw [kind]
  have feeds := arrived.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
  have named := receiver_is c.now first index receiver
  have within := segment_inside (c.heeds.told remote) kind brought
  have label : id'.val = idOf run.image.nodes.length a.target.val input.privateState.rest.state.next_payload_seq.val := by
    have value := EventProof.from_node_sequence_refines a.target nodes input.privateState.rest.state.next_payload_seq
    dsimp only at value
    split at value
    · obtain ⟨p, made, value⟩ := value
      have := same (made.symm.trans minted)
      rw [← Option.some.inj this, value, many, c.now.occurs.image, c.size, idOf]; ring
    · exact absurd (same (value.symm.trans minted)) (by simp)
  have reply_id : reply.id = id' := by cases attached <;> rfl
  have reply_flow : reply.flow = packet.flow := by cases attached <;> rfl
  have answer : ¬mine p reply = true := by
    rw [mine_iff]
    rintro ⟨_, _, kind⟩
    cases attached <;> cases kind
  have reach : Hearing p table ∧ ∀ row, (blocks ≠ none → row = blocks) → Travels p b.awake reply row := by
    by_cases own : packet.flow = p.flow
    · obtain ⟨awake, words⟩ := c.arrived remote brought own (by rw [kind]; trivial)
      rw [kind] at words
      obtain ⟨hearing, words'⟩ := c.old.receiver.segment named receiver receives c.listens.ranged within own words rfl attached
      refine ⟨hearing, fun row is _ _ => ⟨awake, ?_⟩⟩
      cases attached with
      | plain => exact words'
      | blocks => rw [is (by simp)]; exact words'
    · exact ⟨c.old.receiver.apart named receiver receives c.listens.ranged within own, fun _ _ => .foreign (reply_flow ▸ own)⟩
  refine c.fed loc ops feeds (counts.2.2 ▸ Nat.le_succ _) fun _ _ => c.aside other (fun _ => .refl) (fun _ => ?_) rfl reach.1 (fun home => Merges.with_sack receives (c.mode home))
    (c.options_answered (out := [reply]) ?_) rfl (fun d mem => ?_) fun _ => calm_wakes
  · change Aside _ _ (scores table); rw [receives.boards]; exact .refl
  · intro d mem _
    obtain rfl := List.mem_singleton.mp mem
    rw [reply_id]; exact label
  · obtain rfl : d = reply := List.mem_singleton.mp mem
    refine ⟨reach.2 _ fun some' => ?_, answer⟩
    cases blocks with
    | none => exact absurd rfl some'
    | some v => exact ite_eq_left (List.mem_singleton.mpr rfl)

/-- **An acknowledgment arrives at a sender without SACK.** -/
theorem ack (other : Else run p id slot a input) (does : tcpAckReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, header, i, gs, note, first, b1, ms, board, alone, credits, counts, starts, rfl⟩ := does
  have off : ∀ {position : Usize} {g}, stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) →
      input.privateState.rest.index = some i → input.privateState.rest.state.generators.val[position.val]? = some g → g.flow = packet.flow ∧ g.flow ≠ p.flow := by
    intro position g first index at'
    have named := c.now.occurs.named index first at'
    refine ⟨named, fun own => ?_⟩
    obtain ⟨home, _⟩ := c.loc.unique at' own
    obtain ⟨_, _, _, _, _, _, _, board, _⟩ := c.old.sender home
    rw [← own, named] at board
    exact absurd (boardOf.on board) (by rw [alone]; exact nofun)
  obtain ⟨mid, grows, stages, index, later⟩ : MovedTo run p u b id slot a input first.rest first.waiting first.ops ∧
      input.privateState.rest.state.next_payload_seq.val ≤ first.rest.state.next_payload_seq.val ∧
      first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] := by
    cases credits with
    | rests hears _ =>
      refine ⟨c.beside (ids := input.serviceQueue) (ds := []) other (fun home => ?_) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp)
        fun _ => calm_issues, le_rfl, rfl, hears.index, rfl⟩
      have ne := c.elsewhere hears.sender (off hears.first hears.index hears.sender).2 home
      change Stays p _ (alloc.vec.Vec.set _ _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      exact .set ne
    | sends hears _ _ _ prepares =>
      obtain ⟨named, off⟩ := off hears.first hears.index hears.sender
      refine ⟨c.beside other (fun home => ?_) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (fun d mem => ?_)
        fun _ => calm_issues, (Nat.le_add_right _ _).trans (TcpMade.prepared prepares).1.used.ge, rfl, hears.index, rfl⟩
      · have ne := c.elsewhere hears.sender off home
        change Stays p _ (alloc.vec.Vec.set (alloc.vec.Vec.set _ _ _) _ _).val
        rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
        exact .set ne
      · obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
        exact .foreign (by rw [((TcpMade.prepared prepares).1.each j d at').2.1]; exact named ▸ off)
  by_cases last : lastAck note header = none
  · obtain rfl := unstaged_step (.inl last) counts
    have quiet : withStarts first i board ms = first := by
      obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
      refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
      simp only [boardAfter, stages]
    rw [quiet]
    exact mid
  · have feeds := ack_feeds c.now c.position.one c.joined c.controlled c.stands credits counts starts last
    exact c.fed loc ops feeds grows fun _ _ => mid

end AtCall

end DispatchProof.OnSpec.Bbr
