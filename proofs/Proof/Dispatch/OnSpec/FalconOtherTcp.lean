import Proof.Dispatch.OnSpec.FalconOtherTimeout

/-! # An ACK for a TCP sender at a host with Falcon -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}


theorem Preserved.made {src : scalar.tcp.Source} {lo hi : U64} {l : List Nat × List Seen}
    (packets : TcpMade.Made src lo hi ps) : Preserved l.2 (HostArm.line now l ps).2 := by
  refine .line fun d mem => ?_
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, k⟩ := (packets.each j _ at').2.2.1
  rw [k]; rfl

private theorem credit {header flow i position note l}
    (now : Occurs net input.privateState.rest) (all : Controlled net)
    (H : TcpHears (Brings content) input.privateState.rest a d header flow i position g g' note l) :
    Writes g g' q ∧ (∃ t, g'.kind = .Tcp t) ∧ g'.flow = d.flow ∧
      ∀ r, note.request = some r → g'.next_emission.status = .Scheduled → r.reserved = true := by
  have ⟨s, kind⟩ : ∃ s, g.kind = .Tcp s := by
    have here := H.step
    unfold scalar.tcp.feedback at here
    cases kind : g.kind with
    | Tcp t => exact ⟨t, rfl⟩
    | _ => simp [kind] at here
  have mem := List.mem_of_getElem? H.sender
  have owns := now.named H.index H.first H.sender
  have can := ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1.valid
  have mode : TcpProof.mode s.control = flow.dctcp := now.controlled all mem kind (by rw [← now.image, owns]; exact H.route)
  obtain ⟨_, _, _, heeded⟩ := TcpCounts.heeded kind can mode H.step
  exact ⟨Attempts.heard heeded can, ⟨_, heeded.sender.1⟩, heeded.sender.2.trans owns,
    fun r asks => ((TcpIssued.acked heeded can (issued now g mem)).2 r asks).mpr⟩

theorem tcp_ack (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (all : Controlled net) (old : HostStands net input.privateState.rest)
    (does : tcpAckReplies content .host input a plan timer) : Ordinary input a plan := by
  obtain ⟨packet, header, i, gs, note, first, b, ms, board, _, credits, counts, starts, rfl⟩ := does
  have mid : Ordinary input a first := by
    cases credits with
    | rests hears _ =>
      obtain ⟨writes, ⟨t, kind⟩, _⟩ := credit (q := input.privateState.waiting) now.occurs all hears
      exact ⟨Apart.set hears.sender (tcp_other kind) writes (alloc.vec.Vec.set_val_eq ..) rfl rfl (.refl _), rfl⟩
    | sends hears asks _ _ prepares =>
      obtain ⟨writes, ⟨t, kind⟩, owns, held⟩ := credit (q := []) now.occurs all hears
      obtain ⟨_, made⟩ := tcp_prepared prepares
      refine ⟨?_, rfl⟩
      refine Apart.set hears.sender (tcp_other made)
        (writes.trans (Attempts.from_plan kind owns.symm (held _ asks) prepares)) ?_ rfl rfl
        (Preserved.made (TcpMade.prepared prepares).1)
      simp only [advances, alloc.vec.Vec.set_val_eq, List.set_set]
  by_cases last : lastAck note header = none
  · obtain ⟨idx, stages, later⟩ : first.rest.index = some i ∧
        first.rest.state.stages = input.privateState.rest.state.stages ∧ first.join.later = [] := by
      cases credits with
      | rests H | sends H => exact ⟨H.index, rfl, rfl⟩
    obtain rfl := unstaged_step (.inl last) counts
    have quiet : withStarts first i board ms = first := by
      obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
      refine Eq.trans ?_ (withStarts_quiet (input := input) idx later)
      simp only [boardAfter, stages]
    rw [quiet]; exact mid
  · exact Apart.fed mid (ack_feeds now one joined all old credits counts starts last)

theorem sack_ack (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (old : HostStands net input.privateState.rest)
    (does : sackAckReplies content carried .host input a plan timer) : Ordinary input a plan := by
  rcases sack_heard now one joined old does with
    ⟨packet, step, first, ⟨position, nodes, rows, next, o, kept, ready, _, _, _, _, pre, W, _, made, _⟩, how⟩ |
    ⟨packet, step, first, ⟨position, nodes, rows0, next, ready, _, _, _, _, R, call, _, made, _⟩, how⟩
  swap
  · obtain ⟨_, _, _, _, _, W, at', gens⟩ := bbr_fed now (fun g there => by
      obtain rfl := Option.some.inj (there.symm.trans R.position); exact R.flow) call
    have mid : Ordinary input a first := by
      subst first
      exact ⟨paced now.occurs W (by cases was : input.privateState.rest.state.tcp_receivers <;> simp only [withReply, was] <;> rfl)
        at' gens rfl rfl, rfl⟩
    rcases how with ⟨_, rfl⟩ | ⟨_, i, b, ms, _, feeds, rfl⟩
    · exact mid
    · exact Apart.fed mid feeds
  have mid : Ordinary input a first := by
    subst first
    have valid := ((TcpCounts.counted_tcp pre.kind).mp (now.occurs.counted _ (List.mem_of_getElem? pre.position))).1.valid
    have kind : o.gen.kind = .Tcp o.tcp := by rw [W.generator]; rfl
    refine ⟨?_, rfl⟩
    refine Apart.set pre.position (tcp_other kind) (Attempts.ack_sack pre W valid) ?_ ?_ ?_ (.line ?_)
    · change next.generators.val = _
      rw [W.frame]; exact alloc.vec.Vec.set_val_eq ..
    · rfl
    · rfl
    · intro d mem
      obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨s, at'⟩ : ∃ s, o.ss[j]? = some s := ⟨_, List.getElem?_eq_getElem (W.length ▸ inside)⟩
      obtain ⟨d, here, carries⟩ := W.packet j s at'
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
      obtain ⟨_, kind, _⟩ := carries.2.2.2.2
      rw [kind]; rfl
  rcases how with ⟨_, rfl⟩ | ⟨_, i, b, ms, _, feeds, rfl⟩
  · exact mid
  · exact Apart.fed mid feeds

end DispatchProof.OnSpec.Falcon
