import Proof.Dispatch.OnSpec.NsccBeside

/-! # A host that also runs TCP -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
theorem Waits.tcp {H : Nscc.Sent} {d : image.PacketDescriptor} {header} (kind : d.kind = .TcpData header) :
    Waits p m H d := by intro _; rw [kind]; trivial

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

/-- The TCP sender may send a burst before the host counts the bytes
    and starts eligible stages. -/
theorem ack (does : tcpAckReplies run.values.content .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, header, i, gs, note, first, b, ms, board, _, credits, counts, starts, rfl⟩ := does
  obtain ⟨path, stages, index, later, records, waits⟩ : Path Sourced input.privateState.rest.state.generators.val
        first.rest.state.generators.val ∧
      first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] ∧
      first.rest.state.roce_selective = input.privateState.rest.state.roce_selective ∧ Queued p u h.copies first.waiting := by
    cases credits with
    | rests hears _ => exact ⟨Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec), rfl, hears.index, rfl, rfl, c.waiting⟩
    | sends hears _ _ _ prepares =>
      have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
      refine ⟨(Path.at hears.sender (.tcp (tcp_heard hears.step).choose_spec)).trans
        (Path.at (mid _) (.tcp (tcp_prepared prepares).choose_spec)), rfl, hears.index, rfl, rfl, c.waiting.line ?_⟩
      intro d mem
      obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_, kind⟩ := ((TcpMade.prepared prepares).1.each j d at').2.2.1
      exact .tcp kind
  by_cases last : lastAck note header = none
  · obtain rfl := unstaged_step (.inl last) counts
    have quiet : withStarts first i board ms = first := by
      obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
      refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
      simp only [boardAfter, stages]
    rw [quiet] at loc ⊢
    exact c.others loc path stages records waits
  · have feeds := ack_feeds c.now c.position.one c.joined c.controlled c.stands credits counts starts last
    exact c.fed loc feeds fun was => c.others was path stages records waits

theorem sackAck (does : sackAckReplies run.values.content run.values.carried .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  rcases sack_heard c.now c.position.one c.joined c.stands does with
    ⟨packet, step, first, ⟨position, nodes, rows, next, o, kept, ready, _, _, _, _, pre, W, _, made, _⟩, how⟩ |
    ⟨packet, step, first, ⟨position, nodes, rows0, next, ready, _, _, _, _, R, call, _, made, _⟩, how⟩
  · have mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → MovedTo run p u h id slot a first.rest first.waiting := by
      subst first
      intro was
      refine c.others was ?_ rfl rfl (c.waiting.line ?_)
      · change Path Sourced _ next.generators.val
        rw [W.frame]
        exact Path.at pre.position (.tcp (t := o.tcp) (by rw [W.generator]; rfl))
      · intro d mem
        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
        obtain ⟨s, at'⟩ : ∃ s, o.ss[j]? = some s := ⟨_, List.getElem?_eq_getElem (W.length ▸ inside)⟩
        obtain ⟨d, here, carries⟩ := W.packet j s at'
        obtain rfl := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans here)
        obtain ⟨_, kind, _⟩ := carries.2.2.2.2
        exact .tcp kind
    rcases how with ⟨_, rfl⟩ | ⟨_, i, b, ms, _, feeds, rfl⟩
    · exact mid loc
    · exact c.fed loc feeds mid
  obtain ⟨_, _, _, _, _, W, at', gens⟩ := bbr_fed c.now (fun g there => by
    obtain rfl := Option.some.inj (there.symm.trans R.position); exact R.flow) call
  have mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → MovedTo run p u h id slot a first.rest first.waiting := by
    subst first
    intro was
    refine c.others was ?_ rfl rfl (c.waiting.line ?_)
    · change Path Sourced _ next.generators.val
      rw [gens]
      exact Path.at at' (.tcp W.kind)
    · exact fun d mem => .tcp (W.each mem).2.1.choose_spec
  rcases how with ⟨_, rfl⟩ | ⟨_, i, b, ms, _, feeds, rfl⟩
  · exact mid loc
  · exact c.fed loc feeds mid

/-- A departure event of a sender with BBR. -/
theorem departs {flow : event.FlowId} (does : TcpTimeout.Turns flow .Tick input a plan req)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, _, _, T, _, _, _, rfl⟩ := does
  obtain ⟨_, _, _, W, at', gens⟩ := T.went c.now.occurs
  refine c.others loc ?_ (by rw [W.left.frame]; rfl) (by rw [W.left.frame]; rfl) (c.waiting.line fun d mem => .tcp (W.each mem).2.1.choose_spec)
  change Path Sourced _ (image.HostState.generators _).val
  rw [gens]
  exact Path.at at' (.tcp W.kind)

theorem tcpTimeout (does : TcpTimeout.Timeouts input a plan)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  cases does with
  | stale => exact c.quiet
  | paced R =>
    obtain ⟨_, _, _, W, at', gens⟩ := R.went c.now.occurs
    refine c.others loc ?_ (by rw [W.left.frame]; rfl) (by rw [W.left.frame]; rfl) (c.waiting.line fun d mem => .tcp (W.each mem).2.1.choose_spec)
    change Path Sourced _ (image.HostState.generators _).val
    rw [gens]
    exact Path.at at' (.tcp W.kind)
  | due _ R =>
    refine c.others loc ?_ rfl rfl ?_
    · have path := Path.set (R := Sourced) R.sender (.tcp (tcp_prepared R.prepares).choose_spec)
      rw [← R.stores] at path
      exact (Path.expired_loop (fun due => .tcp (tcp_expired due).choose_spec) _ _ R.expires).trans path
    · intro t d mem
      rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
      · cases eq
        obtain ⟨_, kind⟩ := ((TcpMade.prepared R.prepares).1.each 0 _ (by rw [R.one]; rfl)).2.2.1
        exact .tcp kind
      · exact c.waiting t d was
  | repairs _ R =>
    obtain ⟨_, _, _, _, _, _, _, L⟩ := TcpTimeout.lapsed
      (fun g s at' kind => ((TcpCounts.counted_tcp kind).mp (c.now.occurs.counted g (List.mem_of_getElem? at'))).1.valid.control) R.steps
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := L.frame
    refine c.others loc ?_ rfl rfl ?_
    · exact gens ▸ Path.set L.sender (.tcp L.kind')
    · intro t d mem
      rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
      · cases eq
        obtain rfl := (List.cons.inj (L.one.symm.trans R.one)).1
        obtain ⟨_, kind, _⟩ := L.carries.2.2.2.2
        exact .tcp kind
      · exact c.waiting t d was

end AtCall

end DispatchProof.OnSpec.Nscc
