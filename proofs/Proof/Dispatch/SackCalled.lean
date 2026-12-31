import Proof.Dispatch.SackReplies
import Proof.Dispatch.StageBurst
import Proof.Dispatch.BbrCalled

/-! # The shipped call for an acknowledgment at a SACK sender

`try_sack_arrival` ends the packet, takes one step of `sack::step`, or of `bbr::step` if the sender has BBR, records the superseded timer, counts the end of the flow for the stages,
and sends the segments of the step. `sack_called` reads one successful call, for every form of the host store. The release of the stages
stays the last call of the result. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **What the call did before any stage starts.** The packet ended in `w`. In `z` the step has written the host, which is `s1` with the stage
    records of `b`. In `y` the segments `plan` have left the host, which is then `h'`. A departure of BBR is the last event of the host. -/
structure SackCalled (SPRAY : Bool) (x w z y : Rust) (node : image.NodeDescriptor) (a : Raw) (p : image.PacketDescriptor)
    (s s1 h' : image.HostState) (i : stage_index.HostStageSlot) (b : Board) (position : Usize) (nodes : U64) (plan : scalar.TcpSendPlan)
    (superseded : Option scalar.SupersededTimer) (ended : Option (U64 × U64 × U64)) (events : List scalar.ChildEmission)
    (ready : Option event.PayloadId) (blank out : Children) : Prop where
  taken : Taken x w node.state_slot.val p s s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index p.flow = ok (some position, i.index)
  size : nodes.val = x.image.nodes.val.length
  hears : AckHeard (scores s.tcp_receivers) { node := node.id, nodes := nodes, flow := p.flow, now := a.key.time_ns } s position p s1 plan superseded ended events
  state : ∃ hs cs, z = { w with hosts := hs, superseded_timers := cs } ∧
    states hs = (states x.hosts).set node.state_slot.val { s1 with stages := b.stages } ∧
    indices hs = (indices x.hosts).set node.state_slot.val { i with index := b.index } ∧ tabled hs = tabled x.hosts ∧
    cs.val = x.superseded_timers.val ++ superseded.toList
  /-- The end of the flow, on the tables of the host. -/
  ended : PairStep x.image p ended (boardOf x s1 i noCauses) b
  keyed : Keyed b.causes
  keeps : Keeps' s1.roce_selective (boardOf x s1 i noCauses) b
  books : Completion.Wrote [.arrived p a.key .Feedback] x w
  left : Installed SPRAY z y node a { s1 with stages := b.stages } { s1 with stages := b.stages } h' plan z.tcp_sent_segments
    ready (TcpSend.issues a plan.timer ready ++ events) blank out

/-- A step of `sack::step` finds the host and its index. -/
private theorem stepped_there {x v : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {input : scalar.sack.Input}
    {step : scalar.sack.Step} (whole : x.local_node = none)
    (run : scalar.sack.TransitionState.sack_step x node flow now input = ok (.Ok step, v)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i := by
  unfold scalar.sack.TransitionState.sack_step at run
  dsimp only at run
  obtain ⟨nodes, _, run⟩ := bound run
  obtain ⟨⟨r, x1⟩, place, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
  | Ok _ =>
  unfold scalar.TransitionState.source_position at place
  obtain ⟨r1, slot, place⟩ := bound place
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at place
  obtain ⟨⟨o, entry⟩, read, place⟩ := bound place
  cases o with
  | none =>
    simp only [uncurry] at place
    simp at place
  | some p =>
    have E := entered read
    have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
    exact ⟨_, _, at' ▸ E.state, at' ▸ E.index⟩

/-- **The rest of the call after the step**, with `Install` for the segments: the end of the flow, the segments and the release of the
    stages. -/
private theorem fed_rest {SPRAY : Bool} {x w x2 y : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank out : Children}
    {s s1 : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {nodes : U64} {plan : scalar.TcpSendPlan}
    {completed : Option image.TcpAckHeader} {superseded : Option scalar.SupersededTimer} {events : List scalar.ChildEmission}
    {Install : Rust → Rust → Children → Prop}
    {hs1 : scalar.HostStore} {cs : alloc.vec.Vec scalar.SupersededTimer}
    (whole : w.local_node = none) (hosts0 : w.hosts = x.hosts) (T : Taken x w node.state_slot.val p s s) (hostW : (states w.hosts)[node.state_slot.val]? = some s)
    (slotW : (indices w.hosts)[node.state_slot.val]? = some i)
    (first : stage_index.HostStageIndex.first_generator i.index p.flow = ok (some position, i.index)) (size : nodes.val = w.image.nodes.val.length)
    (hears : AckHeard (scores s.tcp_receivers) { node := node.id, nodes := nodes, flow := p.flow, now := a.key.time_ns } s position p s1 plan superseded
      (completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)) events)
    (shape : x2 = { w with hosts := hs1, superseded_timers := cs }) (lay1 : layout hs1 = layout w.hosts)
    (state1 : states hs1 = (states w.hosts).set node.state_slot.val s1) (pushed : cs.val = w.superseded_timers.val ++ superseded.toList)
    (logged : Completion.Wrote [.arrived p a.key .Feedback] x w)
    (installs : ∀ {z y1 : Rust} {h : image.HostState} {out1}, z.local_node = none → (states z.hosts)[node.state_slot.val]? = some h → SourceTick.Inv z.packets →
      (∃ stages, h = { s1 with stages := stages }) → Install z y1 out1 →
      ∃ h' ready, Installed SPRAY z y1 node a h h h' plan z.tcp_sent_segments ready (TcpSend.issues a plan.timer ready ++ events) blank out1)
    (run : ∃ x3 y1 out1 causes none_, scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok none_ ∧
      (match completed with
        | none => x3 = x2 ∧ causes = none_
        | some h => scalar.host.TransitionState.complete_pair x2 node p h.acknowledgment h.echoed_sent_time_ns h.acknowledged_bytes none_ =
            ok (.Ok (), x3, causes)) ∧ Install x3 y1 out1 ∧
      scalar.host.TransitionState.activate_causes SPRAY y1 node a causes out1 = ok (.Ok (), y, out)) :
    ∃ z y1 out1 h' b ready,
      SackCalled SPRAY x w z y1 node a p s s1 h' i b position nodes plan superseded
        (completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)) events ready blank out1 ∧
        scalar.host.TransitionState.activate_causes SPRAY y1 node a b.causes out1 = ok (.Ok (), y, out) := by
  obtain ⟨x3, y1, out1, causes, none_, fresh, ends, install1, rest⟩ := run
  obtain rfl := no_causes fresh
  subst shape
  have slot : (indices x.hosts)[node.state_slot.val]? = some i := hosts0 ▸ slotW
  have fits := (List.getElem?_eq_some_iff.mp T.host).1
  have fitsI := (List.getElem?_eq_some_iff.mp slot).1
  have state1 : states hs1 = (states x.hosts).set node.state_slot.val s1 := by rw [state1, hosts0]
  have lay1 : layout hs1 = layout x.hosts := by rw [lay1, hosts0]
  have pushed : cs.val = x.superseded_timers.val ++ superseded.toList := by rw [pushed, T.timers]
  -- What is left after the tables of the stages are written.
  have done : ∀ (b : Board) {hs2}, states hs2 = (states x.hosts).set node.state_slot.val { s1 with stages := b.stages } →
      indices hs2 = (indices x.hosts).set node.state_slot.val { i with index := b.index } → tabled hs2 = tabled x.hosts →
      PairStep x.image p (completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)) (boardOf x s1 i noCauses) b →
      Keyed b.causes → Keeps' s1.roce_selective (boardOf x s1 i noCauses) b →
      Install { w with hosts := hs2, superseded_timers := cs } y1 out1 →
      ∃ h' ready, SackCalled SPRAY x w { w with hosts := hs2, superseded_timers := cs } y1 node a p s s1 h' i b position nodes plan superseded
        (completed.map fun h => (h.acknowledgment, h.echoed_sent_time_ns, h.acknowledged_bytes)) events ready blank out1 := by
    intro b hs2 state2 slots form ended' keyed keeps install
    have at2 : (states hs2)[node.state_slot.val]? = some { s1 with stages := b.stages } := by rw [state2, List.getElem?_set_self fits]
    obtain ⟨h', ready, left⟩ := installs (z := { w with hosts := hs2, superseded_timers := cs }) whole at2 T.store ⟨_, rfl⟩ install
    exact ⟨h', ready, T, slot, first, size.trans (by rw [T.net]), hears, ⟨hs2, cs, rfl, state2, slots, form, pushed⟩, ended', keyed, keeps, logged, left⟩
  have slots1 : indices hs1 = (indices x.hosts).set node.state_slot.val { i with index := i.index } := by
    rw [layout_indices lay1]
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp slot
    exact (List.set_getElem_self inside).symm.trans (congrArg _ value)
  have form1 : tabled hs1 = tabled x.hosts := congrArg Prod.snd lay1
  cases completed with
  | none =>
    obtain ⟨rfl, rfl⟩ := ends
    obtain ⟨h', ready, C⟩ := done (boardOf x s1 i noCauses) state1 slots1 form1 (by simp [PairStep]) keyed_none (.refl _) install1
    exact ⟨_, y1, out1, h', _, ready, C, rest⟩
  | some hd =>
    obtain ⟨s2, i2, b, at2, slot2, ends', named, keys, K, _, _, R, hs2, stay⟩ :=
      pair_ended (x := { w with hosts := hs1, superseded_timers := cs }) whole ends
    subst named stay
    have at2 : (states hs1)[node.state_slot.val]? = some s2 := at2
    have slot2 : (indices hs1)[node.state_slot.val]? = some i2 := slot2
    rw [state1, List.getElem?_set_self fits] at at2
    rw [slots1, List.getElem?_set_self fitsI] at slot2
    cases at2
    cases slot2
    have state2 : states hs2 = (states hs1).set node.state_slot.val _ := R.hosts
    have slots2 : indices hs2 = (indices hs1).set node.state_slot.val _ := R.slots
    rw [state1, List.set_set] at state2
    rw [slots1, List.set_set] at slots2
    let port := (boardOf x s1 i noCauses).port
    have ended' := PairEnds.port ends' port
    obtain ⟨h', ready, C⟩ := done { b with port := port } state2 slots2 (Eq.trans R.form form1)
      (by simp only [Option.map_some, PairStep]; rw [← T.net]; exact ended') (keys keyed_none) (K.port _ _ rfl K.tickers.symm) install1
    exact ⟨_, y1, out1, h', _, ready, C, rest⟩

/-- **`try_sack_arrival` for an acknowledgment, on the shipped code.** The host asks for the row of BBR first. -/
theorem sack_called {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor} {blank out : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (own : node.id = a.target)
    (kind : sackRole p.kind = some true)
    (departs : ∀ {s i h1 position nodes step}, (states x.hosts)[node.state_slot.val]? = some s → (indices x.hosts)[node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index p.flow = ok (some position, i.index) →
      scalar.host.bbr.step { node := node.id, nodes := nodes, flow := p.flow, now := a.key.time_ns } s position (.Feedback p) = ok (.Ok step, h1) →
      ∀ c ∈ step.departure, c.target = node.id ∧ c.kind = .PacingTimer)
    (run : scalar.host.TransitionState.try_sack_arrival SPRAY x node a p blank = ok (.Ok true, y, out)) :
    ∃ w z y1 out1 s s1 h' i b position nodes plan superseded ended events ready,
      SackCalled SPRAY x w z y1 node a p s s1 h' i b position nodes plan superseded ended events ready blank out1 ∧
        scalar.host.TransitionState.activate_causes SPRAY y1 node a b.causes out1 = ok (.Ok (), y, out) := by
  obtain ⟨x0, w, note, ends, which⟩ := sack_ack kind run
  have mid : (∃ sp, x0 = { x with spray := sp }) ∧ KeepsPaths x x0 := by
    split at note
    · exact path_noted note
    · cases same note; exact ⟨⟨x.spray, rfl⟩, .of rfl rfl⟩
  obtain ⟨hosts0, node0, logged, taken⟩ := ended store mid.1 mid.2 ends
  have wholeW : w.local_node = none := node0.trans whole
  rcases which with ⟨asked, run⟩ | ⟨asked, run⟩
  · unfold scalar.host.TransitionState.host_sack_ack at run
    obtain ⟨⟨r, v⟩, steps, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok step =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    -- The host exists, because the step ran on it.
    obtain ⟨s, i, hostW, slotW⟩ := stepped_there wholeW steps
    obtain ⟨position, s1, nodes, size, first, one, hs1, rfl, lay1, state1⟩ := stepped wholeW hostW slotW steps
    have T := taken (hosts0 ▸ hostW)
    obtain ⟨v2, push, run⟩ := bound run
    obtain ⟨cs, rfl, pushed⟩ : ∃ cs, v2 = { w with hosts := hs1, superseded_timers := cs } ∧ cs.val = w.superseded_timers.val ++ step.superseded.toList := by
      cases sup : step.superseded with
      | none => rw [sup] at push; cases same push; exact ⟨_, rfl, by simp⟩
      | some t =>
        rw [sup] at push
        obtain ⟨cs, one, push⟩ := bound push
        cases same push
        exact ⟨cs, rfl, by rw [DispatchProof.Route.pushed one]; rfl⟩
    obtain ⟨causes, fresh, run⟩ := bound run
    obtain ⟨z, y1, out1, h', b, ready, F, act⟩ := fed_rest (plan := step.plan) (completed := step.completed) (superseded := step.superseded)
      (events := []) (Install := fun z y1 out1 =>
        scalar.host.TransitionState.install_tcp_attempts SPRAY z node a step.plan blank = ok (.Ok (), y1, out1))
      wholeW hosts0 T hostW slotW first size (.plain (fun on => (nomatch (paced_probe wholeW hostW asked).mpr on)) one) rfl lay1 state1 pushed logged
      (by
        intro z y1 h out1 whole at2 store _ install
        simp only [List.append_nil]
        have same' : states z.hosts = (states z.hosts).set node.state_slot.val h := by
          obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2
          exact (List.set_getElem_self inside).symm.trans (congrArg _ value)
        exact installed_on (x := z) (h := h) (h1 := h) (hsm := z.hosts) whole at2 store own same' rfl ⟨rfl, rfl, rfl, rfl⟩ install) (by
        cases over : step.completed with
        | none =>
          rw [over] at run
          dsimp only at run
          obtain ⟨⟨r, y1, out1⟩, install, rest⟩ := bound run
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
          | Ok _ =>
          simp only [bind_ok, uncurry] at rest
          exact ⟨_, y1, out1, causes, causes, fresh, ⟨rfl, rfl⟩, install, rest⟩
        | some hd =>
          rw [over] at run
          dsimp only at run
          obtain ⟨⟨r, z1, causes'⟩, complete, run⟩ := bound run
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok _ =>
          simp only [bind_ok, uncurry] at run
          obtain ⟨⟨r, y1, out1⟩, install, rest⟩ := bound run
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
          | Ok _ =>
          simp only [bind_ok, uncurry] at rest
          exact ⟨z1, y1, out1, causes', causes, fresh, complete, install, rest⟩)
    exact ⟨w, z, y1, out1, s, s1, h', i, b, position, nodes, _, _, _, _, ready, F, act⟩
  · obtain ⟨step, v, x3, y1, out1, none_, causes, steps, fresh, ends', install, act⟩ := OnSpec.Bbr.ack_ran run
    obtain ⟨s, i, hostW, slotW⟩ : ∃ s i, (states w.hosts)[node.state_slot.val]? = some s ∧ (indices w.hosts)[node.state_slot.val]? = some i :=
      have ⟨_, _, _, _, _, _, _, place, _⟩ := steps
      position_there wholeW place
    obtain ⟨position, s1, nodes, size, first, one, hs1, cs, shape, lay1, state1, pushed⟩ := bbr_stepped wholeW hostW slotW steps
    have T := taken (hosts0 ▸ hostW)
    have on := (paced_probe wholeW hostW asked).mp rfl
    obtain ⟨z, y1, out1, h', b, ready, F, act⟩ := fed_rest (plan := step.plan) (completed := step.completed) (superseded := step.superseded)
      (events := step.departure.toList) (Install := fun z y1 out1 =>
        OnSpec.Bbr.Installed SPRAY z node a step blank y1 out1)
      wholeW hosts0 T hostW slotW first size (.paced on one) shape lay1 state1 pushed logged
      (fun {z y1 h out1} whole at2 store _ install => poured_on (x := z) (h := h) (h1 := h) (hsm := z.hosts) whole at2 store own
        (by obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at2; exact (List.set_getElem_self inside).symm.trans (congrArg _ value)) rfl
        ⟨rfl, rfl, rfl, rfl⟩ (departs T.host (hosts0 ▸ slotW) first one) install)
      ⟨x3, y1, out1, causes, none_, fresh, ends', install, act⟩
    exact ⟨w, z, y1, out1, s, s1, h', i, b, position, nodes, _, _, _, _, ready, F, act⟩

end DispatchProof.HostArm
