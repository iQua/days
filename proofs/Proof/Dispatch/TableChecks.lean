import Proof.Adaptive.Ports
import Proof.Dispatch.Loops
import Proof.Dispatch.StartLanes
import Proof.Dispatch.StartPorts

/-! # What the loops of the validator say of flows, packet ids, ports and telemetry

Each theorem starts from the return of one extracted function of `validate.rs`, for the tables of
the image, and proves a premise of the first theorem. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model SwitchArm SwitchReady SwitchArrive

variable {im : Image}

/-! ## Packet ids -/

private theorem ids_ascend {packets : Slice image.PacketDescriptor} (n : Nat) : ∀ {i : Usize}, packets.val.length - i.val = n →
    0 < i.val → validate.structure.packet_ids_loop packets i = ok (.Ok ()) →
    ∀ j, i.val ≤ j → ∀ a b, packets.val[j - 1]? = some a → packets.val[j]? = some b → a.id.val < b.id.val := by
  induction n with
  | zero =>
    intro i gap _ _ j le a b _ at'
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ n ih =>
    intro i gap pos run j le a b before at'
    rw [validate.structure.packet_ids_loop] at run
    have inside : i < Slice.len packets := below.mpr (by omega)
    simp only [inside, ↓reduceIte] at run
    obtain ⟨q, here, run⟩ := bound run
    obtain ⟨k, sub, run⟩ := bound run
    obtain ⟨p, prior, run⟩ := bound run
    split at run
    · simp at run
    rename_i order
    obtain ⟨next', add, run⟩ := bound run
    have value := next add
    have back : k.val = i.val - 1 := by
      have := UScalar.sub_equiv i 1#usize
      rw [sub] at this
      obtain ⟨_, eq, _⟩ := this
      have : (1#usize : Usize).val = 1 := rfl
      omega
    rcases Nat.eq_or_lt_of_le le with rfl | less
    · have here := slice_at here
      have prior := slice_at prior
      rw [back, before] at prior
      rw [at'] at here
      cases prior; cases here
      simpa [UScalar.le_equiv] using order
    · exact ih (by omega) (by omega) run j (by omega) a b before at'

/-- **The packets of the image have different ids** (`structure::packet_ids`). -/
theorem packet_ids_nodup (run : validate.structure.packet_ids im.initial_packets.deref = ok (.Ok ())) :
    (im.initial_packets.val.map (·.id.val)).Nodup := by
  have step := ids_ascend _ rfl (by decide) run
  have pair : (im.initial_packets.val.map (·.id.val)).IsChain (· < ·) := by
    rw [List.isChain_iff_getElem]
    intro i low
    simp only [List.length_map] at low
    simp only [List.getElem_map]
    exact step (i + 1) (by change 1 ≤ i + 1; omega) _ _
      (by rw [slice_val]; exact List.getElem?_eq_getElem (by omega)) (by rw [slice_val]; exact List.getElem?_eq_getElem low)
  exact (List.isChain_iff_pairwise.mp pair).imp fun less => Nat.ne_of_lt less

/-! ## Flows -/

section Flows

variable {E A B : Type} {sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E)}
  {carrier : core.ops.function.Fn B image.FlowDescriptor validate.flows.Carrier} {a a' : A} {b : B}

/-- **Every flow of an accepted image passed `flows::flow`.** -/
theorem flows_run (run : validate.flows.check sender carrier im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a b =
      ok (.Ok (), a')) :
    ∀ f ∈ im.flows.val, ∃ s t, validate.flows.flow sender carrier im.nodes.deref im.links.deref im.switch_states.deref f s b =
      ok (.Ok (), t) := by
  have all := runs (l := im.flows.val) (step := fun f s t =>
      validate.flows.flow sender carrier im.nodes.deref im.links.deref im.switch_states.deref f s b = ok (.Ok (), t))
    (loop := fun s i => validate.flows.check_loop sender carrier im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref s b i)
    (b := a') (fun s i run => by
      rw [validate.flows.check_loop] at run
      split at run
      · obtain ⟨f, read, run⟩ := bound run
        obtain ⟨⟨r, t⟩, here, run⟩ := bound run
        cases r with
        | Err => simp at run
        | Ok =>
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨f, t, j, by simpa using slice_at read, here, add, run⟩
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) run
  intro f mem
  obtain ⟨s, t, _, _, _, here, _⟩ := all.each f (by simpa using mem)
  exact ⟨s, t, here⟩

/-- **Each flow has two valid classes** (`flows::check`). -/
theorem flows_classed (run : validate.flows.check sender carrier im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a b =
      ok (.Ok (), a')) : Classed im := by
  intro id f found
  obtain ⟨s, t, here⟩ := flows_run run f (by simpa using (Wiring.flow_known found).1)
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  rename_i one two
  simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at one two
  have : (7#u8 : U8).val = 7 := rfl
  omega

end Flows

/-! ## Telemetry -/

private theorem queues_quiet {queues : Slice image.SwitchQueueState} (n : Nat) : ∀ {i : Usize}, queues.val.length - i.val = n →
    scalar.queues_have_int_loop queues i = ok false → ∀ q ∈ queues.val.drop i.val, intOf q.pfc = none := by
  induction n with
  | zero => intro i gap _ q mem; rw [List.drop_eq_nil_of_le (by omega)] at mem; cases mem
  | succ n ih =>
    intro i gap run q mem
    rw [scalar.queues_have_int_loop] at run
    have inside : i < Slice.len queues := below.mpr (by omega)
    simp only [inside, ↓reduceIte] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain ⟨o, state, run⟩ := bound run
    have view : o = intOf p.pfc := by
      unfold image.SwitchQueueState.int_state at state
      rcases h : p.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> simp only [h] at state
      case some.Sack => rcases port with ⟨_, _, _ | _, _⟩ <;> simp only [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, lift, bind_ok] at state <;> cases same state <;> rfl
      all_goals cases same state; rfl
    split at run
    · simp at run
    rename_i quiet
    obtain ⟨j, add, run⟩ := bound run
    have value := next add
    rw [drop_at (slice_at read)] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [← view]; cases o <;> simp_all [core.option.Option.is_some]
    · exact ih (by omega) run q (by rwa [value])

private theorem switches_quiet {switches : Slice image.SwitchState} (n : Nat) : ∀ {i : Usize}, switches.val.length - i.val = n →
    scalar.switches_have_int_loop switches i = ok false →
    ∀ s ∈ switches.val.drop i.val, ∀ q ∈ s.queues.val, intOf q.pfc = none := by
  induction n with
  | zero => intro i gap _ q mem; rw [List.drop_eq_nil_of_le (by omega)] at mem; cases mem
  | succ n ih =>
    intro i gap run s mem
    rw [scalar.switches_have_int_loop] at run
    have inside : i < Slice.len switches := below.mpr (by omega)
    simp only [inside, ↓reduceIte] at run
    obtain ⟨p, read, run⟩ := bound run
    obtain ⟨o, state, run⟩ := bound run
    cases o with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨j, add, run⟩ := bound run
    have value := next add
    rw [drop_at (slice_at read)] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · intro q mem
      exact queues_quiet _ rfl state q (by simpa using mem)
    · exact ih (by omega) run s (by rwa [value])

/-- **A run without HPCC has no port with telemetry**: the flag of the driver is the return of
    `image_has_hpcc`. -/
theorem flag_telemetric {HPCC : Bool} (run : scalar.image_has_hpcc im = ok HPCC) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Telemetric HPCC q.pfc := by
  rintro s inS q inQ rfl
  unfold scalar.image_has_hpcc at run
  obtain ⟨hosts, _, run⟩ := bound run
  cases hosts with
  | true => simp at run
  | false =>
  obtain ⟨telemetry, switches, run⟩ := bound run
  cases telemetry with
  | true => simp at run
  | false => exact switches_quiet _ rfl switches s (by simpa using inS) q inQ

/-! ## Ports -/

section Ports

variable {E A B C : Type}
  {room : core.ops.function.Fn A (image.NodeDescriptor × Std.Usize × image.SwitchQueueState) (core.result.Result Unit E)}
  {claim : core.ops.function.FnMut B (image.NodeDescriptor × event.LinkId) (core.result.Result Unit E)}
  {service : core.ops.function.Fn C (image.NodeDescriptor × Std.Usize × image.SwitchQueueState × event.LinkId) (core.result.Result Unit E)}
  {r : A} {k k' : B} {v : C}

/-- **Every switch LP of an accepted image passed `ports::port`.** -/
theorem ports_run (run : validate.ports.check room claim service im.nodes.deref im.links.deref im.switch_states.deref r k v = ok (.Ok (), k')) :
    ∀ n ∈ im.nodes.val, n.kind = .Switch → ∃ s t,
      validate.ports.port room claim service im.links.deref im.switch_states.deref n r s v = ok (.Ok (), t) := by
  have all := runs (l := im.nodes.val) (step := fun n s t => n.kind = .Switch →
      validate.ports.port room claim service im.links.deref im.switch_states.deref n r s v = ok (.Ok (), t))
    (loop := fun s i => validate.ports.check_loop room claim service im.nodes.deref im.links.deref im.switch_states.deref r s v i)
    (b := k') (fun s i run => by
      rw [validate.ports.check_loop] at run
      split at run
      · obtain ⟨n, read, run⟩ := bound run
        have at' : im.nodes.val[i.val]? = some n := by simpa using slice_at read
        obtain ⟨b, kind, run⟩ := bound run
        cases is : n.kind with
        | Host =>
          rw [is] at kind; cases same kind
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨n, s, j, at', fun no => (nomatch is.symm.trans no), add, run⟩
        | Switch =>
          rw [is] at kind; cases same kind
          simp only [↓reduceIte] at run
          obtain ⟨⟨o, t⟩, here, run⟩ := bound run
          cases o with
          | Err => simp at run
          | Ok =>
            obtain ⟨j, add, run⟩ := bound run
            exact .inr ⟨n, t, j, at', fun _ => here, add, run⟩
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below] using out, rfl⟩) run
  intro n mem kind
  obtain ⟨s, t, _, _, _, here, _⟩ := all.each n (by simpa using mem)
  exact ⟨s, t, here kind⟩

private theorem loop_homed {n : image.NodeDescriptor} {s : image.SwitchState} {a b : B}
    (here : validate.ports.port_loop room claim service im.links.deref n.id n.kind n.state_slot r a v s.queues 0#usize = ok (.Ok (), b)) :
    ∀ q ∈ s.queues.val, ∃ egress l, q.egress_link = some egress ∧ HostArm.linkOf im egress = some l ∧ l.source = n.id := by
  have all := runs (l := s.queues.val) (step := fun q x y => ∃ i,
      validate.ports.queue room claim service im.links.deref ⟨n.id, n.kind, n.state_slot⟩ i q r x v = ok (.Ok (), y))
    (loop := fun x i => validate.ports.port_loop room claim service im.links.deref n.id n.kind n.state_slot r x v s.queues i)
    (b := b) (fun x i run => by
      rw [validate.ports.port_loop] at run
      split at run
      · obtain ⟨q, read, run⟩ := bound run
        obtain ⟨⟨o, y⟩, here, run⟩ := bound run
        cases o with
        | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        | Ok =>
          obtain ⟨_, went, run⟩ := bound run
          cases same went
          obtain ⟨j, add, run⟩ := bound run
          exact .inr ⟨q, y, j, vec_at read, ⟨i, here⟩, add, run⟩
      · rename_i out
        cases same run
        exact .inl ⟨by simpa [below_vec] using out, rfl⟩) here
  intro q mem
  obtain ⟨x, y, _, _, _, ⟨i, here⟩, _⟩ := all.each q (by simpa using mem)
  unfold validate.ports.queue at here
  obtain ⟨o, _, here⟩ := bound here
  cases o with
  | Err => simp at here
  | Ok =>
  dsimp only at here
  cases link : q.egress_link with
  | none => rw [link] at here; simp at here
  | some egress =>
  rw [link] at here
  dsimp only at here
  obtain ⟨⟨o, _⟩, _, here⟩ := bound here
  cases o with
  | Err => simp at here
  | Ok =>
  obtain ⟨o, look, here⟩ := bound here
  cases o with
  | none => simp at here
  | some l =>
  obtain ⟨atLink, named⟩ := (link_at_iff look l).mp rfl
  obtain ⟨other, eq, here⟩ := bound here
  cases other with
  | true => simp at here
  | false =>
  refine ⟨egress, l, rfl, link_found (by simpa using atLink) named, ?_⟩
  simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using eq

/-- Both branches run the same queue check. Their outer length tests differ. -/
private theorem every_port_checked {n : image.NodeDescriptor} {s : image.SwitchState} {a b : B} {i : Usize}
    (here : validate.ports.every_port_loop0 room claim service im.links.deref n.id n.kind n.state_slot r a v s.queues i = ok (.Ok (), b) ∨
      validate.ports.every_port_loop1 room claim service im.links.deref n.id n.kind n.state_slot r a v s.queues i = ok (.Ok (), b)) :
    validate.ports.port_loop room claim service im.links.deref n.id n.kind n.state_slot r a v s.queues i = ok (.Ok (), b) := by
  rw [validate.ports.port_loop.eq_def]
  rcases here with here | here
  all_goals
    first | rw [validate.ports.every_port_loop0.eq_def] at here | rw [validate.ports.every_port_loop1.eq_def] at here
    dsimp only at here ⊢
    split at here
    · rename_i inside
      obtain ⟨q, read, here⟩ := bound here
      obtain ⟨⟨o, y⟩, checked, here⟩ := bound here
      cases o with
      | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at here
      | Ok =>
        obtain ⟨_, went, here⟩ := bound here
        cases same went
        obtain ⟨j, add, here⟩ := bound here
        have later := next add
        simp only [inside, ite_true, read, checked, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, add]
        have low : i.val < s.queues.val.length := inside
        refine every_port_checked (n := n) (s := s) ?_
        first | exact .inl here | exact .inr here
    · rename_i end'
      rw [ite_eq_right end']
      exact here
termination_by s.queues.val.length - i.val
decreasing_by all_goals omega

/-- The link recorded at every adaptive port is a link out of its owner. -/
theorem switches_homed (run : validate.ports.check_switches room claim service im.nodes.deref im.links.deref im.switch_states.deref r k v = ok (.Ok (), k')) :
    ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
      ∀ q ∈ s.queues.val, ∃ egress l, q.egress_link = some egress ∧ HostArm.linkOf im egress = some l ∧ l.source = n.id := by
  intro n mem kind s at'
  obtain ⟨_, _, a, b, here⟩ := AdaptiveProof.check_switches_ports run (by simpa [slice_val] using mem) kind
    (ss := s) (by simpa [slice_val] using at')
  exact loop_homed (im := im) (n := n) (s := s) (every_port_checked (im := im) (n := n) (s := s) here)

/-- **A switch LP has exactly one queue, and the link of the queue starts at the LP**
    (`ports::check`). This is `homed` of `Linking`. -/
theorem ports_homed (run : validate.ports.check room claim service im.nodes.deref im.links.deref im.switch_states.deref r k v = ok (.Ok (), k')) :
    ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
      s.queues.val.length = 1 ∧
      ∀ q ∈ s.queues.val, ∃ egress l, q.egress_link = some egress ∧ HostArm.linkOf im egress = some l ∧ l.source = n.id := by
  intro n mem kind s at'
  obtain ⟨a, b, here⟩ := ports_run run n mem kind
  unfold validate.ports.port at here
  simp only [lift, bind_ok] at here
  obtain ⟨p, read, here⟩ := bound here
  have slot : (UScalar.cast .Usize n.state_slot).val = n.state_slot.val := by simp
  have read := slice_at read
  rw [slot, slice_val, at'] at read
  cases read
  split at here
  · simp at here
  rename_i one
  refine ⟨by simpa [UScalar.eq_equiv] using one, ?_⟩
  exact loop_homed (im := im) (n := n) (s := s) here

end Ports

end DispatchProof.Start
