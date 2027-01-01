import Proof.Dispatch.LinkTable
import Proof.Dispatch.PacketWalks
import Proof.Dispatch.TableChecks
import Proof.Dispatch.TcpTimeoutArm

/-! # Returns of the validator that stand for facts about an image

Each definition says that one extracted function of the validator accepted the tables of the image. The
theorems prove the facts that a run needs from these returns. The functions that the validator passes
to a check are not extracted. `flows::check` and `ports::check` need nothing of them. Of
`packets::check` one thing is read (`Carried`): a token of a compute stage belongs to a sender. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open HostArm (kindOf)

/-- `flows::check` accepted the flows of the image. -/
def Routed (im : Image) : Prop :=
  ∃ (E A B : Type) (sender : core.ops.function.FnMut A image.FlowDescriptor (core.result.Result Unit E))
    (carrier : core.ops.function.Fn B image.FlowDescriptor validate.flows.Carrier) (a a' : A) (b : B),
    validate.flows.check sender carrier im.nodes.deref im.links.deref im.switch_states.deref im.flows.deref a b = ok (.Ok (), a')

/-- The switch-port check selected by the validator accepted the image. -/
def Homed (im : Image) : Prop :=
  ∃ (E A B C : Type)
    (room : core.ops.function.Fn A (image.NodeDescriptor × Std.Usize × image.SwitchQueueState) (core.result.Result Unit E))
    (claim : core.ops.function.FnMut B (image.NodeDescriptor × event.LinkId) (core.result.Result Unit E))
    (service : core.ops.function.Fn C (image.NodeDescriptor × Std.Usize × image.SwitchQueueState × event.LinkId) (core.result.Result Unit E))
    (r : A) (k k' : B) (v : C),
    (if Routing.adaptive im then validate.ports.check_switches else validate.ports.check) room claim service im.nodes.deref im.links.deref im.switch_states.deref r k v = ok (.Ok (), k')

theorem Homed.one {im : Image} (ordinary : Routing.adaptive im = false) :
    Homed im ↔ ∃ (E A B C : Type)
    (room : core.ops.function.Fn A (image.NodeDescriptor × Std.Usize × image.SwitchQueueState) (core.result.Result Unit E))
    (claim : core.ops.function.FnMut B (image.NodeDescriptor × event.LinkId) (core.result.Result Unit E))
    (service : core.ops.function.Fn C (image.NodeDescriptor × Std.Usize × image.SwitchQueueState × event.LinkId) (core.result.Result Unit E))
    (r : A) (k k' : B) (v : C),
    validate.ports.check room claim service im.nodes.deref im.links.deref im.switch_states.deref r k v = ok (.Ok (), k') := by
  simp only [Homed, ordinary, Bool.false_eq_true, ite_false]

/-- `packets::check` accepted the packets of the image. The packets that its first function takes for tokens of
    a compute stage belong to a flow with a sender: the validator looks them up in the table of senders. -/
def Carried (im : Image) : Prop :=
  ∃ (E C O F W T : Type) (compute : core.ops.function.Fn C image.PacketDescriptor Bool)
    (owned : core.ops.function.Fn O (image.PacketDescriptor × image.FlowDescriptor) Bool)
    (frame : core.ops.function.Fn F (image.PacketDescriptor × image.FlowDescriptor) (core.result.Result Unit E))
    (way : core.ops.function.Fn W (image.PacketDescriptor × image.FlowDescriptor) validate.packets.Way)
    (note : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit)
    (c : C) (o : O) (f : F) (w : W) (a b : T),
    validate.packets.check compute owned frame way note im.links.deref im.flows.deref im.initial_packets.deref c o f w a =
        ok (.Ok (), b) ∧
      ∀ q ∈ im.initial_packets.val, compute.call c q = ok true → ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = q.flow

variable {im : Image}

theorem Routed.classed (routed : Routed im) : SwitchArrive.Classed im := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := routed
  exact flows_classed run

theorem Homed.homed (homed : Homed im) : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∃ egress l, q.egress_link = some egress ∧ HostArm.linkOf im egress = some l ∧ l.source = n.id := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run⟩ := homed
  split at run
  · exact switches_homed run
  · exact fun n mem kind s at' => (ports_homed run n mem kind s at').2

/-- A ramp that marks on arrival and one that marks on departure never
    share a switch. This also holds at the boundary of a saved run. -/
theorem Homed.one_mark (homed : Homed im) {n : image.NodeDescriptor}
    (mem : n ∈ im.nodes.val) (kind : n.kind = .Switch) {s : image.SwitchState}
    (at' : im.switch_states.val[n.state_slot.val]? = some s) :
    AdaptiveProof.OneMark s.queues.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run⟩ := homed
  split at run
  · exact (AdaptiveProof.check_switches_ports run (by simpa [slice_val] using mem) kind
      (ss := s) (by simpa [slice_val] using at')).2.1
  · obtain ⟨q, one⟩ := List.length_eq_one_iff.mp (ports_homed run n mem kind s at').1
    rw [one]
    exact AdaptiveProof.OneMark.single

theorem Carried.full (carried : Carried im) : ∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → 1 ≤ q.size_bytes.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, _⟩ := carried
  exact packets_full run

theorem Carried.zero (carried : Carried im) :
    ∀ q ∈ im.initial_packets.val, kindOf q.kind = .rocePacingTimer → q.size_bytes.val = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, _⟩ := carried
  exact packets_zero run

/-- The engine finds a flow of a dense table by its id. -/
theorem flow_found (ids : validate.structure.flow_ids im.flows.deref = ok (.Ok ())) {f : image.FlowDescriptor} (mem : f ∈ im.flows.val) :
    HostArm.flowOf im f.id = some f := by
  obtain ⟨i, low, eq⟩ := List.getElem_of_mem (show f ∈ im.flows.deref.val by rwa [slice_val])
  have own : f.id.val = i := by rw [← eq]; exact flow_ids_dense ids i low
  have index : (UScalar.cast .Usize f.id).val = i := by
    rw [UScalar.cast_val_eq, own]
    refine Nat.mod_eq_of_lt ?_
    have := (Slice.len im.flows.deref).hBounds
    have : (Slice.len im.flows.deref).val = im.flows.deref.val.length := Slice.len_val _
    simp only [UScalarTy.Usize_numBits_eq] at *
    omega
  have round : UScalar.cast .U64 (UScalar.cast .Usize f.id) = f.id := UScalar.eq_of_val_eq (by rw [slot_back, index, own])
  have look : validate.packets.flow_at im.flows.deref f.id = ok (some f) := by
    have inside : UScalar.cast .Usize f.id < Slice.len im.flows.deref := by simpa [UScalar.lt_equiv, index] using low
    unfold validate.packets.flow_at
    simp only [lift, bind_ok, round, inside, ↓reduceIte]
    rw [PfcControl.Validated.at_index (by rw [index]; exact List.getElem?_eq_some_iff.mpr ⟨low, eq⟩), bind_ok]
    simp [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
  exact flow_at_iff look rfl

/-- **Each packet of the image has a flow**, if each sender has one. -/
theorem Carried.known (carried : Carried im) (ids : validate.structure.flow_ids im.flows.deref = ok (.Ok ()))
    (senders : ∀ t ∈ im.host_states.val, ∀ g ∈ t.generators.val, ∃ f ∈ im.flows.val, f.id = g.flow) :
    ∀ q ∈ im.initial_packets.val, ∃ f, HostArm.flowOf im q.flow = some f := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, computes⟩ := carried
  intro q mem
  refine (packets_known run q mem).elim id fun token => ?_
  obtain ⟨t, inT, g, inG, own⟩ := computes q mem token
  obtain ⟨f, inF, id⟩ := senders t inT g inG
  exact ⟨f, by rw [← own, ← id]; exact flow_found ids inF⟩

/-- **The target of each event is a node** (`structure::initial_events`). -/
theorem scanned_targets (scan : Nonempty (Scanned im.nodes.deref im.initial_events.deref))
    (ids : validate.structure.node_ids im.nodes.deref = ok (.Ok ())) :
    ∀ e ∈ im.initial_events.val, e.target.val < im.nodes.val.length := by
  obtain ⟨scan⟩ := scan
  intro e mem
  obtain ⟨j, low, rfl⟩ := List.getElem_of_mem (show e ∈ im.initial_events.deref.val by rwa [slice_val])
  obtain ⟨n, inside, own, _⟩ := (scan.headers j low).target
  obtain ⟨i, low', rfl⟩ := List.getElem_of_mem inside
  rw [← own, node_ids_dense ids i low']
  simpa [slice_val] using low'

/-! ## Relays -/

section Relays

open Route

variable {links : Slice image.LinkDescriptor} {nodes : Slice image.NodeDescriptor} {switches : Slice image.SwitchState}
  {path : Slice event.LinkId} {start terminal : event.NodeId}

/-- A hop that is not the last one leads to a switch. -/
private theorem hop_relays {step : Usize} {source target : event.NodeId} {visited : Slice validate.PhysicalLocation}
    {place : validate.PhysicalLocation} (more : step.val + 1 < path.val.length)
    (run : validate.route.hop links nodes switches path step source terminal visited = ok (.Ok (place, target))) :
    validate.route.forwards nodes target = ok true := by
  unfold validate.route.hop at run
  obtain ⟨id, _, run⟩ := bound run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨link, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨after, add, run⟩ := bound run
  obtain ⟨aim, _, run⟩ := bound run
  obtain ⟨spot, _, run⟩ := bound run
  have inner : after ≠ path.len := fun last => by
    have := next_step add; rw [last] at this; simp at this; omega
  simp only [inner, ite_false] at run
  obtain ⟨other, _, run⟩ := bound run
  rw [places_differ, bind_ok] at run
  by_cases eq : spot = other
  · simp only [eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at run
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, relays, run⟩ := bound run
    cases b with
    | false => simp at run
    | true => simp only [ite_true] at run; cases same run; exact relays
  · simp [eq] at run

private theorem walk_relays (left : Nat) : ∀ {visited : alloc.vec.Vec validate.PhysicalLocation} {source : event.NodeId} {step last : Usize},
    path.val.length - step.val = left →
    validate.route.check_loop1 links nodes switches path terminal visited source step = ok (none, last) →
    ∀ k id, step.val < k → path.val[k]? = some id → validate.route.forwards nodes (sourceOf links id) = ok true := by
  induction left with
  | zero =>
    intro _ _ step _ gap _ k id later at'
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ left ih =>
    intro visited source step last gap run k id later at'
    have low := (List.getElem?_eq_some_iff.mp at').1
    rw [validate.route.check_loop1] at run
    have here : step < path.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ite_true] at run
    obtain ⟨r, moved, run⟩ := bound run
    cases r with
    | Err rule => simp at run
    | Ok pair =>
    obtain ⟨place, target⟩ := pair
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨after, add, run⟩ := bound run
    have value := next_step add
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt later) with eq | more
    · obtain rfl : k = step.val + 1 := eq.symm
      have head := (hop moved).2.1
      rw [List.drop_eq_getElem_cons low] at head
      obtain rfl : path.val[step.val + 1] = id := (List.getElem?_eq_some_iff.mp at').2
      obtain rfl : sourceOf links path.val[step.val + 1] = target := by simpa [lps, List.getElem?_eq_getElem low] using head
      exact hop_relays low moved
    · exact ih (by omega) run k id (by omega) at'

private theorem check_relays (run : validate.route.check links nodes switches path start terminal = ok (.Ok ())) :
    ∀ id ∈ path.val.tail, validate.route.forwards nodes (sourceOf links id) = ok true := by
  unfold validate.route.check at run
  obtain ⟨known, _, run⟩ := bound run
  dsimp only at run
  split at run
  · simp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨broken, last⟩, loop, run⟩ := bound run
  cases broken with
  | some rule => simp at run
  | none =>
  intro id mem
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  exact walk_relays _ rfl loop (k + 1) id (by simp) (by simpa [List.getElem?_tail] using at')

end Relays

private theorem forwards_switch {nodes : Slice image.NodeDescriptor} (ids : validate.structure.node_ids nodes = ok (.Ok ()))
    {id : event.NodeId} (run : validate.route.forwards nodes id = ok true) {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (own : n.id = id) :
    n.kind = .Switch := by
  unfold validate.route.forwards at run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨m, got, run⟩ := bound run
  rw [Route.expected got] at look
  obtain ⟨inside, named⟩ := node_at_some look
  obtain ⟨i, low, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨j, low', rfl⟩ := List.getElem_of_mem inside
  obtain rfl : i = j := by
    rw [← node_ids_dense ids i low, ← node_ids_dense ids j low', own, named]
  cases is : nodes.val[i].kind with
  | Switch => rfl
  | Host => rw [is] at run; exact nomatch same run

private theorem no_path {p : alloc.vec.Vec event.LinkId} (run : alloc.vec.Vec.is_empty p = ok true) : p.val = [] := by
  unfold alloc.vec.Vec.is_empty at run
  simpa using same run

/-- **Only switches relay packets** on the routes of an accepted image (`flows::check`). -/
theorem Routed.relays (routed : Routed im) (ids : validate.structure.node_ids im.nodes.deref = ok (.Ok ())) :
    ∀ f ∈ im.flows.val, ∀ path ∈ [f.route.val, f.reverse_route.val], ∀ l ∈ path.tail,
      ∀ n ∈ im.nodes.val, n.id = Route.sourceOf im.links.deref l → n.kind = .Switch := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := routed
  intro f mem path listed l inside n declared own
  suffices relays : validate.route.forwards im.nodes.deref (Route.sourceOf im.links.deref l) = ok true from
    forwards_switch ids relays (by simpa [slice_val] using declared) own
  obtain ⟨s, t, here⟩ := flows_run run f mem
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  obtain ⟨⟨r, _⟩, _, here⟩ := bound here
  cases r with
  | Err => simp at here
  | Ok =>
  obtain ⟨r, _, here⟩ := bound here
  cases r with
  | Err => simp at here
  | Ok =>
  obtain ⟨c, _, here⟩ := bound here
  have none' : f.route.val = [] → f.reverse_route.val = [] → False := fun a b => by simp [a, b] at listed; subst listed; simp at inside
  cases c with
  | Routes =>
    obtain ⟨b, _, here⟩ := bound here
    cases b with
    | true => simp at here
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at here
    obtain ⟨r, forth, here⟩ := bound here
    cases r with
    | Err => simp at here
    | Ok =>
    obtain ⟨b, empty, here⟩ := bound here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact check_relays forth l (by simpa [slice_val] using inside)
    · cases b with
      | true => rw [no_path empty] at inside; simp at inside
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at here
      obtain ⟨r, back, here⟩ := bound here
      cases r with
      | Err => simp at here
      | Ok => exact check_relays back l (by simpa [slice_val] using inside)
  | Timer =>
    obtain ⟨b, _, here⟩ := bound here
    cases b with
    | false => simp at here
    | true =>
    simp only [↓reduceIte] at here
    obtain ⟨b, one, here⟩ := bound here
    cases b with
    | false => simp at here
    | true =>
    simp only [↓reduceIte] at here
    obtain ⟨b, two, here⟩ := bound here
    cases b with
    | false => simp at here
    | true => exact (none' (no_path one) (no_path two)).elim
  | Lane =>
    obtain ⟨b, off, here⟩ := bound here
    cases b with
    | false => simp at here
    | true =>
    unfold validate.channel.off_fabric at off
    obtain ⟨b, _, off⟩ := bound off
    cases b with
    | false => simp at off
    | true =>
    simp only [↓reduceIte] at off
    obtain ⟨b, one, off⟩ := bound off
    cases b with
    | false => simp at off
    | true => exact (none' (no_path one) (no_path off)).elim

end DispatchProof.Start
