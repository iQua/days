import Proof.Local.HostArrival
import Proof.Local.Selective

/-! # A packet arrives at a host

`host_remote_arrival` reads the packet and calls the handler of its kind. The translation of the dispatcher repeats its
tail for each kind and each way through the selective step. `arrive` is the same program without the repetition. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open StoreProof (StoreInv payloadOf)

abbrev Out := (core.result.Result Unit scalar.ExecutionError) × State × (alloc.vec.Vec event.Event)

/-- A packet without a transport of its own. -/
def plainly (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (flow : image.FlowDescriptor) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out := do
  let (r, y) ← scalar.host.TransitionState.note_plain_packet x n flow p
  match r with
  | .Err e => ok (.Err e, y, children)
  | .Ok end' =>
    let feedback ← image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq p.kind .Feedback
    if feedback = true ∧ p.ecn_marked = true then
      let (r, z) ← scalar.host.TransitionState.note_marked_choice SPRAY y p parent
      match r with
      | .Err e => ok (.Err e, z, children)
      | .Ok _ => let (r, u) ← scalar.host.TransitionState.deliver SPRAY z n.id parent p end'; ok (r, u, children)
    else
      let (r, z) ← scalar.host.TransitionState.deliver SPRAY y n.id parent p end'; ok (r, z, children)

/-- The host is an end of the flow of the packet. -/
def ending (at' : event.NodeId) (flow : image.FlowDescriptor) (n : Node) (x : State) (children : alloc.vec.Vec event.Event) (handler : Result Out) : Result Out := do
  let r ← scalar.host.endpoint n.id at' flow.id
  match r with
  | .Err e => ok (.Err e, x, children)
  | .Ok _ => handler

/-- The handler for each kind of packet. -/
def arrive (SPRAY : Bool) (x : State) (n : Node) (parent : event.Event) (p : Packet) (children : alloc.vec.Vec event.Event) : Result Out := do
  let r ← scalar.TransitionState.flow x p.flow
  match r with
  | .Err e => ok (.Err e, x, children)
  | .Ok flow =>
    match p.kind with
    | .TcpData header =>
      let r ← scalar.tcp.arrival_profile n.id flow.target flow.id flow.dctcp
      match r with
      | .Err e => ok (.Err e, x, children)
      | .Ok dctcp => scalar.host.TransitionState.host_tcp_data_arrival SPRAY dctcp x n parent p header children
    | .TcpAck header =>
      let r ← scalar.tcp.arrival_profile n.id flow.source flow.id flow.dctcp
      match r with
      | .Err e => ok (.Err e, x, children)
      | .Ok dctcp => scalar.host.TransitionState.host_tcp_ack_arrival SPRAY dctcp x n parent p header children
    | .DcqcnCnp _ => ending flow.source flow n x children do
        let (r, y) ← scalar.host.TransitionState.host_dcqcn_cnp_arrival SPRAY x n parent p; ok (r, y, children)
    | .RoceData header => ending flow.target flow n x children (scalar.host.TransitionState.host_roce_data_arrival x n parent p header children)
    | .RoceAck header => scalar.host.TransitionState.host_roce_feedback_arrival x n parent p header false children
    | .RoceNack header => scalar.host.TransitionState.host_roce_feedback_arrival x n parent p header true children
    | .Pfc header => scalar.host.TransitionState.host_pfc_remote_arrival x n parent header children
    | .CreditReturn header => scalar.host.TransitionState.host_credit_return_arrival x n parent header children
    | .StageNotify => scalar.host.TransitionState.host_notify_arrival SPRAY x n parent p children
    | .Data => do
        let r ← scalar.host.TransitionState.dcqcn_receiver x n p.flow
        match r with
        | .Err e => ok (.Err e, x, children)
        | .Ok receiver =>
          match receiver with
          | none => plainly SPRAY x n parent flow p children
          | some position => ending flow.target flow n x children (scalar.host.TransitionState.host_dcqcn_data_arrival SPRAY x n parent p position children)
    | _ => plainly SPRAY x n parent flow p children

/-- An error passes `?` as it is. -/
theorem passed {α : Type} {e : scalar.ExecutionError} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame scalar.ExecutionError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The forms of one Rust program: `?` on a value, and an error on its way out. -/
macro "forms" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, passed, bind_ok, Bool.false_eq_true, ite_false, ite_true, true_and, false_and] $(l)?)

/-- Two forms of one program take the same steps. -/
macro "peel" : tactic => `(tactic| repeat' first
  | rfl
  | (refine congrArg (Std.bind _) (funext fun x => ?_)
     first | obtain ⟨_ | _, _, _⟩ := x | obtain ⟨_ | _, _⟩ := x | obtain _ | _ := x
     all_goals try forms)
  | split
  | simp_all)

/-- **The dispatcher of arrivals at a host**, without HPCC. -/
theorem arrival_eq {SPRAY : Bool} {x : State} {n : Node} {parent children} : scalar.host.TransitionState.host_remote_arrival false SPRAY x n parent children = (do
    let r ← scalar.TransitionState.packet x parent.payload
    match r with
    | .Err e => ok (.Err e, x, children)
    | .Ok p =>
      if x.has_selective_roce then
        let (r, y, c) ← scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x n parent p children
        match r with
        | .Err e => ok (.Err e, y, c)
        | .Ok true => ok (.Ok (), y, c)
        | .Ok false => arrive SPRAY y n parent p c
      else arrive SPRAY x n parent p children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  refine congrArg (Std.bind _) (funext fun r => ?_)
  obtain ⟨⟨id, flow, size, ecn, kind⟩⟩ | e := r
  swap
  · forms
  forms
  split
  · refine congrArg (Std.bind _) (funext fun x => ?_)
    obtain ⟨r, y, c⟩ := x
    rcases r with (_ | _) | e
    all_goals forms
    unfold arrive plainly ending; cases kind <;> peel
  · unfold arrive plainly ending; cases kind <;> peel

variable {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} {p : Packet} {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem plainly_agree {flow} (T : Twin n A o g l) (mine : A p.id.val) (out : p.id.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (plainly false g n parent flow p children) (plainly false l n parent flow p children) := by
  unfold plainly
  walk

theorem arrive_agree (T : Twin n A o g l) (mine : A p.id.val) (out : p.id.val ∉ waiting l) (key : p.id = parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (arrive false g n parent p children) (arrive false l n parent p children) := by
  have mine' : A parent.payload.val := key ▸ mine
  have out' : parent.payload.val ∉ waiting l := key ▸ out
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold arrive ending
  cases kind <;> walk
@[agree] theorem maybe_agree (T : Twin n A o g l) (mine : A p.id.val) (out : p.id.val ∉ waiting l) :
    Agree (Step fun a b x y => a = b ∧ (a = true ∧ Alongside n A o x y ∨ a = false ∧ x = (g, children) ∧ y = (l, children)))
      (scalar.host.TransitionState.host_remote_arrival_maybe_selective false g n parent p children) (scalar.host.TransitionState.host_remote_arrival_maybe_selective false l n parent p children) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  cases kind <;> walk

/-- The packet that arrived is the same in both engines. -/
theorem Twin.arrived (T : Twin n A o g l) {id : event.PayloadId} (mine : A id.val) {y} (here : packets l id.val = some y) :
    (∃ x, packets g id.val = some x ∧ x.descriptor = y.descriptor) ∧ y.descriptor.id = id := by
  obtain ⟨x, h, C⟩ := (T.held id.val).copy y here
  refine ⟨⟨x, h, (C.exact ((T.moved id.val).idle mine y here)).1⟩, ?_⟩
  unfold packets StoreProof.specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.lstore _ r i)

/-- The packet of the event is the same in both engines, and the table has it under its own number. -/
@[agree] theorem arrived_agree {id : event.PayloadId} (T : Twin n A o g l) (mine : A id.val) :
    Agree (Both fun a b => a = b ∧ a.id = id) (scalar.TransitionState.packet g id) (scalar.TransitionState.packet l id) := by
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨_, x, rfl⟩ := read T.store one
  obtain ⟨_, y, rfl⟩ := read T.lstore two
  obtain ⟨⟨_, h, same⟩, key⟩ := T.arrived mine y
  cases x.symm.trans h
  exact ⟨same, same ▸ key⟩

/-- What the serial engine knows about selective repeat: its flag is set if host `n` uses it, and else the host has no
    state of it. -/
structure Chosen (n : Node) (g : State) : Prop where
  flag : selects g.image n = true → g.has_selective_roce = true
  bare : selects g.image n = false → Bare n g

/-- **A packet arrives at a host.** -/
@[agree] theorem remote_arrival_agree (T : Twin n A o g l) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l) (which : Chosen n g) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_remote_arrival false false g n parent children) (scalar.host.TransitionState.host_remote_arrival false false l n parent children) := by
  rw [arrival_eq, arrival_eq]
  refine Agree.call (arrived_agree T mine) ?_
  rintro (p | e) (p' | e') alike
  rotate_left
  · exact .right fun _ => .right
  · exact .left fun _ => .left
  · exact .left fun _ => .left
  obtain ⟨rfl, key⟩ := alike _ _ rfl rfl
  have mine' : A p.id.val := key ▸ mine
  have out' : p.id.val ∉ waiting l := key ▸ out
  have flag := T.selective
  have usual := @arrive_agree n A o g l p parent children T mine' out' key
  cases here : selects g.image n <;> rw [here] at flag <;> simp only [flag, Bool.false_eq_true, ite_false, ite_true]
  · split
    · rintro ⟨_, _⟩ b one two
      obtain ⟨⟨r, y, c⟩, maybe, last⟩ := bound one
      rcases r with b' | e
      · obtain ⟨rfl, rfl, rfl⟩ := bare_arrival T.store T.whole (which.bare here) maybe
        exact usual _ _ last two
      · cases same last; exact .left
    · exact usual
  · rw [ite_eq_left (which.flag here)]
    walk

/-- **A packet that arrives at host `n` does the same on the state of its worker**: the same events, the
    same records, and the worker's state is still the part of the serial state. `fresh`: the worker took the
    packet with the count 0. `out`: a packet that arrives does not wait at the host. -/
theorem remote_arrival_same {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (free : g.spray = none) (which : Chosen n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (serial : scalar.host.TransitionState.host_remote_arrival false false g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival false false l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (· = parent.payload.val) (g, l) g' l' :=
  (remote_arrival_agree (P.twin free (· = parent.payload.val) fun _ h => h ▸ fresh) rfl out which _ _ serial local' _ _ rfl rfl).symm

/-- **A packet that arrives at another host keeps the part of `n`.** -/
theorem remote_arrival_elsewhere {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (free : g.spray = none) (which : Chosen m g) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (serial : scalar.host.TransitionState.host_remote_arrival false false g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival false false k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (remote_arrival_same Q free which fresh out serial local').2.keeps P free apart share fun _ h => h ▸ away

end LocalProof
