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

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet} {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-! ## Runs with spraying -/

/-- An acknowledgment or a refusal of go-back-N. -/
def returned : image.PacketKind → Bool
  | .RoceAck _ | .RoceNack _ => true
  | _ => false

/-- Flow `i` is at place `i`. -/
def Dense (net : image.SimulationImage) : Prop := ∀ (i : Nat) (f : image.FlowDescriptor), net.flows.deref.val[i]? = some f → f.id.val = i

/-- **What a run with spraying says about an arrival at host `n`.** The table of flows is dense. Nothing here belongs to a pair with
    go-back-N, for which the handlers would release the packet as in a run without spraying. -/
structure Hears (n : Node) (g : State) (kind : image.PacketKind) : Prop where
  dense : Dense g.image
  deaf : ∀ s, (HostArm.states g.hosts)[n.state_slot.val]? = some s → (HostArm.receiversOf s).roce = []
  other : returned kind = false

/-- The flow that the engine finds starts at the host that is its source. -/
theorem flow_owned {f : event.FlowId} {w : image.FlowDescriptor} (host : n.kind = .Host) (dense : Dense g.image)
    (look : scalar.TransitionState.flow g f = ok (.Ok w)) (ends : n.id = w.source) : owns g.image n f = true := by
  unfold scalar.TransitionState.flow scalar.image_flow at look
  obtain ⟨_ | w', hit, look⟩ := bound look
  · cases same look
  cases same look
  obtain ⟨mem, eq⟩ := DispatchProof.indexed _ _ _ _ _ hit
  have eq : w.id = f := of_decide_eq_true (Result.ok_injective eq)
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
  have id := dense i w at'
  have low := (List.getElem?_eq_some_iff.mp at').1
  have index : (UScalar.cast .Usize f : Usize).val = i := by
    rw [UScalar.cast_val_eq, ← eq, id]
    refine Nat.mod_eq_of_lt ?_
    have := (Slice.len g.image.flows.deref).hBounds
    have : (Slice.len g.image.flows.deref).val = g.image.flows.deref.val.length := Slice.len_val _
    omega
  have fit : fits f = true := decide_eq_true (index.trans (show f.val = i from eq ▸ id).symm)
  unfold owns
  rw [index, at']
  simp [hosts, host, ends, fit]

theorem profile_eq {a b : event.NodeId} {f d e} (run : scalar.tcp.arrival_profile a b f d = ok (.Ok e)) : a = b := by
  rw [TcpProof.Host.arrival_profile] at run
  split at run
  · assumption
  · cases same run

/-- A host without a go-back-N receiver refuses go-back-N data. -/
theorem deaf_data {header y c} (whole : g.local_node = none) (deaf : ∀ s, (HostArm.states g.hosts)[n.state_slot.val]? = some s → (HostArm.receiversOf s).roce = []) :
    scalar.host.TransitionState.host_roce_data_arrival g n parent p header children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.TransitionState.host_roce_data_arrival at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨⟨v, _⟩ | _, back⟩, lend, run⟩ := bound run
  swap
  · cases same run
  obtain ⟨s, _, here, _, _, _, _, _, eq, _⟩ := HostArm.receiver_parts whole lend
  have none' := deaf s here
  simp only [HostArm.receiversOf] at none'
  obtain ⟨⟨_ | r, _⟩, look, run⟩ := bound run
  · cases same run
  rw [eq] at look
  unfold scalar.qp.receiver_mut at look
  cases has : s.roce_receivers with
  | none => rw [has] at look; cases same look
  | some rs =>
    rw [has] at look none'
    obtain ⟨_ | at', found, look⟩ := bound look
    · cases same look
    obtain ⟨_, there, _⟩ := HostArm.position_flow found
    simp only [Option.map_some, Option.getD_some] at none'
    simp [none'] at there

/-- An acknowledgment of selective repeat succeeds only at the source of its flow. -/
theorem feedback_owned {echo y c} (host : n.kind = .Host) (dense : Dense g.image) (inv : StoreInv payloadOf g.packets)
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival S g n parent p echo children = ok (.Ok (), y, c)) : owns g.image n p.flow = true := by
  have ends : ∀ {z : State} {a z' c}, z.image = g.image → scalar.host.TransitionState.selective_feedback z n parent p children = ok (.Ok a, z', c) → owns g.image n p.flow = true := by
    intro z a z' c net run
    unfold scalar.host.TransitionState.selective_feedback at run
    obtain ⟨w | _, look, run⟩ := bound run <;> forms at run
    swap
    · cases same run
    obtain ⟨b, differ, run⟩ := bound run
    split at run
    · cases same run
    rw [← net]
    refine flow_owned host (net ▸ dense) look ?_
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at differ
    obtain ⟨_, is, differ⟩ := bound differ
    cases same is
    cases same differ
    rcases Classical.em (w.source = n.id) with eq | no
    · exact eq.symm
    · exact (‹¬(decide ¬decide (w.source = n.id) = true) = true› (by simp [no])).elim
  have rest : ∀ {z : State} {z₁}, z.image = g.image → StoreInv payloadOf z.packets → scalar.host.TransitionState.deliver S z n.id parent p .Feedback = ok (.Ok (), z₁) → z₁.image = g.image := by
    intro z z₁ net inv run
    obtain ⟨⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, -⟩ := HostReply.delivered (.inr rfl) inv run
    exact net
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
  cases echo <;> forms at run
  · obtain ⟨⟨_ | _, z⟩, one, run⟩ := bound run <;> forms at run
    swap
    · cases same run
    obtain ⟨⟨_ | _, _, _⟩, two, run⟩ := bound run <;> forms at run
    · exact ends (rest (by rfl) inv one) two
    · cases same run
  · obtain ⟨⟨_ | _, z⟩, note, run⟩ := bound run <;> forms at run
    swap
    · cases same run
    obtain ⟨⟨_, rfl⟩, -⟩ := HostArm.path_noted note
    obtain ⟨⟨_ | _, z⟩, one, run⟩ := bound run <;> forms at run
    swap
    · cases same run
    obtain ⟨⟨_ | _, _, _⟩, two, run⟩ := bound run <;> forms at run
    · exact ends (rest (by rfl) (by exact inv) one) two
    · cases same run

/-! ## The dispatcher -/

theorem feedback_of {k : image.PacketKind} (run : image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq k .Feedback = ok true) : k = .Feedback := by
  cases k <;> simp [image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq] at run ⊢

@[agree] theorem plainly_agree {flow} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) (start : n.id = flow.source → S = false ∨ owns o.1.image n p.flow = true) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (plainly S g n parent flow p children) (plainly S l n parent flow p children) := by
  unfold plainly
  have noted := plain_agree (p := p) T out start .inr
  walk
  all_goals first
    | exact ‹_ ∉ waiting _›
    | exact ‹p.kind = _ → S = false ∨ _› (feedback_of (‹_ ∧ _›.1 ▸ ‹_ = ok _›))
    | exact fun gone => here (Eq.trans (congrArg (fun t => StoreProof.specOf StoreProof.storeView t p.id.val) ‹scalar.TransitionState.packets _ = _›.symm) gone)

theorem arrive_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l) (key : p.id = parent.payload)
    (on : S = o.1.spray.isSome) (hears : S = true → Hears n g p.kind) (bare : control p.kind = true → picked g.spray p.id.val = none) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (arrive S g n parent p children) (arrive S l n parent p children) := by
  have mine' : A parent.payload.val := key ▸ mine
  have out' : parent.payload.val ∉ waiting l := key ▸ out
  have bare' : control p.kind = true → picked g.spray parent.payload.val = none := key ▸ bare
  have starts : ∀ w, scalar.TransitionState.flow g p.flow = ok (.Ok w) → n.id = w.source → S = false ∨ owns o.1.image n p.flow = true := fun w look ends => by
    cases S with
    | false => exact .inl rfl
    | true => exact .inr (T.still.1 ▸ flow_owned host (hears rfl).dense look ends)
  have data : ∀ {header}, p.kind = .RoceData header → Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_roce_data_arrival g n parent p header children) (scalar.host.TransitionState.host_roce_data_arrival l n parent p header children) := fun _ => by
    cases S with
    | false => exact roce_arrival_agree T host mine out on
    | true =>
      rintro ⟨_, _, _⟩ _ one _ _ _ e _
      cases e
      exact absurd one (deaf_data T.whole (hears rfl).deaf)
  have back : ∀ {header nack}, returned p.kind = true → Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_roce_feedback_arrival g n parent p header nack children) (scalar.host.TransitionState.host_roce_feedback_arrival l n parent p header nack children) := fun is => by
    cases S with
    | false => exact roce_feedback_agree T host mine out on
    | true => exact absurd is (by simp [(hears rfl).other])
  have flows : Agree (fun a b => a = b ∧ scalar.TransitionState.flow g p.flow = ok a) (scalar.TransitionState.flow g p.flow) (scalar.TransitionState.flow l p.flow) := fun a b one two => by
    unfold scalar.TransitionState.flow at *
    rw [T.net] at two
    exact ⟨Result.ok_injective (one.symm.trans two), one⟩
  obtain ⟨id, flow, size, ecn, kind⟩ := p
  unfold arrive ending
  refine Agree.call flows ?_
  rintro (w | e) _ ⟨rfl, look⟩
  swap
  · exact .left fun _ => .left
  have start := starts w look
  clear flows look starts
  cases kind
  all_goals simp only [control, returned, forall_const, reduceCtorEq, false_implies, Bool.false_eq_true] at bare bare' data back
  all_goals (walk; all_goals first | exact out | exact ‹_ → S = false ∨ _› rfl | exact ‹_ → S = false ∨ _› ‹_› | exact ‹_ → S = false ∨ _› (profile_eq ‹_›) | exact ‹_ → S = false ∨ _› (endpoint_eq ‹_›))

@[agree] theorem maybe_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) (dense : S = true → Dense g.image) :
    Agree (Step fun a b x y => a = b ∧ (a = true ∧ Alongside n A o x y ∨ a = false ∧ x = (g, children) ∧ y = (l, children)))
      (scalar.host.TransitionState.host_remote_arrival_maybe_selective S g n parent p children) (scalar.host.TransitionState.host_remote_arrival_maybe_selective S l n parent p children) := by
  have acks : ∀ {echo}, Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_roce_selective_feedback_arrival S g n parent p echo children) (scalar.host.TransitionState.host_roce_selective_feedback_arrival S l n parent p echo children) := by
    intro echo
    cases S with
    | false => exact selective_arrival_agree T host mine here out on (.inl rfl)
    | true =>
      rintro ⟨_, _, _⟩ _ one two _ _ e f
      cases e
      exact selective_arrival_agree T host mine here out on (.inr (T.still.1 ▸ feedback_owned host (dense rfl) T.store one)) _ _ one two _ _ rfl f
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
@[agree] theorem remote_arrival_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (out : parent.payload.val ∉ waiting l) (which : Chosen n g)
    (on : S = o.1.spray.isSome) (plain : Plain g l parent.payload) (hears : S = true → ∀ y, packets l parent.payload.val = some y → Hears n g y.descriptor.kind) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_remote_arrival false S g n parent children) (scalar.host.TransitionState.host_remote_arrival false S l n parent children) := by
  rw [arrival_eq, arrival_eq]
  have found : Agree (fun a b => Both (fun a b => a = b ∧ a.id = parent.payload) a b ∧ scalar.TransitionState.packet l parent.payload = ok b)
      (scalar.TransitionState.packet g parent.payload) (scalar.TransitionState.packet l parent.payload) := fun a b one two => ⟨arrived_agree T mine a b one two, two⟩
  refine Agree.call found ?_
  rintro (p | e) (p' | e') ⟨alike, two⟩
  rotate_left
  · exact .right fun _ => .right
  · exact .left fun _ => .left
  · exact .left fun _ => .left
  obtain ⟨rfl, key⟩ := alike _ _ rfl rfl
  obtain ⟨y, here, rfl⟩ := read T.lstore two
  have mine' : A y.descriptor.id.val := key ▸ mine
  have out' : y.descriptor.id.val ∉ waiting l := key ▸ out
  have here' : packets l y.descriptor.id.val ≠ none := by rw [key]; exact fun gone => nomatch here.symm.trans gone
  have flag := T.selective
  have usual := @arrive_agree n A o g l y.descriptor S parent children T host mine' here' out' key on (fun is => hears is y here) (key ▸ plain y here)
  have first := @maybe_agree n A o g l y.descriptor S parent children T host mine' here' out' on fun is => (hears is y here).dense
  clear two alike
  generalize y.descriptor = p at *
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
    refine Agree.call first ?_
    rintro ⟨_ | _, x, c⟩ ⟨_ | _, y, c'⟩ both
    rotate_left
    · exact .right fun _ => .right
    · exact .left fun _ => .left
    · exact .left fun _ => .left
    obtain ⟨rfl, ⟨rfl, T⟩ | ⟨rfl, x, y⟩⟩ := both _ _ rfl rfl
    · exact .ret fun _ _ _ _ => T
    · cases x; cases y; exact usual

/-- **A packet that arrives at host `n` does the same on the state of its worker**: the same events, the
    same records, and the worker's state is still the part of the serial state. `fresh`: the worker took the
    packet with the count 0. `out`: a packet that arrives does not wait at the host. -/
theorem remote_arrival_same {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host) (on : S = g.spray.isSome) (which : Chosen n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (plain : Plain g l parent.payload) (hears : S = true → ∀ y, packets l parent.payload.val = some y → Hears n g y.descriptor.kind)
    (serial : scalar.host.TransitionState.host_remote_arrival false S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival false S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' :=
  (remote_arrival_agree (P.twin (arrival parent.payload) fun _ h => h ▸ fresh) host rfl out which on plain hears _ _ serial local' _ _ rfl rfl).symm

/-- **A packet that arrives at another host keeps the part of `n`.** -/
theorem remote_arrival_elsewhere {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (host : m.kind = .Host) (on : S = g.spray.isSome) (which : Chosen m g) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (plain : Plain g k parent.payload) (hears : S = true → ∀ y, packets k parent.payload.val = some y → Hears m g y.descriptor.kind)
    (serial : scalar.host.TransitionState.host_remote_arrival false S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_remote_arrival false S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (remote_arrival_same Q host on which fresh out plain hears serial local').2.keeps P apart share (fun _ h => h ▸ away) fun _ h => h.elim

end LocalProof
