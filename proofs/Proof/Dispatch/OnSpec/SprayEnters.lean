import Proof.Dispatch.OnSpec.SprayCalls

/-! # A data packet that enters at its source gets its choice in this call

The source of a flow gets the event `PacketArrival` for a packet. The three shipped handlers (a packet without a generator, a constant source,
the first TCP segment) each inject the packet once. `arrival_injects` finds this injection in the call. Before it, the call does not touch the
sprayer, so the packet has at the injection the choice that it had when the call began: none. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

/-- The state `y` has the image and the sprayer of `x`. -/
def SprayRests (x y : scalar.TransitionState) : Prop := y.image = x.image ∧ y.spray = x.spray

/-- The call from `x` to `y` injects the packet once, from `z` to `w`. Before the injection the sprayer does not change. -/
def Injected (now : U64) (asks : Asks) (packet : image.PacketDescriptor) (x y : scalar.TransitionState) : Prop :=
  ∃ z w, SprayRests x z ∧ z.spray_commit_injection packet.flow packet.id now = ok (.Ok (), w) ∧ SprayMoves now asks w y

/-- Walk through a body that does not touch the sprayer. -/
local macro "rests" : tactic => `(tactic| repeat' first
  | exact Yields.ret ⟨rfl, rfl⟩
  | exact Yields.ret fun _ => ⟨rfl, rfl⟩
  | (refine Yields.skip ?_; intro a)
  | split
  | dsimp only [uncurry])

theorem vec_index_mut {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a := by
  simp only [alloc.vec.Vec.index_mut, alloc.vec.Vec.index] at run ⊢
  obtain ⟨⟨_, _⟩, read, run⟩ := Completion.bound run
  cases Completion.same run
  unfold core.slice.index.Usize.index_mut at read
  unfold Slice.index_mut_usize at read
  obtain ⟨_, read, run⟩ := Completion.bound read
  cases Completion.same run
  obtain ⟨_, read, run⟩ := Completion.bound read
  cases Completion.same run
  exact read

/-- The store reads the same packet for a change as for a read. -/
theorem store_same {V : Type} {R : packet_store.Resident V} {C : core.marker.Copy V} {store : packet_store.PacketStore V} {p : event.PayloadId} {o back}
    (run : packet_store.PacketStore.get_mut R C store p = ok (o, back)) : packet_store.PacketStore.get R C store p = ok o := by
  cases store with
  | Small list =>
    simp only [packet_store.PacketStore.get_mut, packet_store.Assoc.get_mut] at run
    simp only [packet_store.PacketStore.get, packet_store.Assoc.get]
    obtain ⟨⟨o', b⟩, inner, eq⟩ := Completion.bound run
    clear run
    cases Completion.same eq
    obtain ⟨at', found, run⟩ := Completion.bound inner
    rw [found, bind_ok]
    cases at' with
    | none => cases Completion.same run; rfl
    | some i =>
      obtain ⟨⟨t, b'⟩, read, run⟩ := Completion.bound run
      cases Completion.same run
      simp only [vec_index_mut read, bind_ok]
  | Large slab =>
    simp only [packet_store.PacketStore.get_mut, packet_store.Slab.get_mut] at run
    simp only [packet_store.PacketStore.get, packet_store.Slab.get]
    obtain ⟨⟨o', b⟩, inner, eq⟩ := Completion.bound run
    clear run
    cases Completion.same eq
    obtain ⟨at', found, run⟩ := Completion.bound inner
    rw [found, bind_ok]
    cases at' with
    | none => cases Completion.same run; rfl
    | some i =>
      obtain ⟨bucket, one, run⟩ := Completion.bound run
      obtain ⟨j, two, run⟩ := Completion.bound run
      obtain ⟨⟨t, b'⟩, read, run⟩ := Completion.bound run
      simp only [one, two, vec_index_mut read, bind_ok]
      cases t with
      | Full => cases Completion.same run; rfl
      | Vacant => simp at run

namespace Resting

variable (x : scalar.TransitionState) (node : image.NodeDescriptor)

theorem source_packet (p : event.PayloadId) (time : U64) : Yields (x.source_packet p time) fun a =>
    SprayRests x a.2 ∧ (∀ packet, a.1 = .Ok packet → x.packet p = ok (.Ok packet)) := by
  unfold scalar.TransitionState.source_packet
  refine .skipEq ?_
  rintro ⟨o, back⟩ read
  cases o with
  | none => exact .ret ⟨⟨rfl, rfl⟩, nofun⟩
  | some e =>
    refine .ret ⟨⟨rfl, rfl⟩, ?_⟩
    rintro _ ⟨⟩
    unfold scalar.TransitionState.packet scalar.resident_packet
    rw [store_same read]
    simp [core.option.Option.map, core.option.Option.ok_or,
      scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]

theorem source_position (flow : event.FlowId) : Yields (x.source_position node flow) fun a => SprayRests x a.2 := by
  unfold scalar.TransitionState.source_position
  rests

theorem port_mut : Yields (x.port_mut node) fun a => ∀ b, SprayRests x (a.2 b) := by
  unfold scalar.TransitionState.port_mut
  rests

theorem source_mut (position : Usize) : Yields (x.source_mut node position) fun a => ∀ b, SprayRests x (a.2 b) := by
  unfold scalar.TransitionState.source_mut
  rests

theorem constant_departure (parent : event.Event) (packet : image.PacketDescriptor) (position : Usize) (children : alloc.vec.Vec event.Event) :
    Yields (scalar.host.TransitionState.constant_departure x node parent packet position children) fun a => SprayRests x a.2.1 := by
  unfold scalar.host.TransitionState.constant_departure
  refine .skip fun _ => .skip fun _ => .bind _ (source_mut x node position) ?_
  rintro ⟨r, back⟩ rest
  repeat' first
    | exact Yields.ret (rest _)
    | (refine Yields.skip ?_; intro a)
    | split
    | dsimp only [uncurry]

theorem preloaded_departure (parent : event.Event) (packet : image.PacketDescriptor) (children : alloc.vec.Vec event.Event) :
    Yields (scalar.host.TransitionState.preloaded_departure x node parent packet children) fun a => SprayRests x a.2.1 := by
  unfold scalar.host.TransitionState.preloaded_departure
  refine .bind _ (port_mut x node) ?_
  rintro ⟨r, back⟩ rest
  repeat' first
    | exact Yields.ret (rest _)
    | (refine Yields.skip ?_; intro a)
    | split
    | dsimp only [uncurry]

theorem tcp_initial (now : U64) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (position : Usize) :
    Yields (scalar.host.TransitionState.tcp_initial x node now packet header position) fun a => SprayRests x a.2 := by
  unfold scalar.host.TransitionState.tcp_initial
  refine .bind _ (source_mut x node position) ?_
  rintro ⟨r, back⟩ rest
  repeat' first
    | exact Yields.ret (rest _)
    | (refine Yields.skip ?_; intro a)
    | split
    | dsimp only [uncurry]

end Resting

theorem SprayRests.trans {x y z : scalar.TransitionState} (one : SprayRests x y) (two : SprayRests y z) : SprayRests x z := ⟨two.1.trans one.1, two.2.trans one.2⟩

variable {asks : Asks} {x y : scalar.TransitionState} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor}
  {old children : alloc.vec.Vec event.Event}

theorem constant_injects {position : Usize} (run : scalar.host.TransitionState.host_constant_arrival true x node parent packet position old =
    ok (.Ok (), y, children)) : Injected parent.key.time_ns asks packet x y := by
  unfold scalar.host.TransitionState.host_constant_arrival at run
  obtain ⟨⟨r, z, c⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r', w⟩, inject, run⟩ := Completion.bound run
  obtain ⟨cf, went', run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue u =>
  refine ⟨z, w, Resting.constant_departure x node parent packet position old _ first, Moved.passed went' ▸ inject, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  have before : SprayMoves parent.key.time_ns asks w w := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk w (parent.key.time_ns) asks

theorem preloaded_injects (data : HostArm.forward packet.kind = true)
    (run : scalar.host.TransitionState.host_preloaded_packet_arrival true x node parent packet old = ok (.Ok (), y, children)) :
    Injected parent.key.time_ns asks packet x y := by
  unfold scalar.host.TransitionState.host_preloaded_packet_arrival at run
  obtain ⟨⟨r, z, c⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  rw [ite_eq_left rfl, HostArm.data_kind, bind_ok, ← HostArm.forward_kind, data, ite_eq_left rfl] at run
  obtain ⟨⟨r', w⟩, inject, run⟩ := Completion.bound run
  obtain ⟨cf, went', run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue u =>
  refine ⟨z, w, Resting.preloaded_departure x node parent packet old _ first, Moved.passed went' ▸ inject, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  have before : SprayMoves parent.key.time_ns asks w w := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk w (parent.key.time_ns) asks

theorem segment_injects {header : image.TcpDataHeader} {position : Usize}
    (run : scalar.host.TransitionState.host_tcp_initial_send true x node parent packet header position old = ok (.Ok (), y, children)) :
    Injected parent.key.time_ns asks packet x y := by
  unfold scalar.host.TransitionState.host_tcp_initial_send at run
  obtain ⟨⟨r, z⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  dsimp only at run
  obtain ⟨⟨r', ledger⟩, _, run⟩ := Completion.bound run
  cases r' with
  | Err => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
  | Ok _ =>
  dsimp only [uncurry] at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨r', w⟩, inject, run⟩ := Completion.bound run
  obtain ⟨cf, went', run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue u =>
  refine ⟨{ z with tcp_sent_segments := ledger }, w, (Resting.tcp_initial x node _ packet header position _ first).trans ⟨rfl, rfl⟩, Moved.passed went' ▸ inject, ?_⟩
  refine (?_ : Yields _ fun a => SprayMoves parent.key.time_ns asks w a.2.1) _ run
  have before : SprayMoves parent.key.time_ns asks w w := .refl
  have eq : parent.key.time_ns = parent.key.time_ns := rfl
  walk w (parent.key.time_ns) asks

theorem SprayRests.injected {now : U64} {z : scalar.TransitionState} (still : SprayRests x z) (h : Injected now asks packet z y) : Injected now asks packet x y := by
  obtain ⟨z', w, rests, rest⟩ := h
  exact ⟨z', w, still.trans rests, rest⟩

/-- **The arrival of a data packet at its source injects this packet**, in a run with spraying. -/
theorem arrival_injects (there : x.packet parent.payload = ok (.Ok packet)) (data : HostArm.forward packet.kind = true)
    (run : scalar.host.TransitionState.host_packet_arrival true x node parent old = ok (.Ok (), y, children)) :
    Injected parent.key.time_ns asks packet x y := by
  unfold scalar.host.TransitionState.host_packet_arrival at run
  obtain ⟨⟨r, z⟩, first, run⟩ := Completion.bound run
  dsimp only [uncurry] at run
  obtain ⟨cf, went, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  obtain ⟨rests, reads⟩ := Resting.source_packet x _ _ _ first
  have is := reads v (Moved.passed went)
  cases Completion.same (there.symm.trans is)
  dsimp only at run
  obtain ⟨⟨r', w⟩, second, run⟩ := Completion.bound run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  have rests := rests.trans (Resting.source_position z node _ _ second)
  refine rests.injected ?_
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue v =>
  cases v with
  | none => exact preloaded_injects data run
  | some position =>
    dsimp only at run
    split at run
    all_goals first
      | exact constant_injects run
      | exact segment_injects run

/-- The same of the call of the dispatcher. -/
theorem dispatch_injects {HPCC : Bool} (there : x.packet parent.payload = ok (.Ok packet)) (data : HostArm.forward packet.kind = true)
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false).dispatch_into x node .HostPacketArrival parent old =
      ok (.Ok (), y, children)) : Injected parent.key.time_ns asks packet x y := by
  change Std.bind _ _ = _ at run
  obtain ⟨_, _, run⟩ := Completion.bound run
  rw [ite_eq_right (by decide)] at run
  obtain ⟨⟨r, z, c, _⟩, run, eq⟩ := Completion.bound run
  cases Completion.same eq
  unfold scalar.TransitionState.dispatch_selected at run
  obtain ⟨probe, _, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
  cases Completion.same eq
  exact SprayRests.injected ⟨rfl, rfl⟩ (arrival_injects (x := { x with stage_probe := probe }) there data arrived)

end DispatchProof.OnSpec
