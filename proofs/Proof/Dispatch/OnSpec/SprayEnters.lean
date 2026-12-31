import Proof.Dispatch.OnSpec.SprayDispatch

/-! # A data packet that enters at its source gets its choice in this call

The source of a flow gets the event `PacketArrival` for a packet. The three shipped handlers (a packet without a generator, a constant source,
the first TCP segment) each inject the packet once. `arrival_injects` finds this injection in the call. Before it, the call does not touch the
sprayer, so the packet has at the injection the choice that it had when the call began: none. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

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

theorem preloaded_injects (data : HostArm.kindOf packet.kind = .data)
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
  rw [ite_eq_left rfl, HostArm.data_kind, bind_ok, data, ite_eq_left (by simp)] at run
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

/-- A call that has not touched the sprayer and goes on with the injection of its packet. -/
theorem inject_first {now : U64} {z : scalar.TransitionState} {K : core.result.Result Unit scalar.ExecutionError × scalar.TransitionState →
      Result (core.result.Result Unit scalar.ExecutionError × scalar.TransitionState × alloc.vec.Vec event.Event)}
    (still : SprayRests x z) (rest : ∀ w, Yields (K (.Ok (), w)) fun a => SprayMoves now asks w a.2.1)
    (run : Std.bind (z.spray_commit_injection packet.flow packet.id now) K = ok (.Ok (), y, children))
    (stops : ∀ e w, K (.Err e, w) ≠ ok (.Ok (), y, children)) : Injected now asks packet x y := by
  obtain ⟨⟨r', w⟩, inject, run⟩ := Completion.bound run
  cases r' with
  | Err e => exact (stops e w run).elim
  | Ok _ => exact ⟨z, w, still, inject, rest w _ run⟩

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
  obtain ⟨r', _, run⟩ := Completion.bound run
  obtain ⟨cf, _, run⟩ := Completion.bound run
  cases cf with
  | Break => obtain ⟨_, err, run⟩ := Completion.bound run; cases Completion.same run; exact absurd rfl (Moved.failed err)
  | Continue sack =>
  dsimp only at run
  -- Both senders inject here. Only the one without a SACK row seeds its segment ledger before.
  have still := Resting.tcp_initial x node _ packet header position _ first
  cases sack with
  | true =>
    simp only [↓reduceIte] at run
    exact inject_first still (fun w => by
      have before : SprayMoves parent.key.time_ns asks w w := .refl
      have eq : parent.key.time_ns = parent.key.time_ns := rfl
      dsimp only [uncurry]
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit scalar.ExecutionError) = ok (.Continue ()) from rfl, bind_ok]
      walk w (parent.key.time_ns) asks) run fun e w stop => by
        dsimp only [uncurry] at stop
        obtain ⟨_, went, stop⟩ := Completion.bound stop
        cases Completion.same went
        obtain ⟨_, err, stop⟩ := Completion.bound stop
        cases Completion.same stop
        exact Moved.failed err rfl
  | false =>
    simp only [↓reduceIte, Bool.false_eq_true] at run
    obtain ⟨⟨r', ledger⟩, _, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    cases r' with
    | Err => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    | Ok _ =>
    exact inject_first (z := { z with tcp_sent_segments := ledger }) (still.trans ⟨rfl, rfl⟩) (fun w => by
      have before : SprayMoves parent.key.time_ns asks w w := .refl
      have eq : parent.key.time_ns = parent.key.time_ns := rfl
      dsimp only [uncurry]
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit scalar.ExecutionError) = ok (.Continue ()) from rfl, bind_ok]
      walk w (parent.key.time_ns) asks) run fun e w stop => by
        dsimp only [uncurry] at stop
        obtain ⟨_, went, stop⟩ := Completion.bound stop
        cases Completion.same went
        obtain ⟨_, err, stop⟩ := Completion.bound stop
        cases Completion.same stop
        exact Moved.failed err rfl

theorem SprayRests.injected {now : U64} {z : scalar.TransitionState} (still : SprayRests x z) (h : Injected now asks packet z y) : Injected now asks packet x y := by
  obtain ⟨z', w, rests, rest⟩ := h
  exact ⟨z', w, still.trans rests, rest⟩

/-- **The arrival of a data packet at its source injects this packet**, in a run with spraying. -/
theorem arrival_injects (there : x.packet parent.payload = ok (.Ok packet)) (data : HostArm.kindOf packet.kind = .data)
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

/-- The arrival of a packet at its source goes to the common dispatcher, in a Swift run too. -/
theorem enters_common {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {handler : model.TransitionHandler} (enters : parent.kind = .PacketArrival) {r}
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler parent old =
      ok (r, y, children)) : ∃ H old' out, scalar.TransitionState.dispatch_selected H SPRAY TRIM_OR_DEPARTURE x node handler parent old' none =
        ok (r, y, children, out) := by
  change Std.bind _ _ = _ at run
  obtain ⟨empty, _, run⟩ := Completion.bound run
  cases SWIFT with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨r', z, c, out⟩, run, eq⟩ := Completion.bound run
    cases Completion.same eq
    exact ⟨_, _, _, run⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨r', z, c⟩, run, eq⟩ := Completion.bound run
    cases Completion.same eq
    unfold scalar.TransitionState.dispatch_swift_selected at run
    obtain ⟨b, _, run⟩ := Completion.bound run
    rw [enters] at run
    split at run <;>
    · obtain ⟨⟨r', z, c, out⟩, run, eq⟩ := Completion.bound run
      cases Completion.same eq
      exact ⟨_, _, _, run⟩

/-- The same of the call of the dispatcher. -/
theorem dispatch_injects {HPCC SWIFT TRIM_OR_DEPARTURE : Bool} (enters : parent.kind = .PacketArrival) (there : x.packet parent.payload = ok (.Ok packet))
    (data : HostArm.kindOf packet.kind = .data)
    (run : (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM_OR_DEPARTURE).dispatch_into x node .HostPacketArrival parent old =
      ok (.Ok (), y, children)) : Injected parent.key.time_ns asks packet x y := by
  obtain ⟨_, _, _, run⟩ := enters_common enters run
  unfold scalar.TransitionState.dispatch_selected at run
  obtain ⟨probe, _, run⟩ := Completion.bound run
  dsimp only at run
  obtain ⟨⟨r', z', c'⟩, arrived, eq⟩ := Completion.bound run
  cases Completion.same eq
  exact SprayRests.injected ⟨rfl, rfl⟩ (arrival_injects (x := { x with stage_probe := probe }) there data arrived)

end DispatchProof.OnSpec
