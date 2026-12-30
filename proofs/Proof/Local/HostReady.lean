import Proof.Local.Handing
import Proof.Local.HostFrame
import Proof.Local.SwitchReady
import Proof.Dispatch.HostReady

/-! # The start of a transmission at a host

A host asks its card what goes next. The card takes a packet out of the queue, or it builds the next frame of a sender, which then stands at
the front of the queue. The host counts one transmission of the packet, and schedules its arrival at the next LP and its completion. The queue
loses this packet, so it no longer waits, and its two copies may differ in a congestion bit from now on. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (sprays)
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads)
open StoreProof (shippedStore specOf storeView StoreInv)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {q q' : Library.Ids} {p : event.PayloadId}

/-! ## The choice -/

/-- The host has this packet in service, or none. -/
def Serves (h : scalar.HostStore) (r : Option event.PayloadId) : Prop := ∃ s i, seats h 0 = some (s, i) ∧ s.in_service = r

theorem vacant {α : Type} {r : Option α} (no : ¬core.option.Option.is_some r = true) : r = none := by cases r <;> simp_all [core.option.Option.is_some]

/-- What the choice of the card leaves as it was. -/
structure Asks (g l x y : State) : Prop where
  line : waiting y = waiting l
  table : packets x = packets g ∧ packets y = packets l
  still : (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray
  roots : ∀ net n, Roots net n l.hosts → Roots net n y.hosts
  free : Serves y.hosts none

theorem seat_now {h : scalar.HostStore} {s i back} (F : HostArm.Entered h 0#usize s i back) (v j) : seats (back (some (v, j))) 0 = some (v, j) :=
  (seat_stored F v j 0).trans (ite_eq_left rfl)

/-- The host stored its queue as it was. -/
theorem waiting_kept {s v i j b} (F : HostArm.Entered l.hosts 0#usize s i b) (put : y.hosts = b (some (v, j))) (queue : v.queue = s.queue) : waiting y = waiting l := by
  rw [waiting_entered F]; unfold waiting; rw [put, seat_now F]
  show v.queue.contents.map (·.val) = _
  rw [queue]

theorem Roots.kept {net} {h : scalar.HostStore} {s v i j b} (F : HostArm.Entered h 0#usize s i b) (senders : v.generators = s.generators) (R : Roots net n h) :
    Roots net n (b (some (v, j))) := fun _ _ seat w mem => by
  cases (seat_now F v j).symm.trans seat
  exact R _ _ (seat_entered F) w (senders ▸ mem)

/-- **The card chooses the same in both engines.** -/
@[agree] theorem host_choice_agree (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ Asks g l x y) (scalar.host.TransitionState.host_choice g n (home n)) (scalar.host.TransitionState.host_choice l n 0#usize) := by
  unfold scalar.host.TransitionState.host_choice
  walk
  · apply waiting_kept ‹_› <;> rfl
  · apply Roots.kept ‹_› _ ‹_›; rfl
  · exact ⟨_, _, seat_now ‹_› _ _, vacant ‹_›⟩

/-- A packet of the queue that is no control packet ends the round of the senders. -/
@[agree] theorem next_round_agree (T : Twin n A o g l) (own : ∀ p, ¬A p) (dry : Dry o) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ waiting y = waiting l ∧ (packets x = packets g ∧ packets y = packets l) ∧ (x.image = g.image ∧ x.spray = g.spray) ∧ y.image = l.image ∧ y.spray = l.spray) (scalar.host.TransitionState.next_round g n (home n) p) (scalar.host.TransitionState.next_round l n 0#usize p) := by
  unfold scalar.host.TransitionState.next_round
  have reads := fun (p : event.PayloadId) => read_near (p := p) T rfl rfl (T.dry dry own p.val)
  walk <;> (apply waiting_kept ‹_› <;> rfl)

/-! ## The service -/

/-- The packet leaves the queue. -/
theorem take_took {i r} (run : scalar.host.take q i = ok (r, q')) : Within q q' ∧ ∀ p, r = some p → Took q p q' := by
  unfold scalar.host.take at run
  split at run
  · exact popped run
  · exact removed_queue run

/-- The packet that the host serves waits no longer. -/
theorem served_out {s i b v j} (once : (waiting l).Nodup) (F : HostArm.Entered l.hosts 0#usize s i b) (took : Took s.queue p v.queue) {l' : State}
    (put : l'.hosts = b (some (v, j))) : p.val ∉ waiting l' := by
  rw [waiting_entered F] at once
  have gone := took.2.2 once.of_map
  unfold waiting
  rw [put, seat_now F]
  exact fun mem => by
    obtain ⟨_, h, e⟩ := List.mem_map.mp mem
    exact gone (UScalar.eq_of_val_eq e ▸ h)

@[agree] theorem host_service_agree {position} (T : Twin n A o g l) (own : ∀ p, ¬A p) (dry : Dry o) (once : (waiting l).Nodup) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ (b.2.val ∈ waiting l ∧ b.2.val ∉ waiting y) ∧ Serves y.hosts (some b.2) ∧ packets y = packets l ∧ y.image = l.image ∧ y.spray = l.spray)
      (scalar.host.TransitionState.host_service g n (home n) position) (scalar.host.TransitionState.host_service l n 0#usize position) := by
  unfold scalar.host.TransitionState.host_service
  have reads := fun (p : event.PayloadId) => read_near (p := p) T rfl rfl (T.dry dry own p.val)
  walk <;> first
    | exact .inl ((take_took ‹_›).1 _ ‹_›)
    | exact waiting_entered ‹_› ▸ List.mem_map_of_mem ((take_took ‹_›).2 _ rfl).2.1
    | exact served_out once ‹_› ((take_took ‹_›).2 _ rfl) rfl
    | exact ⟨_, _, seat_now ‹_› _ _, rfl⟩

theorem _root_.DispatchProof.HostArm.Entered.serves {h : scalar.HostStore} {s v i j b r} (F : HostArm.Entered h 0#usize s i b) (same' : v.in_service = s.in_service) (S : Serves h r) : Serves (b (some (v, j))) r := by
  obtain ⟨s', i', seat, is⟩ := S
  cases (seat_entered F).symm.trans seat
  exact ⟨_, _, seat_now F _ _, same'.trans is⟩

theorem purse_queue {s : image.HostState} {u b} (run : image.HostState.hpcc_state_mut s = ok (u, b)) (v) : (b v).queue = s.queue ∧ (b v).in_service = s.in_service := by
  obtain ⟨base, pfc, rfl⟩ := host_link s
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at run <;> cases same run <;> exact ⟨rfl, rfl⟩

theorem Serves.same {h h' : scalar.HostStore} {r} (eq : h' = h) (S : Serves h r) : Serves h' r := eq ▸ S

/-- The telemetry record of a reply leaves the table of the host. -/
@[agree] theorem take_host_int_agree {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ y.packets = l.packets ∧ ∀ r, Serves l.hosts r → Serves y.hosts r) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int l n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk <;> first
    | exact .inl ((purse_queue ‹_› _).1 ▸ ‹_›)
    | exact (‹HostArm.Entered _ 0#usize _ _ _›).serves (purse_queue ‹_› _).2 ‹_›

theorem send_host_int_agree {H : Bool} {s : core.result.Result event.NodeId scalar.ExecutionError} {a b : Packet} {out out'} (T : Twin n A o g l) (near : Near a b) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ Boxed H out out' x.2 y.2 ∧ y.1.packets = l.packets ∧ ∀ r, Serves l.hosts r → Serves y.1.hosts r)
      (scalar.host.TransitionState.send_host_int H g n s a out) (scalar.host.TransitionState.send_host_int H l n s b out') := by
  have near' := near
  obtain ⟨_, rfl, _⟩ := near
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  cases H
  · walk
  · obtain ⟨_, _, rfl, rfl⟩ := boxes rfl
    walk <;> first
      | exact Serves.same ‹_› (‹∀ r, Serves _ r → Serves _ r› _ ‹_›)
      | exact (‹(Prod.fst (_ : State × Option Outgoing)).packets = _›).trans ‹scalar.TransitionState.packets _ = scalar.TransitionState.packets _›


/-! ## The transmission -/

/-- After the start both tables have the packet, with the path choice that it had. -/
theorem begins_held {S : Bool} {at' : event.NodeId} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (out : p.val ∉ waiting l) (settled : S = true → Settled l p.val) (host : n.kind = .Host) (own : ∀ p, ¬A p) (dry : Dry o) :
    Agree (Step fun a b x y => (Near a b ∧ b.id = p ∧ specOf storeView y b.id.val ≠ none ∧ (S = true → sprays l.image b = true → l.spray.isSome = true → picked l.spray b.id.val ≠ none)) ∧
      Twin n A o { g with packets := x } { l with packets := y })
      (scalar.residency.start shippedStore ps at' p) (scalar.residency.start shippedStore ps' at' p) := by
  rintro ⟨_, x⟩ ⟨_, y⟩ one two _ _ rfl rfl
  have ⟨⟨near, id, _⟩, T'⟩ := begins_agree T h h' out (fun mem => absurd mem (T.free host _)) own dry _ _ one two _ _ rfl rfl
  obtain ⟨_, _, rfl, two⟩ := stepped (StoreProof.shipped_start _ (h' ▸ T.lstore) at' p) two
  obtain ⟨e, here, its, y⟩ := started two
  refine ⟨⟨near, id, ?_, fun yes => ?_⟩, T'⟩
  · rw [id, y, ite_eq_left rfl]; nofun
  · rw [id, its]; exact settled yes e (show specOf storeView l.packets p.val = _ from h'.symm ▸ here)

/-- What a start leaves at the host: a packet is in service that waited in `l`, or that is new. Or the host sends nothing. -/
def OnWay (g l y : State) : Prop :=
  ∃ r, Serves y.hosts r ∧ ∀ p, r = some p → packets y p.val ≠ none ∧ (p.val ∈ waiting l ∨ packets g p.val = none ∧ packets l p.val = none)

theorem Settled.same {p : Nat} (S : Settled l p) (table : packets y = packets l) (net : y.image = l.image) (spray : y.spray = l.spray) : Settled y p := by
  unfold Settled; rw [table, net, spray]; exact S

/-- The part of `host_tx_ready` that serves a packet of the queue, without the step that hands the SACK blocks of the packet to the next LP. Only the
serial engine has this step here: a worker sends the blocks with the event. [Handover.lean](Handover.lean) shows that the step can also come last. -/
def serves (HPCC SPRAY : Bool) (x : State) (node : image.NodeDescriptor) (parent : event.Event) (slot position : Usize)
    (children : alloc.vec.Vec event.Event) (hpcc_outbound : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) :
    Result (core.result.Result Unit scalar.ExecutionError × State × alloc.vec.Vec event.Event ×
      Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) := do
  let (r3, self3) ←
    scalar.host.TransitionState.host_service x node slot position
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let (egress_link, payload1) := val2
    let r4 ← scalar.TransitionState.link self3 egress_link
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let b ←
        core.cmp.PartialEq.ne.trait_default
          event.NodeId.Insts.CoreCmpPartialEqNodeId val3.source
          node.id
      if b
      then
        ok (core.result.Result.Err
          (scalar.ExecutionError.LinkSourceMismatch val3.id 
          node.id val3.source), self3, children, hpcc_outbound)
      else
        let (r5, self4) ←
          scalar.TransitionState.start_transmission self3 node.id
            payload1
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let r6 ←
            image.LinkDescriptor.arrival_time_ns val3
              parent.key.time_ns val4.size_bytes
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let o ← lift (U64.checked_sub val5 val3.propagation_ns)
            let r7 ←
              core.option.Option.ok_or o (scalar.ExecutionError.Time
                time.TimeError.ArrivalOverflow)
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | core.ops.control_flow.ControlFlow.Continue val6 =>
              let target ←
                scalar.TransitionState.packet_remote_target_for_mode
                  SPRAY self4 val4 val3.id
              let (r8, self5, hpcc_outbound1) ←
                scalar.host.TransitionState.send_host_int HPCC self4
                  node target val4 hpcc_outbound
              let cf8 ←
                core.result.Result.Insts.CoreOpsTry.branch r8
              match cf8 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (o1, entry_mut_back) ←
                  scalar.HostStore.entry_mut self5.hosts slot
                match o1 with
                | none =>
                  let ee ← scalar.invalid_slot node
                  let hs := entry_mut_back none
                  ok (core.result.Result.Err ee,
                    { self5 with hosts := hs }, children,
                    hpcc_outbound1)
                | some p =>
                  let (state, hss) := p
                  let (r9, i, children1) ←
                    scalar.pfc.egress.Suffix.emit
                      (scalar.pfc.egress.Suffix.Service payload1 val6
                      val5 target) parent state.next_origin_seq
                      children
                  let hs :=
                    entry_mut_back (some
                      ({ state with next_origin_seq := i }, hss))
                  ok (r9, { self5 with hosts := hs }, children1,
                    hpcc_outbound1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    scalar.ExecutionError) residual
                ok (r9, self5, children, hpcc_outbound1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame scalar.ExecutionError)
                  residual
              ok (r8, self4, children, hpcc_outbound)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit
                scalar.ExecutionError.Insts.CoreConvertFromTimeError
                residual
            ok (r7, self4, children, hpcc_outbound)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame scalar.ExecutionError)
              residual
          ok (r6, self4, children, hpcc_outbound)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
      ok (r5, self3, children, hpcc_outbound)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r4 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame scalar.ExecutionError) residual
    ok (r4, self3, children, hpcc_outbound)

theorem host_serve_agree {H S : Bool} {out out'} {position} (T : Twin n A o x y) (host : n.kind = .Host) (own : ∀ p, ¬A p) (dry : Dry o) (line : InLine g l y)
    (ripe : S = true → ∀ p ∈ waiting y, Settled y p) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2 ∧ OnWay g l y.1)
      (serves H S x n parent (home n) position children out) (serves H S y n parent 0#usize position children out') := by
  have once := line.1
  unfold serves scalar.TransitionState.start_transmission
  have := fun (g l : State) at' p ps ps' (T : Twin n A o g l) h h' out settled => begins_held (S := S) (at' := at') (p := p) (ps := ps) (ps' := ps') T h h' out settled host own dry
  have := fun (g l : State) a b e => @settled_target_agree n A o g l S a b e
  have := fun (g l : State) s (a b : Packet) (T : Twin n A o g l) (near : Near a b) => send_host_int_agree (H := H) (s := s) T near boxes
  walk <;> first
    | (have kept := ‹∀ r, Serves _ r → Serves _ r›
       have F := ‹HostArm.Entered _ 0#usize _ _ _›
       have there := ‹specOf storeView _ _ ≠ none›
       exact ⟨_, F.serves rfl (kept _ ‹_›), fun _ h => by
         cases h; exact ⟨there, line.2 _ ‹_›⟩⟩)
    | exact ‹S = true → sprays _ _ = true → _ = true → picked _ _ ≠ none› ‹_› ‹_› ‹_›
    | exact (ripe ‹_› _ ‹_›).same ‹_› ‹_› ‹_›

/-! ## The start -/

/-- `host_tx_ready` in short: the card chooses, a sender builds its frame, and the packet at a position of the queue leaves. -/
def startOf (tail : State → Node → event.Event → Usize → Usize → alloc.vec.Vec event.Event → Option Outgoing →
    Result (core.result.Result Unit scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing)) (SPRAY : Bool) (x : State) (node : Node) (parent : event.Event) (children : alloc.vec.Vec event.Event) (out : Option Outgoing) :
    Result (core.result.Result Unit scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing) := do
  let r ← scalar.TransitionState.local_state_slot x node
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue slot =>
    let (r, x) ← scalar.host.TransitionState.host_choice x node slot
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue choice =>
      match choice with
      | none => ok (.Ok (), x, children, out)
      | some choice =>
        match choice with
        | .Queue position payload =>
          let (r, x) ← scalar.host.TransitionState.next_round x node slot payload
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => tail x node parent slot position children out
          | core.ops.control_flow.ControlFlow.Break e =>
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
            ok (r, x, children, out)
        | .Sender place kind =>
          let (r, x, children) ← scalar.host.pair.TransitionState.host_frame SPRAY x node parent place kind children
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => tail x node parent slot 0#usize children out
          | core.ops.control_flow.ControlFlow.Break e =>
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
            ok (r, x, children, out)
    | core.ops.control_flow.ControlFlow.Break e =>
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
      ok (r, x, children, out)
  | core.ops.control_flow.ControlFlow.Break e =>
    let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) e
    ok (r, x, children, out)

theorem starts_as {H S : Bool} {x : State} {out} : scalar.host.TransitionState.host_tx_ready H S x n parent children out = startOf (HostArm.serve H S) S x n parent children out := by
  unfold scalar.host.TransitionState.host_tx_ready startOf HostArm.serve
  rfl

/-- Two calls start with the same call. The rest of the second one ends as the rest of the first one ends, with a state related by `R`. -/
theorem Tails {α β γ : Type} {m : Result α} {k k' : α → Result (γ × State × β)} {R : State → State → Prop} {r c y} (run : Bind.bind m k = ok (r, y, c))
    (rest : ∀ a, m = ok a → k a = ok (r, y, c) → ∃ z, k' a = ok (r, z, c) ∧ R z y) : ∃ z, Bind.bind m k' = ok (r, z, c) ∧ R z y := by
  obtain ⟨a, one, run⟩ := bound run
  obtain ⟨z, two, R⟩ := rest a one run
  exact ⟨z, by rw [one]; show Std.bind (ok a) k' = _; rw [bind_ok]; exact two, R⟩

/-- A call that ended with an error did not end well. -/
macro "ended" " at " h:ident : tactic => `(tactic| exact absurd $h (by
  simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    scalar.ExecutionError.Insts.CoreConvertFromTimeError.from]))

/-- Carries out the test of a result that is no error, in `run` and in the goal. -/
macro "goes" " at " h:ident : tactic => `(tactic| (
  (try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at $h:ident)
  try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false]))

section handover
variable {H S : Bool} {slot position : Usize} {out out' : Option Outgoing} {c : alloc.vec.Vec event.Event}

theorem stamp_quiet {k : Nat} {i : U64} : HostQuiet fun j (s : image.HostState) => if j = k then { s with next_origin_seq := i } else s := fun j s => by
  dsimp only; split <;> exact ⟨rfl, fun _ => rfl⟩

theorem still_quiet : PortQuiet fun _ s => s := fun _ _ q b p lent at' => ⟨q, b, p, lent, at', rfl, fun _ => rfl⟩

/-- A store of a host with a new sequence number changes only this number. -/
theorem stamped_later {s : image.HostState} {i back v} (lent : scalar.HostStore.entry_mut x.hosts slot = ok (some (s, i), back)) :
    Later (fun j s => if j = slot.val then { s with next_origin_seq := v } else s) (fun _ s => s) x.packets x.observed_packets x { x with hosts := back (some ({ s with next_origin_seq := v }, i)) } := by
  have E := HostArm.entered lent
  refine ⟨rfl, ?_, E.kept _, by apply List.ext_getElem?; simp⟩
  dsimp only
  rw [E.stored]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_mapIdx, List.getElem?_set]
  split
  · subst_vars; rw [E.state]; simp [(List.getElem?_eq_some_iff.mp E.state).1]
  · rename_i no; cases (HostArm.states x.hosts)[j]? <;> simp [Ne.symm no]

/-! ### The packets and the events of the steps before the transmission -/

theorem choice_table {r} (run : scalar.host.TransitionState.host_choice x n slot = ok (.Ok r, y)) : y.packets = x.packets := by
  have : Agree (fun a _ => a.2.packets = x.packets) (scalar.host.TransitionState.host_choice x n slot) (scalar.host.TransitionState.host_choice x n slot) := by
    unfold scalar.host.TransitionState.host_choice
    walk <;> rfl
  exact this _ _ run run

theorem round_table {payload r} (run : scalar.host.TransitionState.next_round x n slot payload = ok (.Ok r, y)) : y.packets = x.packets := by
  have : Agree (fun a _ => a.2.packets = x.packets) (scalar.host.TransitionState.next_round x n slot payload) (scalar.host.TransitionState.next_round x n slot payload) := by
    unfold scalar.host.TransitionState.next_round
    walk <;> rfl
  exact this _ _ run run

theorem service_table {r} (run : scalar.host.TransitionState.host_service x n slot position = ok (.Ok r, y)) : y.packets = x.packets := by
  have : Agree (fun a _ => a.2.packets = x.packets) (scalar.host.TransitionState.host_service x n slot position) (scalar.host.TransitionState.host_service x n slot position) := by
    unfold scalar.host.TransitionState.host_service
    walk <;> rfl
  exact this _ _ run run

theorem record_table {r target packet} (run : scalar.host.TransitionState.send_host_int H x n target packet out = ok (.Ok r, y, out')) : y.packets = x.packets := by
  have : Agree (fun a _ => a.2.1.packets = x.packets) (scalar.host.TransitionState.send_host_int H x n target packet out) (scalar.host.TransitionState.send_host_int H x n target packet out) := by
    unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int scalar.host.TransitionState.take_host_int
      scalar.TransitionState.deliver_hpcc_int scalar.TransitionState.install_hpcc_int_at
    walk <;> rfl
  exact this _ _ run run

/-- A frame keeps the packet table in order, and schedules no arrival. -/
theorem frame_adds {place k r} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (run : scalar.host.pair.TransitionState.host_frame S x n parent place k children = ok (.Ok r, y, c)) :
    StoreProof.StoreInv StoreProof.payloadOf y.packets ∧ ∀ z, Adds n parent z children c := by
  have built : ∀ rows, Agree (fun a _ => a.2.1.packets = x.packets ∧ ∀ d, a.1 = .Ok d → ∀ z, Adds n parent z children a.2.2.2) (scalar.host.pair.TransitionState.build_frame x n parent place k rows children)
      (scalar.host.pair.TransitionState.build_frame x n parent place k rows children) := fun rows => by
    unfold scalar.host.pair.TransitionState.build_frame
    walk <;> first
      | rfl
      | exact .refl
      | exact timers_adds ‹_›
      | (rename_i is _; cases is)
  unfold scalar.host.pair.TransitionState.host_frame at run
  obtain ⟨⟨r₁, x₁, rows, c₁⟩, build, run⟩ := bound run
  cases r₁ with
  | Err => ended at run
  | Ok d =>
  dsimp only [uncurry] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have ⟨table, adds⟩ := built _ _ _ build build
  replace adds := adds d rfl
  dsimp only at table adds
  obtain ⟨x₂, publish, run⟩ := bound run
  obtain ⟨_, rfl⟩ := HostArm.published publish
  obtain ⟨⟨r₂, x₃⟩, enter, run⟩ := bound run
  cases r₂ with
  | Err => ended at run
  | Ok _ =>
  obtain ⟨_, ⟨ps, rfl⟩, store', _⟩ := SourceTick.entered (by change StoreProof.StoreInv _ x₁.packets; rw [table]; exact store) enter
  dsimp only [uncurry] at run
  simp only [bind_ok] at run
  obtain ⟨sprayer, _, run⟩ := TcpSend.injecting run fun _ _ => by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨⟨r₃, x₅⟩, log, run⟩ := bound run
  cases same run
  obtain ⟨_, _, _, _, rfl⟩ := SourceTick.recorded log
  exact ⟨store', adds⟩

/-- What two ends of a start do with SACK blocks: the one keeps them and ends in `z`, the other hands them over and ends in `y`. In the serial
    engine the blocks are those of the packet that the call sent. -/
def Relays (n : Node) (parent : event.Event) (before c : alloc.vec.Vec event.Event) (z y : State) : Prop := HandedOver n z y ∧ (z.local_node = none → Handing n parent before c z y)

/-- **The serving part ends with the handover, or hands over nothing.** -/
theorem served_over (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (run : HostArm.serve H S x n parent slot position children out = ok (.Ok (), y, c, out')) :
    ∃ z, serves H S x n parent slot position children out = ok (.Ok (), z, c, out') ∧ Relays n parent children c z y := by
  unfold HostArm.serve at run
  unfold serves
  refine Tails run fun ⟨r, x₁⟩ taken run => ?_
  opens at run
  cases r with
  | Err => ended at run
  | Ok link =>
  replace store := (service_table taken).symm ▸ store
  obtain ⟨link, p⟩ := link
  goes at run
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok d =>
  goes at run
  refine Tails run fun b _ run => ?_
  cases b with
  | true => ended at run
  | false =>
  goes at run
  refine Tails run fun ⟨r, x₂⟩ begun run => ?_
  opens at run
  cases r with
  | Err => ended at run
  | Ok packet =>
  have ⟨⟨_, there⟩, id⟩ : Stored x₂.packets packet ∧ packet.id = p := by
    unfold scalar.TransitionState.start_transmission at begun
    obtain ⟨⟨r, ps⟩, start, eq⟩ := bound begun
    cases same eq
    exact start_stores store start
  goes at run
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok arrival =>
  goes at run
  refine Tails run fun o _ run => ?_
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok departure =>
  goes at run
  refine Tails run fun target _ run => ?_
  replace run := HostArm.SackTable.hand_ok run
  obtain ⟨x₃, pass, final⟩ := run
  by_cases free : HostArm.SackTable.carries packet.kind = true
  swap
  · have none' : ∀ w, HostArm.SackTable.Pass w w n target packet := fun w => by simp [HostArm.SackTable.Pass, free]
    obtain rfl : x₃ = x₂ := by simpa [HostArm.SackTable.Pass, free] using pass
    refine ⟨y, final, ⟨target, packet, none' y⟩, fun whole => ?_⟩
    obtain ⟨⟨r, x₄, o₄⟩, record, final⟩ := bound final
    cases r with
    | Err => dsimp only [uncurry] at final; ended at final
    | Ok =>
    dsimp only [uncurry] at final
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at final
    obtain ⟨⟨o, back⟩, lent, final⟩ := bound final
    cases o with
    | none => obtain ⟨_, _, final⟩ := bound final; cases same final
    | some e =>
    dsimp only [uncurry] at final
    obtain ⟨⟨r, v, c'⟩, emit, final⟩ := bound final
    cases same final
    refine .sent emit whole ?_ id (none' _)
    show ∃ e, specOf storeView x₄.packets _ = some e ∧ _
    rw [record_table record]; exact there
  have forward : scalar.sack.TransitionState.forward_sack x₂ n target packet.id = ok (.Ok (), x₃) := by simpa [HostArm.SackTable.Pass, free] using pass
  have silent : ∀ w, scalar.host.TransitionState.send_host_int H w n target packet out = ok (.Ok (), w, out) := fun w => by
    unfold scalar.host.TransitionState.send_host_int
    cases H <;> cases target <;> cases kind : packet.kind <;> rw [kind] at free <;> first | rfl | cases free
  rw [silent, bind_ok] at final
  rw [silent, bind_ok]
  opens at final
  goes at final
  obtain ⟨⟨o, back⟩, lent, final⟩ := bound final
  cases o with
  | none => obtain ⟨_, _, final⟩ := bound final; ended at final
  | some e =>
  obtain ⟨s, i⟩ := e
  have E := HostArm.entered lent
  have R := Rowed.forward forward
  obtain ⟨s₀, t, here, rfl⟩ := R.rows _ _ E.state
  obtain ⟨back', lent'⟩ := entry_at (j := i) here (by rw [← HostArm.layout_indices R.laid]; exact E.index)
  rw [lent', bind_ok]
  opens at final
  obtain ⟨⟨r, v, c'⟩, emit, final⟩ := bound final
  rw [emit, bind_ok]
  cases same final
  obtain ⟨z', forward', L⟩ := (stamped_later (v := v) lent').forward stamp_quiet still_quiet forward
  have L' := stamped_later (v := v) lent
  have table : x₃.packets = x₂.packets := by rw [R.rest]
  have seen : x₃.observed_packets = x₂.observed_packets := by rw [R.rest]
  have same' := L.unique (Eq.mp (congrArg (fun ps => Later _ _ ps _ x₃ _) table) (Eq.mp (congrArg (fun os => Later _ _ _ os x₃ _) seen) L'))
  subst same'
  refine ⟨_, rfl, ⟨target, packet, ?_⟩, fun whole => .sent emit whole (by dsimp only; rw [table]; exact there) id (target := target) (packet := packet) ?_⟩ <;>
    (simp only [HostArm.SackTable.Pass, free, ite_true]; exact forward')

/-- If the serving part of a start does as another one, the whole start does. -/
theorem start_over {tail tail' : State → Node → event.Event → Usize → Usize → alloc.vec.Vec event.Event → Option Outgoing →
      Result (core.result.Result Unit scalar.ExecutionError × State × alloc.vec.Vec event.Event × Option Outgoing)} {R : alloc.vec.Vec event.Event → State → State → Prop} (refl : c = children → R children y y) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (over : ∀ x slot position mid, StoreProof.StoreInv StoreProof.payloadOf x.packets → (∀ z, Adds n parent z children mid) → tail x n parent slot position mid out = ok (.Ok (), y, c, out') → ∃ z, tail' x n parent slot position mid out = ok (.Ok (), z, c, out') ∧ R mid z y)
    (keeps : ∀ mid z, (∀ z, Adds n parent z children mid) → R mid z y → R children z y)
    (run : startOf tail S x n parent children out = ok (.Ok (), y, c, out')) : ∃ z, startOf tail' S x n parent children out = ok (.Ok (), z, c, out') ∧ R children z y := by
  unfold startOf at run ⊢
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok slot =>
  goes at run
  refine Tails run fun ⟨r, x₁⟩ chosen run => ?_
  opens at run
  cases r with
  | Err => ended at run
  | Ok choice =>
  replace store := (choice_table chosen).symm ▸ store
  goes at run
  rcases choice with _ | ⟨position, payload⟩ | ⟨place, kind⟩
  · cases same run; exact ⟨_, rfl, refl rfl⟩
  · opens at run
    refine Tails run fun ⟨r, x₂⟩ round run => ?_
    opens at run
    cases r with
    | Err => ended at run
    | Ok u => goes at run; exact over _ _ _ _ ((round_table round).symm ▸ store) (fun _ => .refl) run
  · opens at run
    refine Tails run fun ⟨r, x₂, mid⟩ frame run => ?_
    opens at run
    cases r with
    | Err => ended at run
    | Ok u =>
    goes at run
    have ⟨store, adds⟩ := frame_adds store frame
    obtain ⟨z, one, R⟩ := over _ _ _ _ store adds run
    exact ⟨z, one, keeps _ _ adds R⟩

/-- **A start of a transmission at a host is a start that keeps the SACK blocks of the packet, and then their handover.** -/
theorem host_start_over (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (run : scalar.host.TransitionState.host_tx_ready H S x n parent children out = ok (.Ok (), y, c, out')) :
    ∃ z, startOf (serves H S) S x n parent children out = ok (.Ok (), z, c, out') ∧ Relays n parent children c z y := by
  rw [starts_as] at run
  exact start_over (R := fun mid z y => Relays n parent mid c z y) (fun e => ⟨.none n _, fun _ => .nothing (e ▸ .refl)⟩) store
    (fun _ _ _ _ store _ => served_over store) (fun _ _ adds h => ⟨h.1, fun whole => .after (adds _) (h.2 whole)⟩) run

end handover

/-- The packets of the queue have their path choice when the host starts to send. -/
theorem ripe {S : Bool} (T : Twin n A o g l) (T' : Twin n A o x y) (own : ∀ p, ¬A p) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o)
    (steered : S = true → DispatchProof.Completion.Steered g) (R : Ripens S g l y) : S = true → ∀ p ∈ waiting y, Settled y p := fun yes p mem => by
  rcases R yes (steered yes) p mem with ⟨old, table⟩ | done
  swap
  · exact done
  intro z here needs on
  obtain ⟨_, e, _, at', idle, _⟩ := (T.held p).waits old
  have was : packets o.2 p = some e := by rw [← at']; exact congrArg (specOf storeView · p) first.2.symm
  have read : Read n A o p := .inr ⟨own p, by unfold waiting at old ⊢; rw [← first.1]; exact old, e, was, idle⟩
  rw [T'.pick (by rw [here]; nofun)]
  exact T'.steered.ready ready p z here read (T'.still.1 ▸ T'.net ▸ needs)

theorem Ripens.refl {S : Bool} (waits : waiting y = waiting l) (table : packets y = packets l) : Ripens S g l y := fun _ _ _ mem => .inl ⟨waits ▸ mem, by rw [table]⟩

theorem Asks.line' (K : Asks g l x y) (once : (waiting l).Nodup) : InLine g l y := by unfold InLine; rw [K.line]; exact InLine.refl once

theorem Asks.ripens {S : Bool} {z : State} (K : Asks g l x y) (R : Ripens S x y z) : Ripens S g l z := fun yes steered p mem =>
  (R yes (steered.of K.still.1.1 K.still.1.2) p mem).imp_left fun ⟨old, same'⟩ => ⟨K.line ▸ old, by rw [same', K.table.2]⟩

/-- **The start of a transmission at a host**, also with HPCC, up to the handover of SACK blocks. A packet that goes out waited at the host when the call
    began, or the host has just built it. -/
theorem host_start_agree {H S : Bool} {out out'} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (dry : Dry o) (once : (waiting l).Nodup)
    (roots : Roots o.1.image n l.hosts) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o)
    (steered : S = true → DispatchProof.Completion.Steered g) (boxes : Boxes H out out') :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed H out out' x.2.2 y.2.2 ∧ OnWay g l y.1)
      (startOf (serves H S) S g n parent children out) (startOf (serves H S) S l n parent children out') := by
  unfold startOf
  have := fun (x y : State) position children (T : Twin n A o x y) line ripe => host_serve_agree (g := g) (l := l) (H := H) (S := S) (parent := parent) (position := position) (children := children) T host own dry line ripe boxes
  walk
  all_goals have K := ‹Asks _ _ _ _›
  · exact ⟨none, K.free, nofun⟩
  · unfold InLine; rw [‹waiting _ = _›]; exact K.line' once
  · exact ripe T ‹_› own first ready steered (.refl (‹waiting _ = _›.trans K.line) (‹packets _ = packets _›.trans K.table.2)) ‹_› _ ‹_›
  · exact (K.line' once).trans ‹InLine _ _ _› K.table.1 K.table.2
  · exact ripe T ‹_› own first ready steered (K.ripens ‹Ripens _ _ _ _›) ‹_› _ ‹_›
  · exact K.roots _ _ roots
  · rw [K.line]; exact once

/-- The start itself, in both engines. The serial engine ends with the handover of the SACK blocks of the packet, if it has some. -/
theorem host_start_same {H S : Bool} {out out' o₁ o₂ : Option Outgoing} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (T : Twin n A o g l) (host : n.kind = .Host)
    (own : ∀ p, ¬A p) (dry : Dry o) (once : (waiting l).Nodup) (roots : Roots o.1.image n l.hosts) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets)
    (ready : Ready n A o) (steered : S = true → DispatchProof.Completion.Steered g) (boxes : Boxes H out out')
    (serial : scalar.host.TransitionState.host_tx_ready H S g n parent children out = ok (.Ok (), g', c, o₁))
    (local' : scalar.host.TransitionState.host_tx_ready H S l n parent children out' = ok (.Ok (), l', c', o₂)) :
    ∃ z, Handing n parent children c z g' ∧ Twin n A o z l' ∧ c = c' ∧ Boxed H out out' o₁ o₂ ∧ OnWay g l l' := by
  obtain ⟨z, one, -, over⟩ := host_start_over T.store serial
  obtain ⟨y, two, over', -⟩ := host_start_over T.lstore local'
  obtain ⟨T, same', boxed, way⟩ := host_start_agree T host own dry once roots first ready steered boxes _ _ one two _ _ rfl rfl
  cases over'.local T.mine
  exact ⟨z, over T.whole, T, same', boxed, way⟩

/-- **A start at host `n` does the same on the state of its worker**: the same events, the same records, and the
    worker's state is still the part of the serial state, up to the SACK blocks that the serial engine hands to the next LP.
    `Handing` says which: those of the one packet with blocks that the call sent, if it sent one, and no others. `once`: no packet waits twice at the host. `roots`: each flow of
    the host starts there. `ready`: each waiting packet of a sprayed flow has its path choice. `steered`: the sprayer
    knows the flows of the image. `dry`: no packet was cut here while the LP before still transmits it. -/
theorem host_tx_ready_same {S : Bool} {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup)
    (dry : ∀ p, DispatchProof.SwitchArm.saved g.packets p = 0#u32)
    (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l)) (steered : S = true → DispatchProof.Completion.Steered g)
    (serial : scalar.host.TransitionState.host_tx_ready false S g n parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S l n parent children none = ok (.Ok (), l', c', none)) :
    c = c' ∧ ∃ z, Handing n parent children c z g' ∧ Twin n nothing (g, l) z l' := by
  have ⟨z, over, T, e, _⟩ := host_start_same (P.twin nothing fun _ h => h.elim) host (fun _ => id) dry once roots ⟨rfl, rfl⟩ ready steered .off serial local'
  exact ⟨e, z, over, T⟩

/-- **A start at another host keeps the part of `n`**, up to the SACK blocks that go to the next LP. -/
theorem host_tx_ready_elsewhere {S : Bool} {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (apart : Apart m n) (host : m.kind = .Host) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (once : (waiting k).Nodup)
    (dry : ∀ p, DispatchProof.SwitchArm.saved g.packets p = 0#u32)
    (roots : Roots g.image m k.hosts) (ready : Ready m nothing (g, k)) (steered : S = true → DispatchProof.Completion.Steered g)
    (serial : scalar.host.TransitionState.host_tx_ready false S g m parent children none = ok (.Ok (), g', c, none))
    (local' : scalar.host.TransitionState.host_tx_ready false S k m parent children none = ok (.Ok (), k', c', none)) :
    ∃ z, Handing m parent children c z g' ∧ Part n z l := by
  obtain ⟨-, z, over, T⟩ := host_tx_ready_same Q host once dry roots ready steered serial local'
  exact ⟨z, over, T.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) (fun p cut => absurd (dry p) cut)⟩

end LocalProof
