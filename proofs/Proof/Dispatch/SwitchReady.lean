import Proof.Dispatch.ControlFrame

/-! # What `switch_tx_ready` does to the real state

`Took` states the effect of one successful call on the rows of the switch
table, for any discipline and queue position. `serve_took` derives it from what the
port's `serve` does (`Serving`), at every port without credits, in a run without
HPCC. `head_took` proves it for a port that serves its head: FIFO, static
priority and WFQ, without PFC. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open ControlFrame
open HostArm (linkOf flowOf forward onward pathOf pathVia decodes Paths without shown_erase link_found flow_found
  forward_of positioned behind_found begun)

/-- A successful call did not stop at a `?`. -/
theorem passed {α γ : Type} {r : core.result.Result α scalar.ExecutionError}
    {k : core.ops.control_flow.ControlFlow
      (core.result.Result Never scalar.ExecutionError) α → Result γ} {b : γ}
    (run : (core.result.Result.Insts.CoreOpsTry.branch r >>= k) = ok b) :
    (∃ a, r = .Ok a ∧ k (.Continue a) = ok b) ∨ ∃ e, r = .Err e ∧ k (.Break (.Err e)) = ok b := by
  cases r with
  | Ok a => exact .inl ⟨a, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run⟩
  | Err e => exact .inr ⟨e, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run⟩

/-- Goes past the test of a `?` that was `Ok`. -/
macro "kept " h:ident : tactic =>
  `(tactic| (obtain ⟨cf, again, $h:ident⟩ := bound $h; cases same again))

/-- Closes the path behind a `?` that was `Err`: such a call does not end in `Ok`. -/
macro "failed " h:ident : tactic =>
  `(tactic| first
    | (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident; done)
    | (obtain ⟨r, back, $h:ident⟩ := bound $h; obtain ⟨_, _, back⟩ := bound back; cases same back
       cases same $h; done))

/-- `failed`, from the test of the `?` on. -/
macro "stopped " h:ident : tactic =>
  `(tactic| first
    | (simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident; done)
    | (kept $h; failed $h))

/-- `P` holds for the result of `m`, if `m` returns. -/
def Leads {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a

theorem leads_ok {α : Type} {a : α} {P : α → Prop} (holds : P a) : Leads (ok a) P :=
  fun _ run => same run ▸ holds

theorem leads_bind {α β : Type} {m : Result α} {f : α → Result β} {P : β → Prop}
    (rest : ∀ a, Leads (f a) P) : Leads (m >>= f) P := by
  intro b run
  obtain ⟨a, _, run⟩ := bound run
  exact rest a b run

/-! ## Records -/

/-- The row of a service changes only the observations. -/
theorem noted (x : Rust) (node : image.NodeDescriptor) (slot : Usize) (key : event.EventKey)
    (packet : image.PacketDescriptor) :
    Leads (scalar.TransitionState.observe_service_start x node slot key packet)
      fun out => Recorded x out.2 := by
  unfold scalar.TransitionState.observe_service_start
  repeat' first
    | exact leads_ok ⟨_, _, _, _, rfl⟩
    | refine leads_bind fun _ => ?_
    | split

theorem observed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event} {slot : Usize}
    {packet : image.PacketDescriptor}
    {threshold : Option mechanism_trace.PfcThresholdTransitionRecord}
    {row : Option mechanism_trace.MechanismTransitionRecord}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.switch.TransitionState.observe_service x node parent slot packet threshold row =
      ok (status, y)) : Recorded x y := by
  unfold scalar.switch.TransitionState.observe_service at run
  obtain ⟨⟨full, z⟩, record, run⟩ := bound run
  have first : Recorded x z := by
    unfold scalar.pfc.egress.record at record
    obtain ⟨m, _, record⟩ := bound record
    cases m with
    | Summary => cases same record; exact .refl _
    | Full =>
    cases threshold with
    | none => cases same record; exact .refl _
    | some shown =>
      obtain ⟨w, push, record⟩ := bound record
      have push : scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push x
        (.PfcThreshold shown) = ok w := push
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push at push
      obtain ⟨_, _, push⟩ := bound push
      cases same push
      cases same record
      exact ⟨_, _, _, _, rfl⟩
  refine first.trans ?_
  change (if full = true then _ else _) = _ at run
  split at run
  · obtain ⟨w, push, run⟩ := bound run
    have second : Recorded z w := by
      split at push
      · cases same push; exact .refl _
      · obtain ⟨_, _, push⟩ := bound push; cases same push; exact ⟨_, _, _, _, rfl⟩
    refine second.trans ?_
    obtain ⟨⟨r, v⟩, start, run⟩ := bound run
    have third : Recorded w v := noted _ _ _ _ _ _ start
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact third
    | Break _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact third
  · cases same run; exact .refl _

/-! ## The link and the next LP -/

/-- The packet's times on the link of the port, in a run without HPCC. -/
theorem launched {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {port : scalar.switch.SwitchPort} {packet : image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag bag' : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    (run : scalar.switch.TransitionState.launch false x node parent port packet target bag =
      ok (.Ok suffix, y, bag')) :
    y = x ∧ ∃ link arrival departure, linkOf x.image port.egress_link = some link ∧
      link.source = node.id ∧
      link.arrival_time_ns parent.key.time_ns packet.size_bytes = ok (.Ok arrival) ∧
      U64.checked_sub arrival link.propagation_ns = some departure ∧
      suffix = .Service packet.id departure arrival target := by
  unfold scalar.switch.TransitionState.launch at run
  obtain ⟨r, look, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨link, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  obtain ⟨other, differ, run⟩ := bound run
  cases other with
  | true => cases same run
  | false =>
  have source := DispatchProof.Route.same_node differ
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨r, arrives, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok arrival =>
  kept run
  simp only [lift, bind_ok] at run
  cases departs : U64.checked_sub arrival link.propagation_ns with
  | none => rw [departs] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some departure =>
  rw [departs] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  cases same run
  exact ⟨rfl, link, arrival, departure, link_found look, source, arrives, departs, rfl⟩

/-- The lookup returns a link of the image under the requested id. -/
theorem link_named {net : image.SimulationImage} {id : event.LinkId} {found : image.LinkDescriptor}
    (at' : linkOf net id = some found) : found.id = id := by
  unfold linkOf at at'
  split at at'
  · rename_i l run
    obtain rfl := Option.some.inj at'
    obtain ⟨_, eq⟩ := DispatchProof.indexed _ _ _ _ _ (Result.match.isOk.mp run)
    simpa [scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool,
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool.call,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq] using eq
  · cases at'

/-- **The step of a packet**, on its flow's route or on the path that it was
    sprayed on. -/
theorem step_found {SPRAY : Bool} {x : Rust} {packet : image.PacketDescriptor} {egress : event.LinkId}
    {step : scalar.PacketStep} {t : event.NodeId} {l : image.LinkDescriptor}
    (run : scalar.TransitionState.packet_step SPRAY x packet egress = ok (.Ok step))
    (link : linkOf x.image egress = some l) (aim : step.target = .Ok t) :
    ∃ way, decodes SPRAY x packet = ok way ∧ pathVia x.image way egress packet = some (l, t) := by
  have named := link_named link
  unfold scalar.TransitionState.packet_step at run
  obtain ⟨r, look, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨f, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  -- Every route runs the same text.
  have tail : ∀ {route : Slice event.LinkId} {j : Usize} {c : Usize},
      scalar.link_position route egress = ok j →
      Leads (do
        if j > 0#usize then
          let len := Slice.len route
          if j < len then
            let k ← j - 1#usize
            let before ← Slice.index_usize route k
            let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
            ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := some before, target := t })
          else
            let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
            ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := none, target := t })
        else
          let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
          ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
              { «class» := c, incoming := none, target := t }))
        fun out => out = .Ok step → route.val.idxOf egress < route.val.length ∧
          (match route.val[route.val.idxOf egress + 1]? with
            | some next => (linkOf x.image next).map (·.source)
            | none => some (if forward packet.kind then f.target else f.source)) = some t := by
    intro route j c found out run same'
    subst same'
    have last : ∀ {i : Option event.LinkId}, (do
        let t ← scalar.TransitionState.lp_behind x f packet.kind route j egress
        ok (core.result.Result.Ok (T := scalar.PacketStep) (E := scalar.ExecutionError)
          { «class» := c, incoming := i, target := t })) = ok (.Ok step) →
        scalar.TransitionState.lp_behind x f packet.kind route j egress = ok (.Ok t) := by
      intro i run
      obtain ⟨t', behind, run⟩ := bound run
      cases same run
      dsimp only at aim
      rw [← aim]; exact behind
    refine behind_found (positioned found) ?_
    dsimp only at run
    split at run
    · split at run
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        exact last run
      · exact last run
    · exact last run
  have plain : ∀ {b : Bool} {route : Slice event.LinkId}, image.PacketKind.is_data packet.kind = ok b →
      route.val = (if b then f.route.val else f.reverse_route.val) →
      (route.val.idxOf egress < route.val.length ∧
        (match route.val[route.val.idxOf egress + 1]? with
          | some next => (linkOf x.image next).map (·.source)
          | none => some (if forward packet.kind then f.target else f.source)) = some t) →
      pathVia x.image none egress packet = some (l, t) := by
    rintro b route data which ⟨inside, next⟩
    have go : onward x.image packet egress = some t := by
      simp only [onward, flow_found look, forward_of data, ← which]
      rw [forward_of data] at next
      exact (ite_eq_left inside).trans next
    simp only [pathVia, pathOf, link, named, go, Option.map_some]
  have whole : ∀ {path : alloc.vec.Vec event.LinkId} {route : Slice event.LinkId},
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice event.LinkId) path () = ok route →
      route.val = path.val := by
    intro path route read
    simp [alloc.vec.Vec.index] at read
    rw [← read]; rfl
  -- The packet follows its flow's route.
  cases SPRAY with
  | false =>
    refine ⟨none, rfl, ?_⟩
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, data, run⟩ := bound run
    cases b with
    | true =>
      simp only [ite_true] at run
      obtain ⟨route, read, run⟩ := bound run
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨c, _, run⟩ := bound run
      exact plain data (by simpa using whole read) (tail found (c := c) _ run rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨route, read, run⟩ := bound run
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨c, _, run⟩ := bound run
      exact plain data (by simpa using whole read) (tail found (c := c) _ run rfl)
  | true =>
    simp only [ite_true] at run
    obtain ⟨way, look', run⟩ := bound run
    refine ⟨way, by simpa only [decodes, ite_true] using look', ?_⟩
    cases way with
    | none =>
      obtain ⟨b, data, run⟩ := bound run
      cases b with
      | true =>
        simp only [ite_true] at run
        obtain ⟨route, read, run⟩ := bound run
        obtain ⟨j, found, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨c, _, run⟩ := bound run
        exact plain data (by simpa using whole read) (tail found (c := c) _ run rfl)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain ⟨route, read, run⟩ := bound run
        obtain ⟨j, found, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨c, _, run⟩ := bound run
        exact plain data (by simpa using whole read) (tail found (c := c) _ run rfl)
    | some path =>
      obtain ⟨n, cast, run⟩ := bound run
      cases same cast
      obtain ⟨route, cut, run⟩ := bound run
      have cut : route.val = path.links.val.take path.len.val := by
        change (if (UScalar.cast .Usize path.len).val ≤ path.links.to_slice.length then
          ok (Slice.from (path.links.to_slice.val.slice 0 (UScalar.cast .Usize path.len).val) _) else fail .panic) =
            ok route at cut
        split at cut
        · cases same cut; simp [List.slice, Array.to_slice, Slice.from_val]
        · simp at cut
      obtain ⟨j, found, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨c, _, run⟩ := bound run
      obtain ⟨inside, next⟩ := tail found (c := c) _ run rfl
      rw [cut] at inside next
      simp only [pathVia, link, flow_found look, named]
      rw [ite_eq_left inside]; exact congrArg (Option.map fun t => (l, t)) next

/-! ## The port of a switch with one queue -/

theorem port_found {x : Rust} {node : image.NodeDescriptor} {payload : event.PayloadId}
    {a b : Usize} (whole : x.local_node = none)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (run : scalar.TransitionState.switch_port x node payload = ok (.Ok (a, b))) :
    a.val = node.state_slot.val ∧ b.val = 0 ∧ ∃ s q, x.switch_states.val[a.val]? = some s ∧
      s.queues.val = [q] := by
  unfold scalar.TransitionState.switch_port at run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.switch_slot_and_state scalar.TransitionState.local_state_slot
    scalar.state_slot at look
  simp only [whole, lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at look
  split at look
  swap
  · cases same look; stopped run
  obtain ⟨state, read, look⟩ := bound look
  cases same look
  kept run
  have at' := looked read
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp (single state (List.mem_of_getElem? at'))
  have len : alloc.vec.Vec.len state.queues = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [one]
  change (if alloc.vec.Vec.len state.queues = 1#usize then _ else _) = _ at run
  rw [ite_eq_left len] at run
  cases same run
  exact ⟨by simp, rfl, state, q, at', one⟩

/-! ## The effect on the rows -/

variable {H : Type} {sentBits : SentBits}

/-- The packets of a queue, as its policies see them. -/
def seenIn (x : Rust) (queue : List Nat) : List Seen :=
  queue.map fun p => ((packets x p).map resident).map Resident.seen

/-- The table names each packet of a queue. -/
def Named (x : Rust) (queue : List Nat) : Prop :=
  (seenIn x queue).map (fun x => x.map fun y => y.2.id.val) = queue.map some

/-- One switch row changes, and nothing that a host row reads. -/
structure Moved (sentBits : SentBits) (hosts : Rust → List (Row H)) (x y : Rust) (slot : Nat)
    (R N : Row Kept) : Prop where
  old : ((storage sentBits hosts).rows x .switch)[slot]? = some R
  new : (storage sentBits hosts).rows y .switch = ((storage sentBits hosts).rows x .switch).set slot N
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
  hosts : y.hosts = x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  spray : y.spray = x.spray
  calm : HostArm.Calm x y
  records : ∀ n p, HostArm.held y n p = HostArm.held x n p

/-- What a discipline does for a token: the queue position of the packet that
    may leave, and its own step for that packet. -/
structure Policy where
  pick : Kept → List Nat → List Seen → Option Nat
  start : Kept → List Seen → Nat → Raw → Kept
  /-- The control frame that a start sends before the packet, from the given
      cursor, with its own packet. -/
  sends : Kept → List Seen → Nat → Raw → U64 → Option (Recorded × image.PacketDescriptor) :=
    fun _ _ _ _ _ => none

/-- The way out of a switch port. -/
def wayOut (via : Option spray.DecodedPath) (kept : Kept) (packet : image.PacketDescriptor) :
    Option (TimeProof.Hop × U64) :=
  match kept.queues with
  | [q] => q.egress_link.bind fun link => pathVia kept.net via link packet
  | _ => none

/-- **A switch port** under `policy`. `other` is the host's part. -/
def switchPort (via : Paths) (policy : Policy) (other : Port (Role H)) : Port (Role H) where
  pick k := match k with
    | .host => other.pick .host
    | .switch => fun kept _ queue seen => policy.pick kept queue seen
  path k := match k with
    | .host => other.path .host
    | .switch => fun kept packet => wayOut (via packet.id) kept packet
  start k := match k with
    | .host => other.start .host
    | .switch => policy.start
  hands k := match k with
    | .host => other.hands .host
    | .switch => fun _ _ _ _ => True
  ahead k := match k with
    | .host => other.ahead .host
    | .switch => fun kept seen i a seq => (policy.sends kept seen i a seq).map (·.1)

/-- **What a token does at a switch port** under `policy`. -/
inductive Took (sentBits : SentBits) (SPRAY : Bool) (hosts : Rust → List (Row H)) (policy : Policy) (x y : Rust)
    (node : image.NodeDescriptor) (parent : event.Event) (before out : alloc.vec.Vec event.Event)
    (slot : Nat) (R N : Row Kept) : Prop
  | idle (moved : Moved sentBits hosts x y slot R N) (free : R.busy = none)
      (nothing : policy.pick R.rest R.queue (seenIn x R.queue) = none)
      (after : N = { R with wake := false }) (packets : y.packets = x.packets) (none : out = before)
  | serve {i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
      {link : image.LinkDescriptor} {target : event.NodeId} {arrival departure first cursor last : U64}
      {way : Option spray.DecodedPath} {mid : alloc.vec.Vec event.Event}
      {frame : Option (Recorded × image.PacketDescriptor)}
      (moved : Moved sentBits hosts x y slot R N) (free : R.busy = none)
      (picks : policy.pick R.rest R.queue (seenIn x R.queue) = some i)
      (at' : R.queue[i]? = some payload.val) (fits : i ≤ Usize.max)
      (after : N = { queue := R.queue.eraseIdx i, busy := some payload.val
                     sent := sentBits .switch slot payload.val, wake := false
                     departed := R.departed, cursor := last.val
                     rest := policy.start R.rest (seenIn x R.queue) i parent })
      (stored : packets x payload.val = some e) (named : e.descriptor.id = payload)
      (store : StoreProof.StoreInv StoreProof.payloadOf y.packets)
      (sends : policy.sends R.rest (seenIn x R.queue) i parent first = frame)
      (novel : ∀ f ∈ frame, packets x f.1.event.payload.val = none)
      (table : packets y = joined parent (fun p => if p = payload.val then
        some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
        else packets x p) frame)
      (source : link.source = node.id)
      (choice : decodes SPRAY x e.descriptor = ok way)
      (path : wayOut way R.rest e.descriptor = some (link, target))
      (arrives : link.arrival_time_ns parent.key.time_ns e.descriptor.size_bytes = ok (.Ok arrival))
      (departs : U64.checked_sub arrival link.propagation_ns = some departure)
      (started : R.cursor = first.val)
      (prior : Batch parent first before (frame.map (·.1)).toList cursor mid)
      (send : scalar.pfc.egress.Suffix.emit (.Service payload departure arrival (.Ok target)) parent
        cursor mid = ok (.Ok (), last, out))

/-- A changed switch state changes its own row. -/
theorem moved_of {hosts : Rust → List (Row H)} {x y : Rust} {slot : Nat} {s s' : image.SwitchState}
    (read : x.switch_states.val[slot]? = some s)
    (states : y.switch_states.val = x.switch_states.val.set slot s')
    (bytes : ∀ i, i ≠ slot → y.switch_queue_bytes.val[i]? = x.switch_queue_bytes.val[i]?)
    (orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i)
    (one : s'.queues.val.length = 1)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (hosts' : y.hosts = x.hosts) (segments : y.tcp_sent_segments = x.tcp_sent_segments)
    (timers : y.superseded_timers = x.superseded_timers) (whole : y.local_node = x.local_node)
    (net : y.image = x.image) (spray : y.spray = x.spray)
    (calm : HostArm.Calm x y)
    (records : ∀ p, recordIn (recordsOf (s'.queues.val.head?.bind (·.pfc))) p =
      recordIn (recordsOf (s.queues.val.head?.bind (·.pfc))) p) :
    Moved sentBits hosts x y slot (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s)
      (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image slot s') where
  old := row_at read
  new := by
    change y.switch_states.val.mapIdx (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image) =
      (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot _
    rw [states]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases here : slot = i
    · subst here
      by_cases fits : slot < x.switch_states.val.length <;> simp [fits]
    · simp only [here, ite_false]
      refine congrArg (Option.map · _) (funext fun t => ?_)
      simp only [row, bytes i (Ne.symm here), orders i (Ne.symm here), net]
  single := by
    intro t mem
    rw [states] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact single t old
    · exact one
  hosts := hosts'
  segments := segments
  timers := timers
  whole := whole
  net := net
  spray := spray
  calm := calm
  records n p := HostArm.held_switch read states hosts' fun _ _ => records p

/-! ## Ports that serve their head -/

/-- The disciplines that keep their service order in the queue. -/
def servesHead (kind : image.SwitchQueueState) : Bool :=
  match kind.scheduler with
  | .DeficitRoundRobin _ => false
  | .WeightedRoundRobin _ => false
  | _ => true

/-- A queue that is not served at its head has no service order. -/
theorem unsorted {q : RustTime.image.SwitchQueueState} (fair : servesHead q = false) : Unsorted q.scheduler := by
  cases h : q.scheduler <;> simp_all [servesHead, Unsorted]

/-- No PFC, no credits, and a discipline that serves the head. -/
def Plain (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → pfcOf q.pfc = none ∧ creditOf q.pfc = none ∧ servesHead q = true

/-- The byte counter of the port after the packet at position `i` leaves. -/
def charged (bytes : Option (alloc.vec.Vec U64)) (seen : List Seen) (i : Nat) :
    Option (alloc.vec.Vec U64) :=
  match bytes, seen[i]? with
  | some v, some (some (_, packet)) =>
    match v.val[0]? with
    | some b => match U64.checked_sub b packet.size_bytes with
      | some left => some (v.set 0#usize left)
      | none => some v
    | none => some v
  | _, _ => bytes

/-- What every discipline changes for the packet at position `i`: its bytes
    leave the counter, and its record leaves with it. -/
def leaving (kept : Kept) (seen : List Seen) (i : Nat) : Kept :=
  { kept with bytes := charged kept.bytes seen i, records := without kept.records seen[i]?.join }

/-- The port serves its head. -/
def heads : Policy where
  pick _ queue _ := if queue = [] then none else some 0
  start kept seen i _ := leaving kept seen i

/-- The call as the dispatch interface sees it: Scalar passes no outbound list. -/
def step (HPCC SPRAY : Bool) (x : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event) := do
  let (r, y, out, _) ← scalar.switch.TransitionState.switch_tx_ready_with HPCC SPRAY x node parent before none
  ok (r, y, out)

/-- `index_mut` on a slice writes back its slot. -/
theorem slice_taken {α : Type} {v : Slice α} {i : Usize} {a : α} {back : α → Slice α}
    (run : Slice.index_mut_usize v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ ∀ b, (back b).val = v.val.set i.val b := by
  unfold Slice.index_mut_usize at run
  obtain ⟨c, read, run⟩ := bound run
  cases same run
  exact ⟨DispatchProof.Route.slice_at read, fun b => by simp⟩

abbrev waitingOps := alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue

theorem popped {q q' : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {first : Option event.PayloadId} (run : waitingOps.pop q = ok (first, q')) :
    q.contents.head? = first ∧ q'.contents = q.contents.tail := by
  simp [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.pop,
    alloc.collections.vec_deque.VecDeque.pop_front] at run
  exact ⟨run.1, by rw [← run.2]⟩

/-- A successful head service pops the head and charges its bytes. -/
theorem headed {T : Type} {ops : core.ops.function.FnOnce T event.PayloadId
      (core.result.Result Unit scalar.ExecutionError)} {node : event.NodeId}
    {waiting left : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global}
    {busy busy' : Option event.PayloadId} {bytes size bytes' : U64} {c : T} {id : event.PayloadId}
    (run : scalar.queue.head waitingOps ops node waiting busy bytes size c =
      ok (.Ok id, left, busy', bytes')) :
    waiting.contents.head? = some id ∧ left.contents = waiting.contents.tail ∧ busy' = some id ∧
      U64.checked_sub bytes size = some bytes' := by
  unfold scalar.queue.head at run
  obtain ⟨⟨o, q⟩, pop, run⟩ := bound run
  obtain ⟨head, tail⟩ := popped pop
  cases o with
  | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some first =>
  obtain ⟨r, some', run⟩ := bound run
  cases same some'
  kept run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok _ =>
  kept run
  simp only [bind_ok, lift] at run
  cases less : U64.checked_sub bytes size with
  | none => rw [less] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some n =>
  rw [less] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  cases same run
  exact ⟨head, tail, rfl, rfl⟩

/-- A start stores no packet and removes none. -/
theorem begun_size {x y : Rust} {node : event.NodeId} {payload : event.PayloadId} {packet : image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.start_transmission x node payload = ok (.Ok packet, y)) :
    StoreProof.storeSize y.packets = StoreProof.storeSize x.packets := by
  obtain ⟨e, stored, rfl, named, _⟩ := begun store run
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  unfold scalar.residency.start at step
  obtain ⟨⟨o, back⟩, get, step⟩ := bound step
  cases o with
  | none => cases same step
  | some r =>
  have step : (lift (U64.checked_add r.transmitters 1#u64) >>= _) = _ := step
  simp only [lift, bind_ok] at step
  cases add : U64.checked_add r.transmitters 1#u64 with
  | none => rw [add] at step; obtain ⟨_, no, step⟩ := bound step; cases same no; stopped step
  | some n =>
  rw [add] at step
  obtain ⟨_, yes, step⟩ := bound step
  cases same yes
  obtain ⟨_, again, step⟩ := bound step
  cases same again
  obtain ⟨_, goes, step⟩ := bound step
  cases same goes
  obtain ⟨one, two⟩ := Prod.mk.inj (same step)
  have one : r.descriptor = e.descriptor := core.result.Result.Ok.inj one
  subst two
  refine StoreProof.shipped_sized.get_mut x.packets payload store _ back get _ (by exact (congrArg _ one).trans named) ?_
  intro none'
  simp only [packets, StoreProof.specOf, none', Option.map_none] at stored
  cases stored

/-- **What the service of the packet at position `i` leaves in the port**, before
    the children are sent. `q'` is the queue after it. -/
structure Started (SPRAY : Bool) (x y : Rust) (slot : Nat) (s : image.SwitchState)
    (q q' : image.SwitchQueueState) (egress : event.LinkId) (i : Nat) (payload : event.PayloadId)
    (e : StoreSpec.Entry image.PacketDescriptor)
    (target : core.result.Result event.NodeId scalar.ExecutionError) : Prop where
  at' : q.queue.contents[i]? = some payload
  fits : i ≤ Usize.max
  left : q'.queue.contents = q.queue.contents.eraseIdx i
  busy : q'.in_service = some payload
  wake : q'.tx_ready_pending = false
  records : recordsOf q'.pfc = recordsOf q.pfc
  states : ∃ s', s'.queues.val = [q'] ∧ s' = { s with queues := s'.queues } ∧
    y.switch_states.val = x.switch_states.val.set slot s'
  bytes : ∃ v b b' v', x.switch_queue_bytes.val[slot]? = some v ∧ v.val[0]? = some b ∧
    U64.checked_sub b e.descriptor.size_bytes = some b' ∧ v'.val = v.val.set 0 b' ∧
    y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v'
  frame : ∃ states bytes ps orders probe, y = { x with
    switch_states := states, switch_queue_bytes := bytes, packets := ps, switch_pfc_orders := orders
    pfc_service_probe := probe }
  orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i
  stored : packets x payload.val = some e
  named : e.descriptor.id = payload
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  table : packets y = fun p => if p = payload.val then
    some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
    else packets x p
  size : StoreProof.storeSize y.packets = StoreProof.storeSize x.packets
  step : ∀ t l, linkOf x.image egress = some l → target = .Ok t →
    ∃ way, decodes SPRAY x e.descriptor = ok way ∧ pathVia x.image way egress e.descriptor = some (l, t)

/-- What `serve` does at a port: nothing may leave, or one packet starts. -/
def Serving (SPRAY : Bool) (x y : Rust) (slot : Nat) (s : image.SwitchState) (q : image.SwitchQueueState)
    (egress : event.LinkId) (pick : Option Nat)
    (after : Nat → PfcControl.Threshold.Signals → image.SwitchQueueState → Prop) :
    Option scalar.switch.ServedPacket → Prop
  | none => pick = none ∧ ∃ s' states, s'.queues.val = [{ q with tx_ready_pending := false }] ∧
      s' = { s with queues := s'.queues } ∧ y = { x with switch_states := states } ∧
      states.val = x.switch_states.val.set slot s'
  | some v => ∃ i q' payload e, pick = some i ∧ after i v.update q' ∧ v.packet = e.descriptor ∧
      Started SPRAY x y slot s q q' egress i payload e v.target

theorem served_head {SPRAY : Bool} {x y : Rust} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    {served : Option scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (lone : s.queues.val = [q])
    (zero : port.queue_slot.val = 0)
    (run : scalar.switch.TransitionState.serve_head SPRAY x parent port = ok (.Ok served, y)) :
    q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
      (if q.queue.contents.map (·.val) = [] then none else some 0)
      (fun i u q' => i = 0 ∧ u = (none, none) ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧
        q' = { q with queue := q'.queue, in_service := q'.in_service, tx_ready_pending := false }) served := by
  unfold scalar.switch.TransitionState.serve_head at run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := by
    rw [lone, zero] at atQueue; simpa using atQueue
  have fresh : ∀ z, (putQueue z).val = [z] := by
    intro z; rw [writeQueue, lone, zero]; rfl
  obtain ⟨⟨r, wake⟩, claim, run⟩ := bound run
  dsimp only at run claim
  unfold scalar.pfc.egress.claim at claim
  cases free : q.in_service with
  | some id =>
    simp only [free, core.option.Option.is_some, Option.isSome_some, ite_true] at claim
    cases same claim
    stopped run
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at claim
  cases same claim
  kept run
  obtain ⟨o, peek, run⟩ := bound run
  have peek : q.queue.contents.head? = o := by
    revert peek
    cases h : q.queue.contents.head? <;> intro peek <;>
    simpa [h, core.option.OptionShared0T.copied,
      alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head,
      alloc.collections.vec_deque.VecDeque.front] using peek
  cases o with
  | none =>
    cases same run
    exact ⟨by simp [List.head?_eq_none_iff.mp peek], _, _, by rw [fresh, free], rfl, rfl, writeState _⟩
  | some payload =>
  obtain ⟨rest, left⟩ : ∃ rest, q.queue.contents = payload :: rest := by
    cases h : q.queue.contents with
    | nil => rw [h] at peek; cases peek
    | cons a l => rw [h] at peek; exact ⟨l, by rw [Option.some.inj peek]⟩
  obtain ⟨⟨r, ps⟩, start, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok packet =>
  have start' : scalar.TransitionState.start_transmission x parent.target payload =
      ok (.Ok packet, { x with packets := ps }) := by
    unfold scalar.TransitionState.start_transmission; rw [start, bind_ok]; rfl
  obtain ⟨e, stored, rfl, named, _, inv, table⟩ := begun store start'
  kept run
  obtain ⟨⟨v, putBytes⟩, readBytes, run⟩ := bound run
  obtain ⟨⟨b, putByte⟩, readByte, run⟩ := bound run
  obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
  obtain ⟨atByte, writeByte⟩ := taken readByte
  obtain ⟨⟨r, waiting, busy, b'⟩, head, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok id =>
  obtain ⟨first, tail, rfl, less⟩ := headed head
  obtain rfl : payload = id := by rw [left] at first; exact Option.some.inj first
  kept run
  obtain ⟨r, step, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok step' =>
  kept run
  cases same run
  refine ⟨0, { q with queue := waiting, in_service := some payload, tx_ready_pending := false }, payload, e,
    by simp [left], ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact { at' := by simp [left]
          fits := Nat.zero_le _
          left := by rw [tail, left]; rfl
          busy := rfl, wake := rfl, records := rfl
          states := ⟨_, fresh _, rfl, writeState _⟩
          bytes := ⟨v, b, b', putByte b', atBytes, by rw [zero] at atByte; exact atByte, less,
            by rw [writeByte, zero], writeBytes _⟩
          frame := ⟨_, _, _, _, _, rfl⟩
          orders := fun _ _ => rfl
          stored := stored, named := named, store := inv, table := table, size := by exact (begun_size store start' :)
          step := fun t l link aim => step_found step link aim }

/-- **What the publication of a start does.** The control frame, if there is one, comes
    first and stores its packet. The switch state keeps only the new cursor. -/
def Published (x y : Rust) (slot : Nat) (parent : event.Event) (suffix : scalar.pfc.egress.Suffix)
    (before out : alloc.vec.Vec event.Event) (s : image.SwitchState)
    (frame : Option (Recorded × image.PacketDescriptor)) : Prop :=
  ∃ mid cursor last states ps, Batch parent s.next_origin_seq before (frame.map (·.1)).toList cursor mid ∧
    suffix.emit parent cursor mid = ok (.Ok (), last, out) ∧
    (∀ f ∈ frame, packets x f.1.event.payload.val = none) ∧
    y = { x with switch_states := states, packets := ps } ∧
    StoreProof.StoreInv StoreProof.payloadOf ps ∧ packets y = joined parent (packets x) frame ∧
    states.val = x.switch_states.val.set slot { s with next_origin_seq := last }

theorem published {x y : Rust} {slot : Usize} {parent : event.Event} {plan : Option scalar.PfcFramePlan}
    {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    Published x y slot.val parent suffix before out s (frameOf x.image plan parent s.next_origin_seq) := by
  unfold scalar.switch.TransitionState.publish_switch_children at run
  obtain ⟨r0, len, run⟩ := bound run
  obtain ⟨count, unwrap, run⟩ := bound run
  have counted : nodes x.image = some count := by
    simp only [nodes, len, bind_ok, unwrap, result_ok]
  obtain ⟨⟨s0, put⟩, readState, run⟩ := bound run
  obtain ⟨atState, write⟩ := taken readState
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain ⟨⟨r, last, c, sent⟩, publish, run⟩ := bound run
  cases same run
  unfold scalar.pfc.egress.publish at publish
  cases plan with
  | none =>
    obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
    cases same publish
    exact ⟨before, _, last, _, _, .nil .., emit, fun _ no => (by cases no), rfl, store, rfl, write _⟩
  | some plan =>
    obtain ⟨⟨r', cursor, ps, mid⟩, deliver, publish⟩ := bound publish
    replace publish := passed publish
    rcases publish with ⟨_, rfl, publish⟩ | ⟨_, rfl, publish⟩
    swap
    · failed publish
    obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
    cases same publish
    obtain ⟨frame, spoke, wrote, free, kept, table⟩ :=
      delivered (net := x.image) (by simp [alloc.vec.Vec.deref, Slice.from_val]) counted store deliver
    have spoke' : frameOf x.image (some plan) parent s.next_origin_seq =
        some (frame, pfcPacket plan frame.event.payload) := by
      simp only [frameOf, Option.bind_some, spoke, Option.map_some]
    rw [spoke']
    refine ⟨mid, cursor, last, _, _, .cons wrote (.nil ..), emit, ?_, rfl, kept, table, write _⟩
    intro f mem
    obtain rfl := Option.some.inj mem
    exact free

/-! ## The whole call -/

/-- A successful suffix had a target. -/
theorem targeted {payload : event.PayloadId} {d a cursor last : U64} {parent : event.Event}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.pfc.egress.Suffix.emit (.Service payload d a target) parent cursor before =
      ok (.Ok (), last, out)) : ∃ t, target = .Ok t := by
  cases target with
  | Ok t => exact ⟨t, rfl⟩
  | Err e =>
    simp only [scalar.pfc.egress.Suffix.emit] at run
    obtain ⟨⟨r, c, b⟩, _, run⟩ := bound run
    cases r with
    | Err _ => stopped run
    | Ok _ => kept run; stopped run

/-- **The effect of a start**, from what it did to the port and what it published. -/
theorem started_took {SPRAY : Bool} {hosts : Rust → List (Row H)} {policy : Policy} {x x1 x2 y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event} {slot : Nat}
    {s : image.SwitchState} {q q' : image.SwitchQueueState} {egress : event.LinkId} {i : Nat}
    {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {target : core.result.Result event.NodeId scalar.ExecutionError} {link : image.LinkDescriptor}
    {arrival departure : U64} {plan : U64 → Option (Recorded × image.PacketDescriptor)}
    (real : Real (storage sentBits hosts) x) (at' : x.switch_states.val[slot]? = some s) (lone : s.queues.val = [q])
    (free : q.in_service = none) (link' : q.egress_link = some egress)
    (unique : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue.Nodup)
    (F : Started SPRAY x x1 slot s q q' egress i payload e target)
    (picks : policy.pick (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) = some i)
    (start : policy.start (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest
        (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) i parent =
      { leaving (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest
          (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) i with
        queues := [erase q'], order := orderAt x1.switch_pfc_orders slot })
    (sends : ∀ first, policy.sends (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest
      (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) i parent first = plan first)
    (note : Recorded x1 x2) (linked : linkOf x.image egress = some link) (source : link.source = node.id)
    (arrives : link.arrival_time_ns parent.key.time_ns e.descriptor.size_bytes = ok (.Ok arrival))
    (departs : U64.checked_sub arrival link.propagation_ns = some departure)
    (publishes : ∀ s', x2.switch_states.val[slot]? = some s' → StoreProof.StoreInv StoreProof.payloadOf x2.packets →
      Published x2 y slot parent (.Service e.descriptor.id departure arrival target)
        before out s' (plan s'.next_origin_seq)) :
    ∃ N, Took sentBits SPRAY hosts policy x y node parent before out slot
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) N := by
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest.queues = [erase q] := by
    simp [row, lone]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  obtain ⟨states1, bytes1, ps, orders1, probe, rfl⟩ := F.frame
  obtain ⟨_, _, _, _, rfl⟩ := note
  obtain ⟨s', one, shape, written⟩ := F.states
  obtain ⟨w, b0, b1, w', atBytes, atByte, less, charge, bytesOut⟩ := F.bytes
  have fits := (List.getElem?_eq_some_iff.mp at').1
  have at1 : states1.val[slot]? = some s' := by
    dsimp only at written; rw [written, List.getElem?_set_self fits]
  have origin : s'.next_origin_seq = s.next_origin_seq := by rw [shape]
  obtain ⟨mid, cursor, last, states2, ps2, prior, emit, novel, rfl, kept, joins, final⟩ :=
    publishes s' at1 F.store
  obtain ⟨t, aim⟩ := targeted emit
  obtain ⟨way, choice, aim'⟩ := F.step t link linked aim
  rw [aim, F.named] at emit
  dsimp only at final written bytesOut linked
  rw [written, List.set_set] at final
  rw [origin] at prior novel joins
  have novel : ∀ f ∈ plan s.next_origin_seq, packets x f.1.event.payload.val = none := by
    intro f mem
    have := (congrFun F.table f.1.event.payload.val).symm.trans (novel f mem)
    dsimp only at this
    split at this
    · cases this
    · exact this
  have bytesFit := (List.getElem?_eq_some_iff.mp atBytes).1
  have waits : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue[i]? =
      some payload.val := by rw [queueR, List.getElem?_map, F.at']; rfl
  refine ⟨_, .serve (i := i) (payload := payload) (e := e) (link := link) (target := t)
    (moved_of at' final (fun i ne => by dsimp only; rw [bytesOut, List.getElem?_set_ne (Ne.symm ne)])
      F.orders (by simp [one]) real.single rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
      fun _ => by simp only [one, lone, List.head?_cons, Option.bind_some, F.records])
    (by simp [row, lone, free]) picks waits F.fits ?_ F.stored F.named kept (sends _) novel
    (joins.trans (congrArg (fun t => joined parent t (plan s.next_origin_seq)) F.table)) source choice ?_
    arrives departs rfl prior emit⟩
  · rw [start]
    have size : (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue)[i]? =
        some (some (e.sourceTime, { e.descriptor with ecn_marked := false })) := by
      simp only [seenIn, List.getElem?_map, waits, Option.map_some, F.stored]; rfl
    have counted : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest.bytes = some w :=
      atBytes
    have charged' : charged (some w) (seenIn x
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) i = some w' := by
      simp only [charged, size, atByte, less, Option.some.injEq]
      exact alloc.vec.Vec.ext _ _ (by simp [charge])
    have records := shown_erase (before := recordsOf q.pfc) (after := recordsOf q.pfc) (i := i)
      (packet := (e.sourceTime, { e.descriptor with ecn_marked := false }))
      (queue := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue)
      (by rw [waits, ← F.named]) unique (fun _ _ => rfl)
    have queueN : ({ s' with next_origin_seq := last } : image.SwitchState).queues.val = [q'] := one
    have left' : q'.queue.contents.map (·.val) = (q.queue.contents.map (·.val)).eraseIdx i := by
      rw [F.left, List.eraseIdx_map]
    have recordsR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest.records =
        shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue (recordsOf q.pfc) := by
      simp [row, lone]
    have rest : ∀ kept : Kept, kept.bytes = some w → kept.records =
        shown (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue (recordsOf q.pfc) →
        leaving kept (seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) i =
        { kept with
          bytes := some w'
          records := shown ((q.queue.contents.map (·.val)).eraseIdx i) (recordsOf q.pfc) } := by
      intro kept one two
      unfold leaving
      rw [one, two, charged', size, Option.join_some, ← records, queueR]
    rw [rest _ counted recordsR, queueR]
    rw [shape]
    simp only [row, one, List.head?_cons, Option.map_some, Option.getD_some, Option.bind_some,
      Option.any_some, F.busy, F.wake, F.records, left', bytesOut, List.getElem?_set_self bytesFit,
      List.map_cons, List.map_nil]
  · simp only [wayOut, queues]
    have link'' : (erase q).egress_link = some egress := link'
    rw [link'', Option.bind_some]
    exact aim'

/-- **The effect of the shipped arm** at a port without credits, from the effect
    of its `serve`. -/
theorem serve_took {SPRAY : Bool} {hosts : Rust → List (Row H)} {policy : Policy} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (storage sentBits hosts) x)
    (single : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (free' : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      ∀ q, r.rest.queues = [erase q] → creditOf q.pfc = none)
    (serves : ∀ {port : scalar.switch.SwitchPort} {s : image.SwitchState} {q : image.SwitchQueueState}
      {served y}, x.switch_states.val[port.state_slot.val]? = some s → s.queues.val = [q] →
      port.state_slot.val = node.state_slot.val →
      port.queue_slot.val = 0 → q.egress_link = some port.egress_link →
      ((row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue.Nodup ∧
        Named x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue) →
      scalar.switch.TransitionState.serve false SPRAY x node parent port = ok (.Ok served, y) →
      let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s
      q.in_service = none ∧ Serving SPRAY x y port.state_slot.val s q port.egress_link
        (policy.pick R.rest R.queue (seenIn x R.queue)) (fun i u q' =>
          policy.start R.rest (seenIn x R.queue) i parent =
            { leaving R.rest (seenIn x R.queue) i with
              queues := [erase q'], order := orderAt y.switch_pfc_orders port.state_slot.val } ∧
          ∀ first, policy.sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) served)
   
    (run : step false SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits SPRAY hosts policy x y node parent before out node.state_slot.val R N := by
  unfold step at run
  obtain ⟨⟨r, y', out', bag⟩, run, eq⟩ := bound run
  cases same eq
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨a, b⟩, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  obtain ⟨home, zero, s, q, at', lone⟩ := port_found real.whole real.single port
  dsimp only at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  have old := row_at (sentBits := sentBits) (hosts := hosts) at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).rest.queues = [erase q] := by
    simp [row, lone]
  have noCredit : image.SwitchLinkControl.credit_in false q.pfc = ok none := by
    have := free' _ (home ▸ old) q queues
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [creditOf, image.SwitchLinkControl.credit_in]
  cases link' : q.egress_link with
  | none => rw [link'] at run; cases same run
  | some egress =>
  rw [link'] at run
  simp only [noCredit, bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false] at run
  obtain ⟨⟨r, x1⟩, serve, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨served, rfl, run⟩ | ⟨e, rfl, run⟩
  swap
  · failed run
  have holds := single _ (home ▸ old)
  have unique := holds.1
  obtain ⟨free, effect⟩ := serves (port := ⟨a, b, egress⟩) at' lone home zero link' holds serve
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image a.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  rw [← home]
  cases served with
  | none =>
    obtain ⟨nothing, s', states, one, shape, rfl, written⟩ := effect
    cases same run
    refine ⟨_, _, .idle (moved_of at' written (fun _ _ => rfl) (fun _ _ => rfl) (by rw [one]; rfl)
      real.single rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ fun _ => by rw [one, lone]; rfl) (by simp [row, lone, free]) nothing ?_ rfl rfl⟩
    rw [shape]
    simp [row, lone, one, erase]
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨start, sends⟩, packet, F⟩ := effect
    dsimp only at run
    simp only [packet] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, x2⟩, note, run⟩ := bound run
    replace note := observed note
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨⟨r, x3, bag'⟩, send, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨suffix, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨rfl, link, arrival, departure, linked, source, arrives, departs, rfl⟩ := launched send
    obtain ⟨⟨r, x4, sent⟩, publish, run⟩ := bound run
    cases same run
    exact ⟨_, started_took real at' lone free link' unique F picks start sends note
      (by obtain ⟨_, _, _, _, _, rfl⟩ := F.frame; obtain ⟨_, _, _, _, rfl⟩ := note; exact linked) source arrives departs
      fun s' at2 inv => by
        have net : x3.image = x.image := by
          obtain ⟨_, _, _, _, _, rfl⟩ := F.frame; obtain ⟨_, _, _, _, rfl⟩ := note; rfl
        rw [← net]; exact published at2 inv publish⟩

/-- The effect at a port without PFC or credits that serves its head. -/
theorem head_took {SPRAY : Bool} {hosts : Rust → List (Row H)} {x y : Rust}
    {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (real : Real (storage sentBits hosts) x)
    (plain : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r → Plain r.rest)
    (single : ∀ r, ((storage sentBits hosts).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (run : step false SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits SPRAY hosts heads x y node parent before out node.state_slot.val R N := by
  refine serve_took real single
    (fun r here q queues => by
    simpa only [erase, creditOf_unrecorded] using (plain r here _ queues).2.1) ?_ run
  intro port s q served y at' lone home zero _ _ run
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone]
  obtain ⟨noPfc, _, headed'⟩ :=
    plain _ (home ▸ row_at (sentBits := sentBits) (hosts := hosts) at') (erase q) queues
  have noPfc : image.SwitchLinkControl.pfc_in false q.pfc = ok none := by
    simp only [erase, pfcOf_unrecorded] at noPfc
    cases h : q.pfc with
    | none => rfl
    | some c => cases c <;> simp_all [pfcOf, image.SwitchLinkControl.pfc_in]
  have serves : scalar.scheduler_serves_head q.scheduler = ok true := by
    change servesHead (erase q) = true at headed'
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at headed'
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  unfold scalar.switch.TransitionState.serve at run
  obtain ⟨s0, readS, run⟩ := bound run
  obtain ⟨q0, readQ, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (at'.symm.trans (looked readS))
  obtain rfl : q = q0 := by
    have := looked readQ; rw [lone, zero] at this; simpa using this
  simp only [serves, noPfc, bind_ok, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ite_false, ite_true] at run
  obtain ⟨free, effect⟩ := served_head real.store at' lone zero run
  refine ⟨free, ?_⟩
  rw [← queueR] at effect
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨rfl, plan, order, shape⟩, packet, F⟩ := effect
    refine ⟨0, q', payload, e, picks, ⟨?_, fun _ => by rw [plan]; rfl⟩, packet, F⟩
    change leaving _ _ _ = _
    have same' : erase q' = erase q := by rw [shape]; rfl
    rw [same', ← queues, order]; rfl

/-- The run decodes the path `via` for each stored packet of the queue. -/
def Chosen (SPRAY : Bool) (via : HostArm.Paths) (x : Rust) (queue : List Nat) : Prop :=
  ∀ p ∈ queue, ∀ e, packets x p = some e → ∀ way, decodes SPRAY x e.descriptor = ok way → way = via e.descriptor.id

end DispatchProof.SwitchReady
