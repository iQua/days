import Proof.Dispatch.ControlFrame
import Proof.Adaptive.Publication
import Proof.Dispatch.SackHostSend

/-! # What `switch_tx_ready` does to the real state

`Serving` states what the port's `serve` does, for any discipline and queue
position, and `served_head` proves it for a port that serves its head: FIFO,
static priority and WFQ, without link control. [SwitchTook.lean](SwitchTook.lean)
reads the effect of the whole call on the rows off it. -/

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

/-- The row of a service changes only the rows of the mechanisms. -/
theorem noted (x : Rust) (node : image.NodeDescriptor) (slot : Usize) (key : event.EventKey)
    (packet : image.PacketDescriptor) :
    Leads (scalar.TransitionState.observe_service_start x node slot key packet)
      fun out => Rowed x out.2 := by
  unfold scalar.TransitionState.observe_service_start
  repeat' first
    | exact leads_ok ⟨_, rfl⟩
    | refine leads_bind fun _ => ?_
    | split
    | dsimp only

theorem observed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event} {slot : Usize}
    {packet : image.PacketDescriptor}
    {threshold : Option mechanism_trace.PfcThresholdTransitionRecord}
    {row : Option mechanism_trace.MechanismTransitionRecord}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.switch.TransitionState.observe_service x node parent slot packet threshold row =
      ok (status, y)) : Rowed x y := by
  unfold scalar.switch.TransitionState.observe_service at run
  obtain ⟨⟨full, z⟩, record, run⟩ := bound run
  have first : Rowed x z := by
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
      exact ⟨_, rfl⟩
  refine first.trans ?_
  change (if full = true then _ else _) = _ at run
  split at run
  · obtain ⟨w, push, run⟩ := bound run
    have second : Rowed z w := by
      split at push
      · cases same push; exact .refl _
      · obtain ⟨_, _, push⟩ := bound push; cases same push; exact ⟨_, rfl⟩
    refine second.trans ?_
    obtain ⟨⟨r, v⟩, start, run⟩ := bound run
    have third : Rowed w v := noted _ _ _ _ _ _ start
    obtain ⟨cf, _, run⟩ := bound run
    cases cf with
    | Continue _ => cases same run; exact third
    | Break _ => obtain ⟨_, _, run⟩ := bound run; cases same run; exact third
  · cases same run; exact .refl _

/-! ## The link and the next LP -/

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
  have plain : ∀ {b : Bool} {route : Slice event.LinkId}, image.PacketKind.travels_forward packet.kind = ok b →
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

/-- What a discipline does for a token: the queue position of the packet that
    may leave, and its own step for that packet. -/
structure Policy where
  pick : Kept → List Nat → List Seen → Option Nat
  start : Kept → List Seen → Nat → Raw → Kept
  /-- The control frame that a start sends before the packet, from the given
      cursor, with its own packet. -/
  sends : Kept → List Seen → Nat → Raw → U64 → Option (Recorded × image.PacketDescriptor) :=
    fun _ _ _ _ _ => none
  /-- What the link control settles for the packet. A call that returned has done it. -/
  owes : Kept → List Seen → Nat → Raw → Prop := fun _ _ _ _ => True

/-- The way out of a switch port. -/
def wayOut (via : Option spray.DecodedPath) (kept : Kept) (packet : image.PacketDescriptor) :
    Option (TimeProof.Hop × U64) :=
  match kept.queues with
  | [q] => q.egress_link.bind fun link => pathVia kept.net via link packet
  | _ => none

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
    leave the counter, and its record and its SACK blocks leave with it. -/
def leaving (kept : Kept) (seen : List Seen) (i : Nat) : Kept :=
  { kept with
    bytes := charged kept.bytes seen i, records := without kept.records seen[i]?.join
    options := without kept.options seen[i]?.join }

/-- The port serves its head. -/
def heads : Policy where
  pick _ queue _ := if queue = [] then none else some 0
  start kept seen i _ := leaving kept seen i

/-- The answer of a call without the bit that says if it marked. -/
def settled : core.result.Result Bool scalar.ExecutionError → core.result.Result Unit scalar.ExecutionError
  | .Ok _ => .Ok ()
  | .Err e => .Err e

/-- The call as the dispatch interface sees it: Scalar passes no outbound list. `TRIM` says that the image has a port
    that trims, marks at departure or carries SACK options. -/
def step (HPCC SPRAY TRIM : Bool) (x : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before : alloc.vec.Vec event.Event) :
    Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event) := do
  let (r, y, out, _) ← scalar.switch.TransitionState.switch_tx_ready_with HPCC SPRAY TRIM x node parent before none
  ok (settled r, y, out)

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

/-! ## The link control with and without telemetry -/

/-- The telemetry of a port. -/
def intOf : Option image.SwitchLinkControl → Option hpcc.SwitchIntState
  | some (.Int int) => some int
  | some (.PfcInt both) => some both.int
  | some (.CreditInt both) => some both.int
  | some (.Sack port) => port.int
  | _ => none

/-- A link control with a new telemetry state. -/
def withInt : Option image.SwitchLinkControl → hpcc.SwitchIntState → Option image.SwitchLinkControl
  | some (.Int _), int => some (.Int int)
  | some (.PfcInt both), int => some (.PfcInt { both with int := int })
  | some (.CreditInt both), int => some (.CreditInt { both with int := int })
  | some (.Sack port), int => some (.Sack { port with int := port.int.map fun _ => int })
  | control, _ => control

/-- A link control with a new PFC state. -/
def withPfc : Option image.SwitchLinkControl → image.PfcQueueState → Option image.SwitchLinkControl
  | some (.PfcInt both), p => some (.PfcInt { both with pfc := p })
  | some (.Sack port), p => some (.Sack { port with pfc := some p })
  | _, p => some (.Pfc p)

/-- A link control with a new credit state. -/
def withCredit : Option image.SwitchLinkControl → image.CreditQueueState → Option image.SwitchLinkControl
  | some (.CreditInt both), c => some (.CreditInt { both with credit := c })
  | _, c => some (.Credit c)

/-- Only a run with HPCC has ports with telemetry. -/
def Telemetric (HPCC : Bool) (control : Option image.SwitchLinkControl) : Prop := HPCC = false → intOf control = none

theorem pfc_read {HPCC : Bool} {control : Option image.SwitchLinkControl} (known : Telemetric HPCC control) :
    image.SwitchLinkControl.pfc_in HPCC control = ok (pfcOf control) := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first
    | rfl
    | (cases known rfl; done)
    | simp [image.SwitchLinkControl.pfc_in, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref, pfcOf]

theorem credit_read {HPCC : Bool} {control : Option image.SwitchLinkControl} (known : Telemetric HPCC control) :
    image.SwitchLinkControl.credit_in HPCC control = ok (creditOf control) := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first | rfl | cases known rfl

/-- The PFC state that a port lends, and what writing it back leaves. -/
theorem pfc_lent {HPCC : Bool} {control : Option image.SwitchLinkControl} {p : image.PfcQueueState} {o back}
    (known : Telemetric HPCC control) (which : pfcOf control = some p)
    (run : image.SwitchLinkControl.pfc_in_mut HPCC control = ok (o, back)) :
    o = some p ∧ ∀ p', back (some p') = withPfc control p' := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;>
    first | (cases which; done) | (cases known rfl; done) | (cases same run; cases which; exact ⟨rfl, fun _ => rfl⟩)

theorem credit_lent {HPCC : Bool} {control : Option image.SwitchLinkControl} {c : image.CreditQueueState} {o back}
    (known : Telemetric HPCC control) (which : creditOf control = some c)
    (run : image.SwitchLinkControl.credit_in_mut HPCC control = ok (o, back)) :
    o = some c ∧ ∀ c', back (some c') = withCredit control c' := by
  cases HPCC <;> rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;>
    first | (cases which; done) | (cases known rfl; done) | (cases same run; cases which; exact ⟨rfl, fun _ => rfl⟩)

/-- A port has PFC or credits, not both. -/
theorem watched_free {control : Option image.SwitchLinkControl} {p : image.PfcQueueState}
    (which : pfcOf control = some p) : creditOf control = none := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first | rfl | cases which

theorem credit_alone {control : Option image.SwitchLinkControl} {c : image.CreditQueueState}
    (which : creditOf control = some c) : pfcOf control = none := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first | rfl | cases which

theorem withCredit_same {control : Option image.SwitchLinkControl} {c : image.CreditQueueState}
    (which : creditOf control = some c) : withCredit control c = control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> cases which <;> rfl

theorem unrecorded_withPfc (control : Option image.SwitchLinkControl) (p : image.PfcQueueState) :
    unrecorded (withPfc control p) = withPfc (unrecorded control) p := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

theorem unrecorded_withCredit (control : Option image.SwitchLinkControl) (c : image.CreditQueueState) :
    unrecorded (withCredit control c) = withCredit (unrecorded control) c := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

theorem pfcOf_with (control : Option image.SwitchLinkControl) (p : image.PfcQueueState) :
    pfcOf (withPfc control p) = some p := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

theorem creditOf_with (control : Option image.SwitchLinkControl) (c : image.CreditQueueState) :
    creditOf (withCredit control c) = some c := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

/-- A new PFC state leaves the telemetry of a PFC port alone. -/
theorem withPfc_int {control : Option image.SwitchLinkControl} {p : image.PfcQueueState}
    (which : pfcOf control = some p) (p' : image.PfcQueueState) :
    intOf (withPfc control p') = intOf control ∧ recordsOf (withPfc control p') = recordsOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first | exact ⟨rfl, rfl⟩ | cases which

theorem withCredit_int {control : Option image.SwitchLinkControl} {c : image.CreditQueueState}
    (which : creditOf control = some c) (c' : image.CreditQueueState) :
    intOf (withCredit control c') = intOf control ∧ recordsOf (withCredit control c') = recordsOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> first | exact ⟨rfl, rfl⟩ | cases which

/-- New telemetry leaves the PFC state and the credits alone. -/
theorem pfcOf_int (control : Option image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    pfcOf (withInt control int) = pfcOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

theorem creditOf_int (control : Option image.SwitchLinkControl) (int : hpcc.SwitchIntState) :
    creditOf (withInt control int) = creditOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

/-- A port is telemetric with or without its records. -/
theorem telemetric_unrecorded {HPCC : Bool} {control : Option image.SwitchLinkControl} :
    Telemetric HPCC (unrecorded control) ↔ Telemetric HPCC control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> simp [Telemetric, unrecorded, intOf]

/-- **What the service of the packet at position `i` leaves in the port**, before
    the children are sent. `q'` is the queue after it. -/
structure StartedAt (j : Nat) (SPRAY : Bool) (x y : Rust) (slot : Nat) (s : image.SwitchState)
    (q q' : image.SwitchQueueState) (egress : event.LinkId) (i : Nat) (payload : event.PayloadId)
    (e : StoreSpec.Entry image.PacketDescriptor)
    (target : core.result.Result event.NodeId scalar.ExecutionError) : Prop where
  at' : (waitingPackets q)[i]? = some payload
  fits : i ≤ Usize.max
  left : waitingPackets q' = (waitingPackets q).eraseIdx i
  busy : q'.in_service = some payload
  wake : q'.tx_ready_pending = false
  records : recordsOf q'.pfc = recordsOf q.pfc
  options : optionsOf q'.pfc = optionsOf q.pfc
  /-- The policy that marks at departure is still there, and so is the part that trims. -/
  mark : q'.drop_mark = q.drop_mark
  tuned : tuningOf q' = tuningOf q
  gauge : intOf q'.pfc = intOf q.pfc
  states : ∃ s', s'.queues.val = s.queues.val.set j q' ∧ s' = { s with queues := s'.queues } ∧
    y.switch_states.val = x.switch_states.val.set slot s'
  /-- The bytes of a packet of the discipline leave the counter. A packet of the high FIFO is not in it. -/
  bytes : (high q.pfc = [] ∧ ∃ v b b' v', x.switch_queue_bytes.val[slot]? = some v ∧ v.val[j]? = some b ∧
    U64.checked_sub b e.descriptor.size_bytes = some b' ∧ v'.val = v.val.set j b' ∧
    y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v') ∨
    (high q.pfc ≠ [] ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧ (trimOf q.pfc).isSome = true)
  frame : ∃ states bytes ps orders probe, y = { x with
    switch_states := states, switch_queue_bytes := bytes, packets := ps, switch_pfc_orders := orders
    pfc_service_probe := probe }
  orders : ∀ i, i ≠ slot → orderAt y.switch_pfc_orders i = orderAt x.switch_pfc_orders i
  stored : packets x payload.val = some e
  named : e.descriptor.id = payload
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  lengths : saved y.packets = saved x.packets
  table : packets y = fun p => if p = payload.val then
    some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } }
    else packets x p
  step : ∀ t l, linkOf x.image egress = some l → target = .Ok t →
    ∃ way, decodes SPRAY x e.descriptor = ok way ∧ pathVia x.image way egress e.descriptor = some (l, t)

/-- What `serve` does at a port: nothing may leave, or one packet starts. -/
def ServingAt (j : Nat) (SPRAY : Bool) (x y : Rust) (slot : Nat) (s : image.SwitchState) (q : image.SwitchQueueState)
    (egress : event.LinkId) (pick : Option Nat)
    (after : Nat → PfcControl.Threshold.Signals → image.SwitchQueueState → Prop) :
    Option scalar.switch.ServedPacket → Prop
  | none => pick = none ∧ ∃ s' states, s'.queues.val = s.queues.val.set j { q with tx_ready_pending := false } ∧
      s' = { s with queues := s'.queues } ∧ y = { x with switch_states := states } ∧
      states.val = x.switch_states.val.set slot s'
  | some v => ∃ i q' payload e, pick = some i ∧ after i v.update q' ∧ v.packet = e.descriptor ∧
      StartedAt j SPRAY x y slot s q q' egress i payload e v.target

abbrev Started := StartedAt 0
abbrev Serving := ServingAt 0

/-- No header waits: the discipline serves the port. -/
theorem waits_low {q : image.SwitchQueueState} (low : high q.pfc = []) : waitingPackets q = q.queue.contents := by
  rw [waitingPackets, low]; rfl

theorem served_head {SPRAY : Bool} {x y : Rust} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q : image.SwitchQueueState}
    {served : Option scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q) (low : high q.pfc = [])
    (run : scalar.switch.TransitionState.serve_head SPRAY x parent port = ok (.Ok served, y)) :
    q.in_service = none ∧ ServingAt port.queue_slot.val SPRAY x y port.state_slot.val s q port.egress_link
      (if (waitingPackets q).map (·.val) = [] then none else some 0)
      (fun i u q' => i = 0 ∧ u = (none, none) ∧ y.switch_pfc_orders = x.switch_pfc_orders ∧
        q' = { q with queue := q'.queue, in_service := q'.in_service, tx_ready_pending := false }) served := by
  unfold scalar.switch.TransitionState.serve_head at run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := Option.some.inj (found.symm.trans atQueue)
  have fresh : ∀ z, (putQueue z).val = s.queues.val.set port.queue_slot.val z := writeQueue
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
    exact ⟨by simp [waits_low low, List.head?_eq_none_iff.mp peek], _, _, by rw [fresh, free], rfl, rfl, writeState _⟩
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
  have lengths := HostArm.begun_saved store start'
  have stays : waitingPackets { q with queue := waiting, in_service := some payload, tx_ready_pending := false } = waiting.contents := waits_low low
  refine ⟨0, { q with queue := waiting, in_service := some payload, tx_ready_pending := false }, payload, e,
    by simp [waits_low low, left], ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  exact { at' := by simp [waits_low low, left]
          fits := Nat.zero_le _
          left := by rw [stays, waits_low low, tail, left]; rfl
          busy := rfl, wake := rfl, records := rfl, options := rfl, mark := rfl, tuned := rfl, gauge := rfl
          states := ⟨_, fresh _, rfl, writeState _⟩
          bytes := .inl ⟨low, v, b, b', putByte b', atBytes, atByte, less,
            writeByte _, writeBytes _⟩
          frame := ⟨_, _, _, _, _, rfl⟩
          orders := fun _ _ => rfl
          stored := stored, named := named, store := inv, lengths := lengths, table := table
          step := fun t l link aim => step_found step link aim }

/-- `checked_sub` answers when the subtraction fits. -/
theorem less_some {a b c : U64} (enough : ¬a < b) (run : a - b = ok c) : U64.checked_sub a b = some c := by
  have spec := U64.checked_sub_bv_spec a b
  have fits : b.val ≤ a.val := by simpa [UScalar.lt_equiv] using enough
  obtain ⟨z, ran, val⟩ := Protocols.success (U64.sub_spec fits)
  cases same (run.symm.trans ran)
  cases h : U64.checked_sub a b with
  | none => rw [h] at spec; omega
  | some d =>
    rw [h] at spec
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans val.1.symm))

theorem less_none {a b : U64} (short : a < b) : U64.checked_sub a b = none := by
  have spec := U64.checked_sub_bv_spec a b
  have short : a.val < b.val := by simpa [UScalar.lt_equiv] using short
  cases h : U64.checked_sub a b with
  | none => rfl
  | some d => rw [h] at spec; omega

/-- The part that trims after the first header left, as a row shows it. -/
def shorter (port : trim.TrimQueueState) (size : U64) : trim.TrimQueueState :=
  { port with
    high := ⟨port.high.contents.tail, 0⟩
    high_bytes := (U64.checked_sub port.high_bytes size).getD port.high_bytes }

/-- The link control of a port after the first header left. -/
def shortened (size : U64) : Option image.SwitchLinkControl → Option image.SwitchLinkControl
  | some (.Trim port) => some (.Trim (shorter port size))
  | some (.Sack port) => some (.Sack { port with trim := port.trim.map (shorter · size) })
  | control => control

/-- `take_high` takes the head of the FIFO out, and its bytes. -/
theorem taken_high {port port' : trim.TrimQueueState} {size : U64} {first : Option event.PayloadId}
    (run : trim.take_high port size = ok (first, port')) : (∃ head, first = some head) →
    first = port.high.contents.head? ∧ port'.high.contents = port.high.contents.tail ∧ highView port' = shorter port size ∧
      port'.config = port.config := by
  rintro ⟨head, rfl⟩
  unfold trim.take_high at run
  split at run
  · cases (Prod.mk.inj (same run)).1
  · rename_i fits
    simp only [alloc.collections.vec_deque.VecDeque.pop_front, bind_ok, uncurry] at run
    split at run
    · obtain ⟨left, less, run⟩ := bound run
      obtain ⟨one, two⟩ := Prod.mk.inj (same run)
      subst two
      have less' : U64.checked_sub port.high_bytes size = some left := less_some fits less
      exact ⟨one.symm, rfl, by simp only [highView, shorter, less', Option.getD_some], rfl⟩
    · rename_i none'
      obtain ⟨one, _⟩ := Prod.mk.inj (same run)
      rw [one] at none'; exact absurd rfl none'

/-- **The high FIFO serves its head.** No byte of the data queue is charged. -/
theorem served_high {SPRAY : Bool} {x y : Rust} {parent : event.Event} {port : scalar.switch.SwitchPort}
    {s : image.SwitchState} {q : image.SwitchQueueState} {head : event.PayloadId} {rest : List event.PayloadId}
    {served : scalar.switch.ServedPacket}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q) (first : high q.pfc = head :: rest)
    (run : scalar.switch.TransitionState.serve_high SPRAY x parent port head = ok (.Ok served, y)) :
    q.in_service = none ∧ ∃ q' e, served.packet = e.descriptor ∧ served.update = (none, none) ∧
      y.switch_pfc_orders = x.switch_pfc_orders ∧
      erase q' = { erase q with pfc := shortened e.descriptor.size_bytes (erase q).pfc } ∧
      StartedAt port.queue_slot.val SPRAY x y port.state_slot.val s q q' port.egress_link 0 head e served.target := by
  unfold scalar.switch.TransitionState.serve_high at run
  obtain ⟨⟨s0, putState⟩, readState, run⟩ := bound run
  obtain ⟨⟨q0, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans atState)
  obtain rfl : q = q0 := Option.some.inj (found.symm.trans atQueue)
  have fresh : ∀ z, (putQueue z).val = s.queues.val.set port.queue_slot.val z := writeQueue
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
  obtain ⟨⟨r, ps⟩, start, run⟩ := bound run
  cases r with
  | Err e => stopped run
  | Ok packet =>
  have start' : scalar.TransitionState.start_transmission x parent.target head =
      ok (.Ok packet, { x with packets := ps }) := by
    unfold scalar.TransitionState.start_transmission; rw [start, bind_ok]; rfl
  obtain ⟨e, stored, rfl, named, _, inv, table⟩ := begun store start'
  have lengths := HostArm.begun_saved store start'
  kept run
  obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
  cases o with
  | none => cases (Prod.mk.inj (same run)).1
  | some high =>
  obtain ⟨⟨o, high'⟩, take, run⟩ := bound run
  obtain ⟨other, differ, go⟩ := bound run
  cases other with
  | true => cases (Prod.mk.inj (same go)).1
  | false =>
  simp only [Bool.false_eq_true, ite_false] at go
  obtain rfl : o = some head := by
    cases o with
    | none => simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq] at differ
    | some p =>
      by_cases eq : p = head
      · rw [eq]
      · have : p.val ≠ head.val := fun h => eq (UScalar.eq_of_val_eq h)
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, this] at differ
  obtain ⟨_, left, view, config⟩ := taken_high take ⟨_, rfl⟩
  -- Only the part that trims is new.
  obtain ⟨tops, tail, record, reply, gauge, trims, trimmed, eq, sacks, controls, cuts⟩ : DispatchProof.Completion.high q.pfc = high.high.contents ∧
      DispatchProof.Completion.high (back (some high')) = high'.high.contents ∧ recordsOf (back (some high')) = recordsOf q.pfc ∧
      optionsOf (back (some high')) = optionsOf q.pfc ∧ intOf (back (some high')) = intOf q.pfc ∧
      (trimOf (back (some high'))).isSome = true ∧ (trimOf q.pfc).isSome = true ∧
      unrecorded (back (some high')) = shortened e.descriptor.size_bytes (unrecorded q.pfc) ∧
      (match back (some high') with | some (.Sack _) => true | _ => false) = (match q.pfc with | some (.Sack _) => true | _ => false) ∧
      ((pfcOf (back (some high'))).isSome, (creditOf (back (some high'))).isSome) =
        ((pfcOf q.pfc).isSome, (creditOf q.pfc).isSome) ∧
      (trimOf (back (some high'))).map (·.config.size_bytes) = (trimOf q.pfc).map (·.config.size_bytes) := by
    clear go run
    rcases control : q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rw [control] at lend <;>
      simp only [image.SwitchLinkControl.trim_mut] at lend <;> cases same lend <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, (by simp only [trimOf, Option.map_some, config])⟩ <;>
      simp only [unrecorded, shortened, Option.map_some, view] <;> rfl
  obtain ⟨r, step, go⟩ := bound go
  cases r with
  | Err e => stopped go
  | Ok step' =>
  kept go
  cases same go
  have waits : waitingPackets q = head :: (rest ++ q.queue.contents) := by rw [waitingPackets, first]; rfl
  have shorter' : high'.high.contents = rest := by rw [left, ← tops, first]; rfl
  refine ⟨{ q with pfc := back (some high'), in_service := some head, tx_ready_pending := false }, e, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [erase, eq]
  · exact { at' := by rw [waits]; rfl
            fits := Nat.zero_le _
            left := by rw [waits]; simp only [waitingPackets, tail, shorter']; rfl
            busy := rfl, wake := rfl, records := record, options := reply, mark := rfl
            tuned := by simp only [tuningOf, trims, trimmed, cuts, controls]; exact congrArg (fun b => Tuning.mk _ true b _ _ _) sacks
            gauge := gauge
            states := ⟨_, fresh _, rfl, writeState _⟩
            bytes := .inr ⟨by simp [first], rfl, trimmed⟩
            frame := ⟨_, _, _, _, _, rfl⟩
            orders := fun _ _ => rfl
            stored := stored, named := named, store := inv, lengths := lengths, table := table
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
    saved ps = saved x.packets ∧
    states.val = x.switch_states.val.set slot { s with next_origin_seq := last }

open AdaptiveProof.Publication (publishPlan requests)

/-- Selection happens after the queue update. The selected plan cannot
    silently disappear on a successful call, even if a channel is missing
    or the cursor is exhausted. -/
theorem published_selected {x y : Rust} {slot : Usize} {parent : event.Event} {plan : Option scalar.PfcFramePlan}
    {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    let selected := publishPlan s.queues.val plan
    let frame := frameOf x.image selected parent s.next_origin_seq
    Published x y slot.val parent suffix before out s frame ∧ frame.isSome = selected.isSome := by
  unfold scalar.switch.TransitionState.publish_switch_children at run
  obtain ⟨selected, pick, run⟩ := bound run
  have choice : publishPlan s.queues.val plan = selected := by
    cases plan with
    | none => exact ok.injEq.mp pick
    | some f =>
      simp only [AdaptiveProof.readVec (i := slot) (v := x.switch_states) read, bind_ok, lift,
        gt_iff_lt, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
        show (1#usize).val = 1 by rfl] at pick
      split at pick
      · rename_i multi
        obtain ⟨n, count, pick⟩ := bound pick
        have total := (PfcControl.pause_requests_refines _ _ _).1 n count
        have width : (core.convert.num.FromUsizeBool.from f.header.pause).val =
            f.header.pause.toNat := by cases f.header.pause <;> rfl
        simp only [total, AdaptiveProof.viewVec, core.convert.num.FromUsizeU8.from_val_eq,
          width] at pick
        simp only [publishPlan, Option.bind_some, multi, true_and, requests]
        split at pick <;> simp_all only [↓reduceIte, ok.injEq]
      · rename_i single
        rw [AdaptiveProof.Publication.single_queue (Nat.le_of_not_gt single)]
        exact ok.injEq.mp pick
  dsimp only
  rw [choice]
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
  cases selected with
  | none =>
    obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
    cases same publish
    exact ⟨⟨before, _, last, _, _, .nil .., emit, fun _ no => (by cases no), rfl, store, rfl, rfl, write _⟩, rfl⟩
  | some plan =>
    obtain ⟨⟨r', cursor, ps, mid⟩, deliver, publish⟩ := bound publish
    replace publish := passed publish
    rcases publish with ⟨_, rfl, publish⟩ | ⟨_, rfl, publish⟩
    swap
    · failed publish
    obtain ⟨⟨r', last', sent'⟩, emit, publish⟩ := bound publish
    cases same publish
    obtain ⟨frame, spoke, wrote, free, kept, table, lengths⟩ :=
      delivered (net := x.image) (by simp [alloc.vec.Vec.deref, Slice.from_val]) counted store deliver
    have spoke' : frameOf x.image (some plan) parent s.next_origin_seq =
        some (frame, pfcPacket plan frame.event.payload) := by
      simp only [frameOf, Option.bind_some, spoke, Option.map_some]
    rw [spoke']
    refine ⟨⟨mid, cursor, last, _, _, .cons wrote (.nil ..), emit, ?_, rfl, kept, table, lengths, write _⟩, rfl⟩
    intro f mem
    obtain rfl := Option.some.inj mem
    exact free

theorem published {x y : Rust} {slot : Usize} {parent : event.Event} {plan : Option scalar.PfcFramePlan}
    {suffix : scalar.pfc.egress.Suffix} {before out : alloc.vec.Vec event.Event} {s : image.SwitchState}
    (read : x.switch_states.val[slot.val]? = some s)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    Published x y slot.val parent suffix before out s
      (frameOf x.image (publishPlan s.queues.val plan) parent s.next_origin_seq) :=
  (published_selected read store run).1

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

/-- The run decodes the path `via` for each stored packet of the queue. -/
def Chosen (SPRAY : Bool) (via : HostArm.Paths) (x : Rust) (queue : List Nat) : Prop :=
  ∀ p ∈ queue, ∀ e, packets x p = some e → ∀ way, decodes SPRAY x e.descriptor = ok way → way = via e.descriptor.id

end DispatchProof.SwitchReady
