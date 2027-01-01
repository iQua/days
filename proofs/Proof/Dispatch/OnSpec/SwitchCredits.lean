import Proof.Dispatch.OnSpec.SwitchPfc

/-! # A switch port with credits

An arriving packet reserves its units at the monitor of its incoming link. The port serves the packet that its discipline
chooses if the credits of the outgoing link pay for it. The departure releases the units of the packet, and can send the
released credits back. A credit return at a port adds to its credits. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open HostArm (Paths flowOf)
open ControlFrame (returnOf result)

/-- The port has credits and no telemetry. -/
def Funded (HPCC : Bool) (kept : Kept) : Prop := onCredit kept = true ∧ HPCC = false

/-- **The monitors of a port move at one link.** `moves` relates the monitor of `incoming` before and after, and the monitors
    of all other links stay. -/
def Tracked (before after : alloc.vec.Vec image.CreditIngressState) (incoming : Option event.LinkId)
    (moves : Option image.CreditIngressState → Option image.CreditIngressState → Prop) : Prop :=
  ∃ now, moves (CreditProof.lookup before.slice incoming) now ∧ after.val = CreditProof.replaced before.slice incoming now

/-- **A packet of `size` bytes reserves its units**, if the link has a monitor. -/
def Reserves (size : U64) : Option image.CreditIngressState → Option image.CreditIngressState → Prop
  | none, none => True
  | some m, some m' => m' = { m with occupancy_units := m'.occupancy_units } ∧
      CreditProof.pool m' = (CreditProof.pool m).accept (CreditSpec.cost m.unit_bytes.val size.val)
  | _, _ => False

/-- **A packet releases its units**, and `plan` returns the credits that are then due. -/
def Releases (packet : image.PacketDescriptor) (plan : Option scalar.CreditReturnPlan) :
    Option image.CreditIngressState → Option image.CreditIngressState → Prop
  | none, none => plan = none
  | some m, some m' => m' = CreditProof.update m m'.occupancy_units m'.pending_return_units ∧ CreditProof.routes m packet plan ∧
      CreditSpec.cost m.unit_bytes.val packet.size_bytes.val ≤ m.occupancy_units.val ∧
      (CreditProof.pool m', CreditProof.amount plan) =
        (CreditProof.pool m).release m.coalesce_units.val (CreditSpec.cost m.unit_bytes.val packet.size_bytes.val)
  | _, _ => False

/-- **The credits of the outgoing link pay for a packet of `size` bytes.** A link without credits always sends. -/
def Pays (size : U64) : Option image.CreditEgressState → Option image.CreditEgressState → Prop
  | none, none => True
  | some c, some c' => CreditProof.grant c' = CreditProof.grant c ∧
      CreditSpec.charge (CreditProof.balance c) size.val = some (CreditProof.balance c')
  | _, _ => False

/-- **What a credited port does with a packet.** The queue policy decides as at a port without credits. A packet that stays
    reserves its units at the monitor of the link that it came over. -/
def CreditTakes (via : Paths) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q c time packet f v bytes arrived act, kept.queues = [q] ∧ creditOf q.pfc = some c ∧
    content a.payload.val a.target.val = some (time, packet) ∧ flowOf kept.net packet.flow = some f ∧
    kept.bytes = some v ∧ v.val[0]? = some bytes ∧ arrived.val = kept.arrived.val + 1 ∧
    (QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide waiting.length bytes.val (QueueRole.onEntry q.drop_mark packet)
      (QueueSpec.variate kept.net.seed.val a.target.val 0 a.payload.val) = some act ∧
    (∀ e ∈ res.children, e.kind = .txReady) ∧
    if QueueSpec.kept act = true then ∃ place after charged monitors, ∃ record : SideRecords,
      Placed kept.net q after waiting packet a.key.time_ns place ∧ charged.val = bytes.val + packet.size_bytes.val ∧
      Tracked c.ingresses monitors (enteredOver kept.net (via packet.id) a.target q.egress_link f packet.kind) (Reserves packet.size_bytes) ∧
      res.nextState.serviceQueue = input.serviceQueue.insertIdx place a.payload.val ∧
      (a.payload.val ∈ res.nextState.marked ↔ mark = true ∨ act = .mark) ∧
      res.nextState.privateState.rest =
        { kept with queues := [{ after with pfc := withCredit q.pfc { c with ingresses := monitors } }], arrived := arrived
                    bytes := some (v.set 0#usize charged), records := brought kept.records a.payload.val record.1
                    options := brought kept.options a.payload.val record.2 }
    else ∃ dropped, dropped.val = kept.dropped.val + 1 ∧ res.nextState.serviceQueue = input.serviceQueue ∧
      res.nextState.privateState.rest = { kept with arrived := arrived, dropped := dropped }

/-- **What a credited port sends.** The packet is the choice of the discipline, so no other packet passes one that the credits
    do not cover. The first child is the frame that returns the released credits, if they are due. -/
def CreditSends (via : Paths) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q c c' after i id time packet incoming plan seq own, kept.queues = [q] ∧ creditOf q.pfc = some c ∧
    Chosen q (fun _ => true) waiting id after ∧ input.serviceQueue[i]? = some id ∧ waiting[i]? = some (some (time, packet)) ∧
    Pays packet.size_bytes c.egress c'.egress ∧ cameOver kept.net (via packet.id) a.target packet = some incoming ∧
    Tracked c.ingresses c'.ingresses incoming (Releases packet plan) ∧
    res.children = ((returnOf kept.net plan a seq).toList.map fun f => f.1.wire) ++ own ∧ (∀ e ∈ own, e.payload = id) ∧
    res.nextState.committedService = [id] ∧ res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    res.nextState.privateState.rest =
      { leaving kept waiting i with queues := [{ after with pfc := withCredit q.pfc c' }] }

/-- **What a credit return does at a switch port.** The credits of the frame are added if they fit in the grant. An idle port
    wakes for the choice of its discipline, if the credits now cover it. -/
def Refunded (content : Nat → Nat → Option Content) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) :
    Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q c e e' time packet header next seq, kept.queues = [q] ∧ creditOf q.pfc = some c ∧ c.egress = some e ∧
    content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .CreditReturn header ∧
    q.egress_link = some header.controlled_link ∧ CreditProof.grant e' = CreditProof.grant e ∧
    CreditSpec.refund (CreditProof.grant e) header.controlled_link.val header.controlled_link.val e.available_credits.val
      header.credits.val = some e'.available_credits.val ∧
    next = (if input.committedService = [] ∧ input.privateState.wake = false
      then (afforded { c with egress := some e' } q.scheduler waiting).map tokenOf else none) ∧
    res.children = next.toList.map (fun id => (Host.wake { a with payload := id } seq).wire) ∧
    res.nextState.privateState.wake = (input.privateState.wake || next.isSome) ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.nextState.committedService = input.committedService ∧
    res.nextState.privateState.waiting = waiting ∧
    res.nextState.privateState.rest = { kept with queues := [{ q with pfc := withCredit q.pfc { c with egress := some e' } }] }

/-! ## The shipped operations -/

theorem units (bytes q n : U64)
    (run : (if bytes = 0#u64 then ok 0#u64 else core.num.U64.div_ceil bytes q) = ok n) : n.val = CreditSpec.cost q.val bytes.val := by
  by_cases zero : bytes = 0#u64
  · rw [ite_eq_left zero] at run
    cases same run
    subst zero
    simp [CreditSpec.cost, DaysExecutor.ceilDiv]
  · rcases Nat.eq_zero_or_pos q.val with none' | some'
    · exfalso
      have : q = 0#u64 := UScalar.eq_of_val_eq (by simpa using none')
      simp [zero, this, core.num.U64.div_ceil, UScalar.div_ceil] at run
    · obtain ⟨m, ran, value⟩ := CreditProof.egress_units ⟨0#u64, 0#u64, q⟩ bytes some'
      cases same (run.symm.trans ran)
      exact value

/-- The charge of a port is the one of the credit specification. -/
theorem pays_spec {e e' : Option image.CreditEgressState} {size : U64} (run : pays e size = some e') : Pays size e e' := by
  unfold pays at run
  cases e with
  | none => cases run; trivial
  | some c =>
    obtain ⟨n, cost, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨left, sub, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    have cost := of_result cost
    have value : n.val = CreditSpec.cost c.unit_bytes.val size.val := units _ _ _ cost
    have spec := U64.checked_sub_bv_spec c.available_credits n
    rw [sub] at spec
    have enough := (paid_iff cost).mp spec.1
    refine ⟨rfl, ?_⟩
    simp only [CreditSpec.charge, CreditProof.balance, spec.2.1, value]
    exact ite_eq_left enough

theorem releases_of {node : event.NodeId} {packet : image.PacketDescriptor} {w w' : Option image.CreditIngressState}
    {plan : Option scalar.CreditReturnPlan} (run : scalar.credit.release node w packet = ok (.Ok plan, w')) : Releases packet plan w w' := by
  cases w with
  | none => cases same run; rfl
  | some m =>
    unfold scalar.credit.release at run
    obtain ⟨n, cost, run⟩ := bound run
    have value : n.val = CreditSpec.cost m.unit_bytes.val packet.size_bytes.val := units _ _ _ cost
    have less := U64.checked_sub_bv_spec m.occupancy_units n
    have more := U64.checked_add_bv_spec m.pending_return_units n
    cases sub : U64.checked_sub m.occupancy_units n with
    | none =>
      simp only [lift, bind_ok, sub, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      failed run
    | some left =>
    cases add : U64.checked_add m.pending_return_units n with
    | none =>
      simp only [lift, bind_ok, sub, add, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      failed run
    | some total =>
    rw [sub] at less
    rw [add] at more
    simp only [lift, bind_ok, sub, add, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, ge_iff_le,
      UScalar.le_equiv, UScalar.eq_equiv, show (0#u64).val = 0 from rfl] at run
    have held := less.1
    have rest := less.2.1
    have sum := more.2.1
    split_ifs at run <;> cases same run <;> refine ⟨rfl, ?_, value ▸ held, ?_⟩
    all_goals simp only [CreditProof.routes, Option.mem_def, Option.some.injEq, forall_eq', and_self, reduceCtorEq, IsEmpty.forall_iff,
      implies_true, CreditSpec.Pool.release, CreditProof.pool, CreditProof.amount, Option.map_some, Option.map_none,
      show (0#u64).val = 0 from rfl, ← value, ← rest, ← sum]
    all_goals split_ifs <;> simp_all
    omega

/-- The release at a monitor is the one of the credit specification. -/
theorem returned_spec {monitors after : alloc.vec.Vec image.CreditIngressState} {node : event.NodeId} {incoming : Option event.LinkId}
    {packet : image.PacketDescriptor} {plan : Option scalar.CreditReturnPlan}
    (run : returned monitors node incoming packet = some (plan, after)) : Tracked monitors after incoming (Releases packet plan) := by
  unfold returned at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨back, look, _, write⟩ := CreditProof.monitor_refines monitors.slice incoming
  obtain ⟨⟨watch, back'⟩, look', run⟩ := bound run
  cases same (look.symm.trans look')
  obtain ⟨⟨r, watch'⟩, call, run⟩ := bound run
  cases r with
  | Err => cases same run
  | Ok plan' =>
    cases same run
    refine ⟨watch', ?_, write _⟩
    exact releases_of call

/-- The reservation at a monitor is the one of the credit specification. -/
theorem billed_spec {monitors after : alloc.vec.Vec image.CreditIngressState} {incoming : Option event.LinkId} {size : U64}
    (run : billed monitors incoming size = some after) : Tracked monitors after incoming (Reserves size) := by
  unfold billed at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨back, look, _, write⟩ := CreditProof.monitor_refines monitors.slice incoming
  obtain ⟨⟨watch, back'⟩, look', run⟩ := bound run
  cases same (look.symm.trans look')
  cases here : CreditProof.lookup monitors.slice incoming with
  | none =>
    simp only [here] at run
    cases same run
    exact ⟨none, by rw [here]; trivial, write _⟩
  | some m =>
    simp only [here] at run
    obtain ⟨n, cost, run⟩ := bound run
    obtain ⟨held, add, rfl⟩ := Option.map_eq_some_iff.mp (same run)
    refine ⟨some { m with occupancy_units := held }, ?_, write _⟩
    rw [here]
    refine ⟨rfl, ?_⟩
    simp only [CreditProof.pool, CreditSpec.Pool.accept, sum_of add, units _ _ _ cost]

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- A port has credits or pause frames, not both. -/
theorem uncontrolled {q : image.SwitchQueueState} {c : image.CreditQueueState} (which : creditOf q.pfc = some c) : pfcOf q.pfc = none :=
  credit_alone which

/-- **Each packet at a credited switch port is a step of the queue policy, of the discipline and of the credits.** -/
theorem credit_takes (port : OnSpec.Port a.key.time_ns.val input) (plain : Funded r.HPCC input.privateState.rest)
    (frame : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind ≠ .CreditReturn header)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CreditTakes (HostArm.pathsOf r.values.chosen) r.values.content a mark input res := by
  obtain ⟨credit, telemetry⟩ := plain
  obtain ⟨⟨q0, one⟩, clock, _, _⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have absent := call.absent
  have valid := call.valid
  rw [call.result]
  obtain rfl := call.read
  have one : p.rest.queues = [q0] := one
  obtain ⟨c, which⟩ : ∃ c, creditOf q0.pfc = some c := by
    simpa only [onCredit, one, Option.isSome_iff_exists] using credit
  obtain ⟨l, arrive, rfl⟩ := joining one (fun _ _ _ _ _ => uncontrolled which)
    (fun time packet came header kind => absurd kind (frame time packet came header)) call.does
  have plain (via) : queueing via p.rest = creditedArrival via p.rest := by
    unfold queueing; rw [show onCredit p.rest = true from credit]; rfl
  rw [plain] at arrive
  unfold creditedArrival at arrive
  rw [one] at arrive
  split at arrive
  rotate_left
  · cases arrive
  rename_i q1 v time packet eq bytes came
  obtain rfl := List.singleton_inj.mp eq
  split at arrive
  rotate_left
  · cases arrive
  rename_i c1 held arrived f which' first count known
  obtain rfl : c1 = c := Option.some.inj (which'.symm.trans which)
  split at arrive
  · cases arrive
  rename_i act decided
  refine ⟨q0, c1, time, packet, f, v, held, arrived, act, one, which, came, known, bytes, first, sum_of count, decided, ?_⟩
  split at arrive
  · rename_i kept
    rw [ite_eq_left kept]
    split at arrive
    rotate_left
    · cases arrive
    rename_i place after charged monitors joins charge billed
    obtain rfl := Option.some.inj arrive
    refine ⟨?_, place, after, charged, monitors, r.values.carried a.payload.val a.target.val, placed one clock.valid joins,
      sum_of charge, billed_spec billed, rfl, ?_, rfl⟩
    · intro e mem
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨y, _, eq⟩ := List.mem_map.mp inside
      subst eq; rfl
    · exact (marks_of (marked := decide (act = .mark)) absent valid rfl rfl call.mem).trans (by rw [decide_eq_true_eq])
  · rename_i dropped
    rw [ite_eq_right dropped]
    obtain ⟨dropped, count, rfl⟩ := Option.map_eq_some_iff.mp arrive
    exact ⟨fun _ mem => (by cases mem), dropped, sum_of count, rfl, by simp only [← one]; rfl⟩

/-- **Each credit return at a switch port is a refund of the credit specification.** -/
theorem refunded (port : OnSpec.Port a.key.time_ns.val input)
    {time : Option Nat} {packet : image.PacketDescriptor} {header : image.CreditReturnHeader}
    (came : r.values.content a.payload.val a.target.val = some (time, packet)) (kind : packet.kind = .CreditReturn header)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Refunded r.values.content a input res := by
  obtain ⟨⟨q0, one⟩, _, _, _, words, single⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have does := call.does
  rw [call.result]
  obtain rfl := call.read
  have one : p.rest.queues = [q0] := one
  change (match (r.values.content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses r.values.content .switch _ a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays r.values.content .switch _ a seq
    | _ => (queueing _ p.rest p.wake busy.isEmpty p.waiting (r.values.content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (r.values.carried a.payload.val a.target.val))) = some l at does
  simp only [came, Option.map_some, kind, repays, one] at does
  obtain ⟨c', paid, rfl⟩ := Option.map_eq_some_iff.mp does
  unfold repay at paid
  split at paid
  rotate_left
  · cases paid
  rename_i egress
  obtain ⟨c, which, paid⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨e, has, paid⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨e', refund, rfl⟩ := Option.map_eq_some_iff.mp paid
  obtain ⟨grants, spec⟩ := repaid_spec refund
  refine ⟨q0, c, e, e', time, packet, header, _, seq, one, which, has, came, kind, egress, grants, spec, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · change List.map _ ((Option.toList _).map _) = _
    rw [List.map_map]; rfl
  · change p.layout = none at single
    simp only [landed, Landing.firstWake, single, Option.isNone_none, Bool.true_or, ite_true]
    rfl

/-- What a packet pays and returns at a credited port. -/
theorem credits_spec {via : Paths} {kept : Kept} {waiting : List Seen} {i : Nat} {q : image.SwitchQueueState}
    {plan : Option scalar.CreditReturnPlan} {c' : image.CreditQueueState} (one : kept.queues = [q])
    (run : credits via kept waiting i a = some (plan, c')) :
    ∃ c time packet incoming, creditOf q.pfc = some c ∧ waiting[i]? = some (some (time, packet)) ∧ Pays packet.size_bytes c.egress c'.egress ∧
      cameOver kept.net (via packet.id) a.target packet = some incoming ∧ Tracked c.ingresses c'.ingresses incoming (Releases packet plan) := by
  unfold credits at run
  rw [one] at run
  obtain ⟨c, which, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨s, d⟩, here, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨egress, paid, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨incoming, over, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨plan', after⟩, freed, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact ⟨c, s, d, incoming, which, Option.join_eq_some_iff.mp here, pays_spec paid, over, returned_spec freed⟩

/-- The packet that a credited port picks is the choice of its discipline, and the start pays for it. -/
theorem chosen_paid {via : Paths} {kept : Kept} {queue : List Nat} {waiting : List Seen} {i payload : Nat}
    {q : image.SwitchQueueState} {c c' : image.CreditQueueState} {plan : Option scalar.CreditReturnPlan} (one : kept.queues = [q])
    (credit : onCredit kept = true) (which : creditOf q.pfc = some c)
    (picks : (disciplined via).pick kept queue waiting = some i) (at' : queue[i]? = some payload)
    (run : credits via kept waiting i a = some (plan, c')) :
    ∃ after, Chosen q (fun _ => true) waiting payload after ∧
      (disciplined via).start kept waiting i a = { leaving kept waiting i with queues := [{ after with pfc := withCredit q.pfc c' }] } := by
  change ∃ after, _ ∧ (switched _).start kept waiting i a = _
  have open' : unpaused kept = fun _ => true := by
    funext d
    simp only [unpaused, one, uncontrolled which]; rfl
  have low : SwitchArm.headers kept = 0 := by simp only [SwitchArm.headers, one, high_paid which, List.length_nil]
  simp only [disciplined, low, ne_eq, not_true_eq_false, ite_false, one] at picks
  rw [switched, (Policy.by_yes credit).2.1]
  cases head : servesHead q with
  | true =>
    simp only [head, ite_true] at picks
    obtain ⟨this, _⟩ := Option.filter_eq_some_iff.mp picks
    obtain ⟨x, found, place⟩ := Option.map_eq_some_iff.mp this
    obtain rfl := named_at at' place.symm
    have start : bare.start kept waiting i a = leaving kept waiting i := by
      have front : byHead kept = true := by simp only [byHead, one, head]
      simp only [bare, front, ite_true, heads]
    refine ⟨q, open' ▸ chosen_head one head found, ?_⟩
    simp only [SwitchReady.credited, start, run, show (leaving kept waiting i).queues = [q] from one]
  | false =>
    simp only [head, Bool.false_eq_true, ite_false] at picks
    have other : byHead kept = false := by simp only [byHead, one, head]
    rw [switched, (Policy.by_yes credit).1] at picks
    obtain ⟨picks, _⟩ := Option.filter_eq_some_iff.mp picks
    simp only [bare, other, Bool.false_eq_true, ite_false, rounds] at picks
    obtain ⟨service, turns, place⟩ := Option.map_eq_some_iff.mp picks
    obtain rfl := named_at at' place.symm
    refine ⟨{ q with scheduler := installed q.scheduler service.after }, ?_, ?_⟩
    · have found := turns
      simp only [turn, one] at found
      cases round : roundOf q.scheduler with
      | none => rw [round] at found; cases found
      | some state =>
        simp only [round] at found
        split at found
        · rename_i served spec
          subst found
          exact chosen_round head round (by simpa using spec)
        · cases found
    · have start : bare.start kept waiting i a =
          { leaving kept waiting i with queues := [{ q with scheduler := installed q.scheduler service.after }] } := by
        simp only [bare, other, Bool.false_eq_true, ite_false, rounds, one, turns]
      simp only [SwitchReady.credited, start, run]

/-- **Each packet that a credited switch port sends is the choice of its discipline, and its credits are paid**, or no packet
    may leave and nothing changes. -/
theorem credit_sends (port : OnSpec.Port a.key.time_ns.val input) (plain : Funded r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CreditSends (HostArm.pathsOf r.values.chosen) a input res ∨
      SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨credit, telemetry⟩ := plain
  obtain ⟨q0, one⟩ := port.single
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one port.layout).mp call
  have single : p.layout = none := port.layout
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready fun q id after one choice => picks_chosen one choice none', by simp [idleFrame, Private.spend, single, spent]⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have one : p.rest.queues = [q0] := one
  have credit : onCredit p.rest = true := credit
  have settled := leaves.handed.2.2
  rw [leaves.parent] at settled
  have settled : (credits (HostArm.pathsOf r.values.chosen) p.rest p.waiting i a).isSome = true := by
    change (switched _).owes _ _ _ _ at settled
    rw [switched, Policy.owes_yes credit] at settled
    exact settled
  obtain ⟨⟨plan, c'⟩, run⟩ := Option.isSome_iff_exists.mp settled
  obtain ⟨c, time, packet, incoming, which, here, paid, over, released⟩ := credits_spec one run
  obtain ⟨after, chosen, start⟩ := chosen_paid one credit which picks leaves.at' run
  have sends : (switched (HostArm.pathsOf r.values.chosen)).sends p.rest p.waiting i a seq = returnOf p.rest.net plan a seq := by
    rw [switched, (Policy.by_yes credit).2.2]
    simp only [SwitchReady.credited, run, Option.bind_some]
  refine .inl ⟨q0, c, c', after, i, s.payload.val, time, packet, incoming, plan, seq, (servicePair s d arr next).map Recorded.wire,
    one, which, chosen, leaves.at', here, paid, over, released, ?_, ?_, by simp only [serveFrame, Private.engage, single], rfl, ?_⟩
  · change List.map _ ((Option.map _ ((switched _).sends p.rest p.waiting i a seq)).toList ++ _) = _
    rw [sends, List.map_append]
    congr 1
    cases returnOf p.rest.net plan a seq <;> rfl
  · intro e mem
    simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  · change (counting r.HPCC (disciplined _)).start p.rest p.waiting i a = _
    simp only [counting, telemetry, Bool.false_eq_true, ite_false]
    exact start

end DispatchProof.OnSpec
