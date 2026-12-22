import Proof.Dispatch.SwitchWeighed
import Proof.Dispatch.SwitchRepaid

/-! # The decision about an arrival at a port with credits

The policy of the queue decides first. A packet that stays joins the queue, and the monitor of
the incoming link counts its units. `Lent` says what one successful call of `admit_credit`
does to the state, and `claimed` what the wake-up by the discipline's choice does. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open ControlFrame (result)

/-! ## The monitor and the wake-up -/

/-- **The monitors after a packet of `size` bytes came over the link `incoming`.** A link
    without a monitor counts nothing. `none` if the counter is full. -/
def billed (monitors : alloc.vec.Vec image.CreditIngressState) (incoming : Option event.LinkId) (size : U64) :
    Option (alloc.vec.Vec image.CreditIngressState) :=
  (result do
    let (ports, back) ← lift (alloc.vec.Vec.deref_mut monitors)
    let (watch, write) ← scalar.credit.monitor ports incoming
    match watch with
    | none => ok (some (back (write none)))
    | some m => do
      let units ← m.packet_units size
      ok ((U64.checked_add m.occupancy_units units).map fun held =>
        back (write (some { m with occupancy_units := held })))).join

/-- **How an idle port wakes for a packet that joined it.** With other packets in the queue,
    the discipline chooses. The only packet needs credits for all of its bytes. -/
def called (egress : Option image.CreditEgressState) (size : U64) (sole : Bool) : scalar.credit.Wake :=
  match egress with
  | none => .Direct
  | some credit =>
    if sole = false then .Select
    else if size.val ≤ credit.available_credits.val * credit.unit_bytes.val then .Direct else .None

/-- The port asks for service at once. -/
def direct : scalar.credit.Wake → Bool
  | .Direct => true
  | _ => false

theorem woken {r r' : Slice image.CreditIngressState} {egress : Option image.CreditEgressState} {size : U64}
    {attached pending pending' sole : Bool} {busy : Option event.PayloadId} {wake : scalar.credit.Wake}
    (run : (if attached = true then
        let b := core.option.Option.is_some busy
        if b = true then ok (r, pending, scalar.credit.Wake.None)
        else if pending = true then ok (r, pending, scalar.credit.Wake.None)
        else match egress with
          | none => ok (r, true, scalar.credit.Wake.Direct)
          | some credit =>
            if sole = true then do
              let i ← image.CreditEgressState.packet_units credit size
              if credit.available_credits < i then ok (r, pending, scalar.credit.Wake.None)
              else ok (r, true, scalar.credit.Wake.Direct)
            else ok (r, pending, scalar.credit.Wake.Select)
      else ok (r, pending, scalar.credit.Wake.None)) = ok (r', pending', wake)) :
    r' = r ∧ wake = (if (attached && busy.isNone && !pending) = true then called egress size sole else .None) ∧
      pending' = (pending || direct wake) := by
  cases attached with
  | false => cases same run; simp [direct]
  | true =>
  cases busy with
  | some _ => cases same run; simp [direct]
  | none =>
  cases pending with
  | true => cases same run; simp [direct]
  | false =>
  cases egress with
  | none => cases same run; simp [direct, called]
  | some credit =>
  cases sole with
  | false => cases same run; simp [direct, called]
  | true =>
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false] at run
  obtain ⟨units, value, run⟩ := bound run
  have pays := paid_iff value
  simp only [UScalar.lt_equiv] at run
  split at run <;> rename_i short <;> cases same run
  · have : ¬size.val ≤ credit.available_credits.val * credit.unit_bytes.val := fun h => by
      have := pays.mpr h; omega
    simp [direct, called, this]
  · have : size.val ≤ credit.available_credits.val * credit.unit_bytes.val := pays.mp (by omega)
    simp [direct, called, this]

/-- **The shipped arrival at a port with credits.** -/
theorem admitted_credits {e : event.Event} {packet : image.PacketDescriptor} {action : scalar.QueueAdmissionAction}
    {incoming : Option event.LinkId} {ports ports' : Slice image.CreditIngressState} {egress : Option image.CreditEgressState}
    {attached pending pending' sole : Bool} {busy : Option event.PayloadId} {drops drops' depth total : U64}
    {ad : scalar.credit.Admission} {monitors : alloc.vec.Vec image.CreditIngressState} {back}
    (open' : lift (alloc.vec.Vec.deref_mut monitors) = ok (ports, back))
    (run : scalar.credit.arrive e packet action incoming ports egress attached busy pending drops depth sole =
      ok (.Ok ad, ports', pending', drops', total)) :
    match (generalizing := false) action with
    | .Drop => ad = ⟨false, false, .None⟩ ∧ back ports' = monitors ∧ pending' = pending ∧ total = depth ∧
        U64.checked_add drops 1#u64 = some drops'
    | _ => ad.kept = true ∧ ad.mark = QueueRole.isMark action ∧ drops' = drops ∧
      U64.checked_add depth packet.size_bytes = some total ∧
      billed monitors incoming packet.size_bytes = some (back ports') ∧
      ad.wake = (if (attached && busy.isNone && !pending) = true then called egress packet.size_bytes sole else .None) ∧
      pending' = (pending || direct ad.wake) := by
  unfold scalar.credit.arrive at run
  cases action with
  | Drop =>
    simp only [lift, bind_ok] at run
    cases more : U64.checked_add drops 1#u64 with
    | none => rw [more] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
    | some total =>
    rw [more] at run
    obtain ⟨_, yes, run⟩ := bound run
    cases same yes
    kept run
    cases same run
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    cases same open'
    exact alloc.vec.Vec.ext _ _ rfl
  | Enqueue | Mark =>
    obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
    dsimp only at run
    cases watch with
    | none =>
      obtain ⟨⟨r1, p1, w1⟩, wake, run⟩ := bound run
      obtain ⟨rfl, wakes, pends⟩ := woken (by exact wake)
      simp only [lift, bind_ok] at run
      cases charge : U64.checked_add depth packet.size_bytes with
      | none => rw [charge] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some sum =>
      rw [charge] at run
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      cases same run
      refine ⟨rfl, rfl, rfl, rfl, ?_, wakes, pends⟩
      simp only [billed, open', bind_ok, uncurry, look, ControlFrame.result_ok, Option.join_some]
    | some m =>
      obtain ⟨units, value, run⟩ := bound run
      simp only [lift, bind_ok] at run
      cases count : U64.checked_add m.occupancy_units units with
      | none => rw [count] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some held =>
      rw [count] at run
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      obtain ⟨⟨r1, p1, w1⟩, wake, run⟩ := bound run
      obtain ⟨rfl, wakes, pends⟩ := woken (by exact wake)
      cases charge : U64.checked_add depth packet.size_bytes with
      | none => rw [charge] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
      | some sum =>
      rw [charge] at run
      obtain ⟨_, yes, run⟩ := bound run
      cases same yes
      kept run
      cases same run
      refine ⟨rfl, rfl, rfl, rfl, ?_, wakes, pends⟩
      simp only [billed, open', bind_ok, uncurry, look, value, count, Option.map_some, ControlFrame.result_ok,
        Option.join_some]

/-- The monitors keep their links and channels. -/
theorem billed_keeps {monitors after : alloc.vec.Vec image.CreditIngressState} {incoming : Option event.LinkId}
    {size : U64} (run : billed monitors incoming size = some after) :
    ∀ m' ∈ after.val, ∃ m ∈ monitors.val, Kin m m' := by
  unfold billed at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨write', look', _, put⟩ := CreditProof.monitor_refines (monitors.slice) incoming
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (look.symm.trans look'))
  have inside : ∀ m, CreditProof.lookup monitors.slice incoming = some m → m ∈ monitors.val := fun m is =>
    (CreditProof.lookup_link is).1
  have keeps : ∀ value, (∀ m', value = some m' → ∃ m ∈ monitors.val, Kin m m') →
      ∀ m' ∈ (write value).val, ∃ m ∈ monitors.val, Kin m m' := by
    intro value new m' mem
    rw [put] at mem
    unfold CreditProof.replaced at mem
    split at mem
    · rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact ⟨m', old, rfl, rfl⟩
      · exact new _ rfl
    · exact ⟨m', mem, rfl, rfl⟩
  cases found : CreditProof.lookup monitors.slice incoming with
  | none =>
    rw [found] at run
    cases same run
    exact keeps none fun _ no => (by cases no)
  | some m =>
    rw [found] at run
    obtain ⟨units, _, run⟩ := bound run
    obtain ⟨held, _, eq⟩ := Option.map_eq_some_iff.mp (same run)
    subst eq
    exact keeps _ fun m' is => by cases is; exact ⟨m, inside m found, rfl, rfl⟩

/-! ## The wake-up by the discipline's choice -/

theorem credit_shown (q : image.SwitchQueueState) : image.SwitchQueueState.credit_state q = ok (creditOf q.pfc) := by
  unfold image.SwitchQueueState.credit_state image.SwitchLinkControl.credit_in
  rcases q.pfc with _ | (_ | _ | _ | _ | _) <;> rfl

/-- **An idle port wakes for the packet that its discipline picks**, if the credits pay for it. -/
theorem claimed {x y : Rust} {node : image.NodeDescriptor} {a : event.Event} {slot zero : Usize}
    {before out : alloc.vec.Vec event.Event} {s : image.SwitchState} {q : image.SwitchQueueState}
    {c : image.CreditQueueState} (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    (first : zero.val = 0) (which : creditOf q.pfc = some c) (idle : q.in_service = none)
    (free : q.tx_ready_pending = false) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (run : scalar.switch.TransitionState.switch_credit_claim_and_emit x node a slot zero before = ok (.Ok (), y, out)) :
    ∃ next last states s', next.map (·.val) = afforded c q.scheduler (seenOf x q.queue.contents) ∧
      scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq before = ok (.Ok (), last, out) ∧
      y = { x with switch_states := states } ∧ states.val = x.switch_states.val.set slot.val s' ∧
      s' = { s with queues := s'.queues, next_origin_seq := last } ∧
      s'.queues.val = [{ q with tx_ready_pending := next.isSome }] := by
  unfold scalar.switch.TransitionState.switch_credit_claim_and_emit at run
  obtain ⟨s1, look, run⟩ := bound run
  obtain rfl : s = s1 := Option.some.inj (read.symm.trans (looked look))
  obtain ⟨q1, look, run⟩ := bound run
  have look := looked look
  rw [lone, first] at look
  obtain rfl : q = q1 := Option.some.inj look
  simp only [idle, free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨o, lend, run⟩ := bound run
  have grants : o = some c := by
    rw [credit_shown, which] at lend
    exact (same lend).symm
  subst grants
  dsimp only at run
  obtain ⟨r, choose, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨next, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have chosen := paid choose store named
  obtain ⟨⟨s2, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain rfl : s = s2 := Option.some.inj (read.symm.trans atState)
  obtain ⟨⟨q2, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  rw [lone, first] at atQueue
  obtain rfl : q = q2 := Option.some.inj atQueue
  obtain ⟨⟨token, b⟩, claim, run⟩ := bound run
  have claims : token = next ∧ b = next.isSome := by
    simp only [idle, free, scalar.credit.claim, core.option.Option.is_some, core.option.Option.is_none,
      Option.isSome_none, Bool.false_eq_true, ite_false] at claim
    cases next <;> simp at claim <;> exact ⟨claim.1.symm, claim.2⟩
  obtain ⟨rfl, rfl⟩ := claims
  obtain ⟨⟨r4, last, out'⟩, sends, run⟩ := bound run
  have run := same run
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  exact ⟨_, last, _, _, chosen, sends, rfl, writeState _, rfl, by simp [writeQueue, lone, first]⟩

/-! ## The decision -/

/-- A packet that joins the queue, as WFQ and the other disciplines rank it. -/
theorem join_ranks {x : Rust} {node : image.NodeDescriptor} {q q' : image.SwitchQueueState}
    {packet : image.PacketDescriptor} {place : scalar.queue.Place} {now rate : U64}
    (run : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate)))
    (join : scalar.switch.join q place packet now rate node.id = ok (.Ok (), q')) :
    ∃ queue, queue.contents = QueueRole.placed place q.queue.contents packet.id ∧
      scalar.switch.rank { q with queue := queue } packet now rate node.id = ok (.Ok (), q') := by
  have plain : (∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq) → ∀ queue,
      scalar.switch.rank { q with queue := queue } packet now rate node.id = ok (.Ok (), { q with queue := queue }) := by
    intro no queue
    unfold scalar.switch.rank
    cases kind : q.scheduler with
    | WeightedFairQueue wfq => exact absurd kind (no wfq)
    | _ => simp only [kind]
  have ranked : ∀ wfq, q.scheduler = .WeightedFairQueue wfq → place = .Ranked := by
    intro wfq kind
    unfold scalar.switch.TransitionState.arrival_place at run
    simp only [kind] at run
    split at run
    · cases same run
    · obtain ⟨r, _, run⟩ := bound run
      replace run := passed run
      rcases run with ⟨l, rfl, run⟩ | ⟨_, rfl, run⟩
      · cases same run; rfl
      · failed run
  unfold scalar.switch.join at join
  cases place with
  | Tail =>
    obtain ⟨w, append, join⟩ := bound join
    cases same join
    cases same append
    exact ⟨_, rfl, plain (fun wfq kind => by cases ranked wfq kind) _⟩
  | At i =>
    obtain ⟨w, put, join⟩ := bound join
    cases same join
    refine ⟨w, ?_, plain (fun wfq kind => by cases ranked wfq kind) _⟩
    simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.put,
      alloc.collections.vec_deque.VecDeque.insert] at put
    split at put
    · cases same put; rfl
    · simp at put
  | Ranked =>
    obtain ⟨⟨r, q1⟩, ranks, join⟩ := bound join
    replace join := passed join
    rcases join with ⟨_, rfl, join⟩ | ⟨_, rfl, join⟩
    · cases same join; exact ⟨q.queue, rfl, ranks⟩
    · failed join

/-- **What `admit_credit` does.** Queue `q` with the credits `c` becomes `j` with `c'`. The
    packet has the flow `f`. -/
structure Lent (via : Option spray.DecodedPath) (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event) (packet : image.PacketDescriptor)
    (slot : Nat) (s s' : image.SwitchState) (q j : image.SwitchQueueState) (c c' : image.CreditQueueState)
    (f : image.FlowDescriptor) (act : QueueSpec.Action) (ad : scalar.credit.Admission) (place : scalar.queue.Place)
    (rate b b' count : U64) (v v' : alloc.vec.Vec U64) (pending : Bool) : Prop where
  flow : HostArm.flowOf x.image packet.flow = some f
  placed : scalar.switch.TransitionState.arrival_place x node q packet.flow = ok (.Ok (place, rate))
  bytes : x.switch_queue_bytes.val[slot]? = some v
  byte : v.val[0]? = some b
  bytes' : y.switch_queue_bytes.val = x.switch_queue_bytes.val.set slot v'
  byte' : v'.val = v.val.set 0 b'
  states : y.switch_states.val = x.switch_states.val.set slot s'
  frame : ∃ states bytes, y = { x with switch_states := states, switch_queue_bytes := bytes }
  queues : s'.queues.val = [{ j with pfc := withCredit q.pfc c', tx_ready_pending := pending }]
  counted : U64.checked_add s.arrived_packets 1#u64 = some s'.arrived_packets
  state : ∃ queues arrived dropped, s' =
    { s with queues := queues, arrived_packets := arrived, dropped_packets := dropped }
  size : count.val = q.queue.contents.length
  short : q.queue.contents.length ≤ Usize.max
  credits : c'.egress = c.egress
  decision : QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent 0#u64 = some act
  kept : ad.kept = QueueSpec.kept act
  mark : ad.mark = decide (act = .mark)
  arrived : if QueueSpec.kept act = true then
      U64.checked_add b packet.size_bytes = some b' ∧ s'.dropped_packets = s.dropped_packets ∧
        billed c.ingresses (enteredOver x.image via node.id q.egress_link f packet.kind) packet.size_bytes = some c'.ingresses ∧
        ad.wake = (if (q.egress_link.isSome && q.in_service.isNone && !q.tx_ready_pending) = true
          then called c.egress packet.size_bytes (decide (j.queue.contents.length = 1)) else .None) ∧
        pending = (q.tx_ready_pending || direct ad.wake) ∧
        ∃ queue, queue.contents = QueueRole.placed place q.queue.contents packet.id ∧
          scalar.switch.rank { q with queue := queue } packet parent.key.time_ns rate node.id = ok (.Ok (), j)
    else b' = b ∧ U64.checked_add s.dropped_packets 1#u64 = some s'.dropped_packets ∧ ad.wake = .None ∧
      pending = q.tx_ready_pending ∧ j = q ∧ c' = c

theorem lent_at {HPCC SPRAY : Bool} {via : Option spray.DecodedPath} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {slot zero : Usize} {s : image.SwitchState} {q : image.SwitchQueueState}
    {c : image.CreditQueueState} {action : scalar.QueueAdmissionAction} {ad : scalar.credit.Admission}
    (read : x.switch_states.val[slot.val]? = some s)
    (lone : s.queues.val = [q]) (first : zero.val = 0) (which : creditOf q.pfc = some c) (known : Telemetric HPCC q.pfc)
    (adm : QueueRole.Admitted q.drop_mark)
    (ways : ∀ v, HostArm.decodes SPRAY x packet = ok v → v = via)
    (run : scalar.switch.TransitionState.admit_credit HPCC SPRAY x node parent packet slot zero = ok (.Ok (action, ad), y)) :
    ∃ s' j c' f act place rate b b' count v v' pending,
      Lent via x y node parent packet slot.val s s' q j c c' f act ad place rate b b' count v v' pending := by
  unfold scalar.switch.TransitionState.admit_credit at run
  obtain ⟨s0, readState, run⟩ := bound run
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readState))
  obtain ⟨q0, readQueue, run⟩ := bound run
  have at0 := looked readQueue
  rw [lone, first] at at0
  obtain rfl : q = q0 := Option.some.inj at0
  obtain ⟨v, lookBytes, run⟩ := bound run
  have atV := DispatchProof.Route.slice_at lookBytes
  obtain ⟨b, lookByte, run⟩ := bound run
  have atB := looked lookByte
  rw [first] at atB
  obtain ⟨r, placeRun, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨place, rate⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨r, flowRun, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨flow, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨r, enter, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨incoming, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨_, taken', came⟩ := entered enter
  obtain rfl := ways _ taken'
  obtain ⟨⟨s1, putState⟩, readState, run⟩ := bound run
  obtain ⟨atState, writeState⟩ := taken readState
  obtain rfl : s = s1 := Option.some.inj (read.symm.trans atState)
  obtain ⟨_, more, run⟩ := bound run
  cases same more
  obtain ⟨r, count', run⟩ := bound run
  cases counted : U64.checked_add s.arrived_packets 1#u64 with
  | none => rw [counted] at count'; cases same count'; stopped run
  | some arrived =>
  rw [counted] at count'
  cases same count'
  kept run
  obtain ⟨⟨q1, putQueue⟩, readQueue, run⟩ := bound run
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  rw [lone, first] at atQueue
  obtain rfl : q = q1 := Option.some.inj atQueue
  have queue1 : ∀ qn, (putQueue qn).val = [qn] := fun qn => by simp [writeQueue, lone, first]
  obtain ⟨count, waits, run⟩ := bound run
  obtain ⟨short, size⟩ := counts waits
  obtain ⟨id, cast, run⟩ := bound run
  have id0 : id = 0#u64 := by
    cases same cast
    exact UScalar.eq_of_val_eq (by simp [first])
  subst id0
  obtain ⟨r, decide', run⟩ := bound run
  rw [QueueRole.decide_spec _ adm] at decide'
  cases same decide'
  cases spec : QueueRole.decision q.drop_mark q.queue_capacity_packets count b packet x.image.seed parent 0#u64 with
  | none => rw [spec] at run; stopped run
  | some act =>
  rw [spec] at run
  kept run
  cases act with
  | drop =>
    simp only [QueueProof.answer] at run
    obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
    obtain ⟨rfl, back'⟩ := credit_lent known which lend
    obtain ⟨⟨ports, putPorts⟩, open', run⟩ := bound run
    obtain ⟨⟨v1, putBytes⟩, readBytes, run⟩ := bound run
    obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
    obtain rfl : v = v1 := Option.some.inj (atV.symm.trans atBytes)
    obtain ⟨⟨b1, putByte⟩, readByte, run⟩ := bound run
    obtain ⟨atByte, writeByte⟩ := taken readByte
    obtain rfl : b = b1 := by rw [first] at atByte; exact Option.some.inj (atB.symm.trans atByte)
    obtain ⟨⟨r, ports', pending, drops, total⟩, arrive, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨ad', rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    have A := admitted_credits open' arrive
    obtain ⟨rfl, same', kept', free, more⟩ := A
    obtain rfl := kept'.symm
    obtain rfl := free.symm
    cases same run
    exact ⟨_, q, c, flow, .drop, place, rate, b, b, count, v, putByte b, _,
      { flow := HostArm.flow_found flowRun, placed := placeRun, bytes := atV, byte := atB
        bytes' := writeBytes _, byte' := by rw [writeByte, first], states := writeState _
        frame := ⟨_, _, rfl⟩
        queues := by rw [queue1, same', back']
        counted := counted, state := ⟨_, _, _, rfl⟩, size := size, short := short, credits := rfl
        decision := spec, kept := rfl, mark := rfl
        arrived := by rw [ite_eq_right (by simp [QueueSpec.kept])]; exact ⟨rfl, more, rfl, rfl, rfl, rfl⟩ }⟩
  | enqueue | mark =>
    simp only [QueueProof.answer] at run
    obtain ⟨⟨r, j⟩, join, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    obtain ⟨queue, contents, ranks⟩ := join_ranks placeRun join
    obtain ⟨scheduler, queue', shape⟩ := rank_rest ranks
    have controlJ : j.pfc = q.pfc := by rw [shape]
    have restJ : j.egress_link = q.egress_link ∧ j.in_service = q.in_service ∧ j.tx_ready_pending = q.tx_ready_pending := by
      rw [shape]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨i2, waits2, run⟩ := bound run
    obtain ⟨_, size2⟩ := counts waits2
    obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
    rw [controlJ] at lend
    obtain ⟨rfl, back'⟩ := credit_lent known which lend
    obtain ⟨⟨ports, putPorts⟩, open', run⟩ := bound run
    obtain ⟨⟨v1, putBytes⟩, readBytes, run⟩ := bound run
    obtain ⟨atBytes, writeBytes⟩ := slice_taken readBytes
    obtain rfl : v = v1 := Option.some.inj (atV.symm.trans atBytes)
    obtain ⟨⟨b1, putByte⟩, readByte, run⟩ := bound run
    obtain ⟨atByte, writeByte⟩ := taken readByte
    obtain rfl : b = b1 := by rw [first] at atByte; exact Option.some.inj (atB.symm.trans atByte)
    obtain ⟨⟨r, ports', pending, drops, total⟩, arrive, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨ad', rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    have A := admitted_credits open' arrive
    obtain ⟨keeps, bit, drops', charge, bill, wake, pends⟩ := A
    rw [restJ.1, restJ.2.1, restJ.2.2] at wake
    rw [restJ.2.2] at pends
    rw [← came] at bill
    have one : (decide (i2 = 1#u64)) = decide (j.queue.contents.length = 1) := by
      rw [← size2]
      exact decide_eq_decide.mpr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    rw [one] at wake
    cases same run
    exact ⟨_, j, { c with ingresses := putPorts ports' }, flow, _, place, rate, b, total, count, v, putByte total, pending,
      { flow := HostArm.flow_found flowRun, placed := placeRun, bytes := atV, byte := atB
        bytes' := writeBytes _, byte' := by rw [writeByte, first], states := writeState _
        frame := ⟨_, _, rfl⟩
        queues := by rw [queue1, back']
        counted := counted, state := ⟨_, _, _, rfl⟩, size := size, short := short, credits := rfl
        decision := spec, kept := keeps, mark := bit
        arrived := by
          rw [ite_eq_left (by simp [QueueSpec.kept])]
          exact ⟨charge, drops', bill, wake, pends, queue, contents, ranks⟩ }⟩

end DispatchProof.SwitchArrive
