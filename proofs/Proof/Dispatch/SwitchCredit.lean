import Proof.Dispatch.SwitchPauseRound
import Proof.Dispatch.Ingress
import Proof.Credit.Monitor

/-! # What `switch_tx_ready` does at a credited port

The discipline picks a packet as at a port without credits. The packet leaves if
the credits of the link out pay for it. The start then takes the packet out of
the monitor of its incoming link, and may send the freed credits back. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf Paths decodes kindOf)
open ControlFrame (result nodes sentOver arrivalOf returnOf creditPacket)

/-! ## The credits -/

/-- **What is left of the credits after a packet of `size` bytes.** `none` if they do not
    pay for it. A link without credits always sends. -/
def pays (egress : Option image.CreditEgressState) (size : U64) : Option (Option image.CreditEgressState) :=
  match egress with
  | none => some none
  | some credit => do
    let units ← result (credit.packet_units size)
    let left ← U64.checked_sub credit.available_credits units
    return some { credit with available_credits := left }

/-- **The monitors after a packet left**, and the credits to return: the shipped release
    at the monitor of the incoming link. `none` if the monitor does not hold the packet. -/
def returned (monitors : alloc.vec.Vec image.CreditIngressState) (node : event.NodeId)
    (incoming : Option event.LinkId) (packet : image.PacketDescriptor) :
    Option (Option scalar.CreditReturnPlan × alloc.vec.Vec image.CreditIngressState) :=
  (result do
    let (ports, back) ← lift (alloc.vec.Vec.deref_mut monitors)
    let (watch, write) ← scalar.credit.monitor ports incoming
    let (r, watch') ← scalar.credit.release node watch packet
    match r with
    | .Ok plan => ok (some (plan, back (write watch')))
    | .Err _ => ok none).join

/-- What a start does to the credits of the port when the packet at position `i` leaves:
    the credits to return, and the state after it. -/
def credits (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Option (Option scalar.CreditReturnPlan × image.CreditQueueState) :=
  match kept.queues with
  | [q] => do
    let c ← creditOf q.pfc
    let (_, d) ← seen[i]?.join
    let egress ← pays c.egress d.size_bytes
    let incoming ← cameOver kept.net (via d.id) parent.target d
    let (plan, ingresses) ← returned c.ingresses parent.target incoming d
    return (plan, { egress := egress, ingresses := ingresses })
  | _ => none

/-- Whether the credits of the port pay for the packet at position `i`. -/
def affords (kept : Kept) (seen : List Seen) (i : Nat) : Bool :=
  match kept.queues, seen[i]?.join with
  | [q], some (_, d) => (creditOf q.pfc).any fun c => (pays c.egress d.size_bytes).isSome
  | _, _ => false

/-- A link control with a new credit state. -/
def withCredit : Option image.SwitchLinkControl → image.CreditQueueState → Option image.SwitchLinkControl
  | some (.CreditInt both), c => some (.CreditInt { both with credit := c })
  | _, c => some (.Credit c)

/-- **A credited port**, under its own discipline. The packet that the discipline picks
    waits until the credits pay for it, and no other packet passes it. -/
noncomputable def credited (via : Paths) : Policy where
  pick kept queue seen := (bare.pick kept queue seen).filter fun i => affords kept seen i
  start kept seen i parent :=
    match (bare.start kept seen i parent).queues, credits via kept seen i parent with
    | [q], some (_, c) => { bare.start kept seen i parent with queues := [{ q with pfc := withCredit q.pfc c }] }
    | _, _ => bare.start kept seen i parent
  sends kept seen i parent first :=
    (credits via kept seen i parent).bind fun out => returnOf kept.net out.1 parent first

theorem creditOf_with (control : Option image.SwitchLinkControl) (c : image.CreditQueueState) :
    creditOf (withCredit control c) = some c := by
  rcases control with _ | (_ | _ | _ | _ | _) <;> rfl

/-! ## The shipped start -/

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

/-- The queue removes the packet at a position. -/
theorem removed {queue left : Library.Ids} {pos : Usize} {o : Option event.PayloadId}
    (run : waitingOps.remove queue pos = ok (o, left)) :
    o = queue.contents[pos.val]? ∧ (o.isSome → left.contents = queue.contents.eraseIdx pos.val) := by
  simp only [
    alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.remove,
    alloc.collections.vec_deque.VecDeque.remove] at run
  cases at' : queue.contents[pos.val]? with
  | none => simp only [at'] at run; cases same run; exact ⟨rfl, fun no => by cases no⟩
  | some first => simp only [at'] at run; cases same run; exact ⟨rfl, fun _ => rfl⟩

/-- The rest of a paid start: the packet leaves the queue, its monitor and the byte counter. -/
private theorem freed {node : event.NodeId} {pos : Usize} {packet : image.PacketDescriptor}
    {incoming : Option event.LinkId} {egress egress' : Option image.CreditEgressState}
    {ports ports' : Slice image.CreditIngressState} {queue left : Library.Ids} {busy busy' : Option event.PayloadId}
    {bytes bytes' : U64} {pending : Bool} {out}
    (run : (do
      let (o, waiting1) ← waitingOps.remove queue pos
      let r ← core.option.Option.ok_or o (scalar.ExecutionError.InvalidSchedulerState node)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (o1, monitor_back) ← scalar.credit.monitor ports incoming
        let (r1, o2) ← scalar.credit.release node o1 packet
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let o3 ← lift (U64.checked_sub bytes packet.size_bytes)
          let r2 ← core.option.Option.ok_or o3 (scalar.ExecutionError.CounterOverflow node)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let ingresses1 := monitor_back o2
            ok (core.result.Result.Ok (some (val, val1)), false, egress,
              ingresses1, waiting1, some val, val2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (event.PayloadId × (Option scalar.CreditReturnPlan)))
                (core.convert.FromSame scalar.ExecutionError) residual
            let ingresses1 := monitor_back o2
            ok (r3, false, egress, ingresses1, waiting1, some val, bytes)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (event.PayloadId × (Option scalar.CreditReturnPlan)))
              (core.convert.FromSame scalar.ExecutionError) residual
          let ingresses1 := monitor_back o2
          ok (r2, false, egress, ingresses1, waiting1, some val, bytes)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (event.PayloadId × (Option scalar.CreditReturnPlan)))
            (core.convert.FromSame scalar.ExecutionError) residual
        ok (r1, false, egress, ports, waiting1, busy, bytes)) =
      ok (.Ok out, pending, egress', ports', left, busy', bytes')) :
    ∃ payload plan watch write watch', out = some (payload, plan) ∧ pending = false ∧ egress' = egress ∧
      scalar.credit.monitor ports incoming = ok (watch, write) ∧
      scalar.credit.release node watch packet = ok (.Ok plan, watch') ∧ ports' = write watch' ∧
      queue.contents[pos.val]? = some payload ∧ left.contents = queue.contents.eraseIdx pos.val ∧
      busy' = some payload ∧ U64.checked_sub bytes packet.size_bytes = some bytes' := by
  obtain ⟨⟨o, q1⟩, take, run⟩ := bound run
  obtain ⟨first, gone⟩ := removed take
  cases o with
  | none => obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some payload =>
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨⟨r1, watch'⟩, release, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨plan, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  dsimp only at run
  simp only [lift, bind_ok] at run
  cases less : U64.checked_sub bytes packet.size_bytes with
  | none => rw [less] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some n =>
  rw [less] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  cases same run
  exact ⟨payload, plan, watch, write, watch', rfl, rfl, rfl, look, release, rfl, first.symm, gone rfl, rfl, rfl⟩

/-- **What `credit::start` does.** Without enough credits only the token is spent. -/
theorem credit_started {node : event.NodeId} {pos : Usize} {packet : image.PacketDescriptor}
    {incoming : Option event.LinkId} {pending pending' : Bool} {egress egress' : Option image.CreditEgressState}
    {ports ports' : Slice image.CreditIngressState} {queue left : Library.Ids} {busy busy' : Option event.PayloadId}
    {bytes bytes' : U64} {out}
    (run : scalar.credit.start waitingOps node pos packet incoming pending egress ports queue busy bytes =
      ok (.Ok out, pending', egress', ports', left, busy', bytes')) :
    pending' = false ∧
      ((out = none ∧ pays egress packet.size_bytes = none ∧ egress' = egress ∧ ports' = ports ∧ left = queue ∧
          busy' = busy ∧ bytes' = bytes) ∨
        ∃ payload plan watch write watch', out = some (payload, plan) ∧ pays egress packet.size_bytes = some egress' ∧
          scalar.credit.monitor ports incoming = ok (watch, write) ∧
          scalar.credit.release node watch packet = ok (.Ok plan, watch') ∧ ports' = write watch' ∧
          queue.contents[pos.val]? = some payload ∧ left.contents = queue.contents.eraseIdx pos.val ∧
          busy' = some payload ∧ U64.checked_sub bytes packet.size_bytes = some bytes') := by
  unfold scalar.credit.start at run
  cases egress with
  | none =>
    obtain ⟨payload, plan, watch, write, watch', out', token, gate, rest⟩ := freed run
    exact ⟨token, .inr ⟨payload, plan, watch, write, watch', out', by rw [gate]; rfl, rest⟩⟩
  | some credit =>
    dsimp only at run
    obtain ⟨needed, units, run⟩ := bound run
    split at run
    · rename_i short
      cases same run
      exact ⟨rfl, .inl ⟨rfl, by simp [pays, units, ControlFrame.result_ok, less_none short], rfl, rfl, rfl, rfl, rfl⟩⟩
    · rename_i enough
      obtain ⟨left', less, run⟩ := bound run
      obtain ⟨payload, plan, watch, write, watch', out', token, gate, rest⟩ := freed run
      refine ⟨token, .inr ⟨payload, plan, watch, write, watch', out', ?_, rest⟩⟩
      rw [gate]
      simp [pays, units, ControlFrame.result_ok, less_some enough less]

/-! ## The monitors -/

/-- A monitor of the same link with the same channel. -/
def Kin (m m' : image.CreditIngressState) : Prop :=
  m'.controlled_link = m.controlled_link ∧ m'.control_channel_index = m.control_channel_index

theorem release_keeps {node : event.NodeId} {watch watch' : Option image.CreditIngressState}
    {packet : image.PacketDescriptor} {plan : Option scalar.CreditReturnPlan}
    (run : scalar.credit.release node watch packet = ok (.Ok plan, watch')) :
    (∀ m', watch' = some m' → ∃ m, watch = some m ∧ Kin m m') ∧
      ∀ p, plan = some p → ∃ m, watch = some m ∧ p.channel_index = m.control_channel_index ∧
        p.header.controlled_link = m.controlled_link := by
  unfold scalar.credit.release at run
  cases watch with
  | none =>
    dsimp only at run
    cases same run
    exact ⟨fun _ no => (by cases no), fun _ no => (by cases no)⟩
  | some m =>
  dsimp only at run
  obtain ⟨units, _, run⟩ := bound run
  simp only [lift, bind_ok] at run
  cases less : U64.checked_sub m.occupancy_units units with
  | none => rw [less] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some held =>
  rw [less] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  cases add : U64.checked_add m.pending_return_units units with
  | none => rw [add] at run; obtain ⟨_, no, run⟩ := bound run; cases same no; stopped run
  | some owed =>
  rw [add] at run
  obtain ⟨_, yes, run⟩ := bound run
  cases same yes
  kept run
  dsimp only at run
  split at run
  · cases same run
    exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩), fun _ is => by cases is; exact ⟨m, rfl, rfl, rfl⟩⟩
  · split at run <;> cases same run
    · exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩), fun _ is => by cases is; exact ⟨m, rfl, rfl, rfl⟩⟩
    · exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩), fun _ is => by cases is⟩

/-- **The monitors keep their links and channels**, and a credit frame is that of one of them. -/
theorem returned_keeps {monitors after : alloc.vec.Vec image.CreditIngressState} {node : event.NodeId}
    {incoming : Option event.LinkId} {packet : image.PacketDescriptor} {plan : Option scalar.CreditReturnPlan}
    (run : returned monitors node incoming packet = some (plan, after)) :
    (∀ m' ∈ after.val, ∃ m ∈ monitors.val, Kin m m') ∧
      ∀ p, plan = some p → ∃ m ∈ monitors.val, p.channel_index = m.control_channel_index ∧
        p.header.controlled_link = m.controlled_link := by
  unfold returned at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨⟨r, watch'⟩, release, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok plan' =>
  cases same run
  obtain ⟨keeps, plans⟩ := release_keeps release
  obtain ⟨write', look', _, put⟩ := CreditProof.monitor_refines (monitors.slice) incoming
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (look.symm.trans look'))
  have inside : ∀ m, CreditProof.lookup monitors.slice incoming = some m → m ∈ monitors.val := fun m is =>
    (CreditProof.lookup_link is).1
  refine ⟨fun m' mem => ?_, fun p is => ?_⟩
  · have mem : m' ∈ (write watch').val := mem
    rw [put] at mem
    unfold CreditProof.replaced at mem
    split at mem
    · rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact ⟨m', old, rfl, rfl⟩
      · obtain ⟨m, is, kin⟩ := keeps _ rfl
        exact ⟨m, inside m is, kin⟩
    · exact ⟨m', mem, rfl, rfl⟩
  · obtain ⟨m, is, eq⟩ := plans p is
    exact ⟨m, inside m is, eq⟩

/-- What the start of a credited port changes, besides its discipline's part. -/
theorem credits_eq {via : Paths} {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {plan c'}
    (run : credits via kept seen i parent = some (plan, c')) :
    ∃ q c, kept.queues = [q] ∧ creditOf q.pfc = some c ∧
      (∀ m' ∈ c'.ingresses.val, ∃ m ∈ c.ingresses.val, Kin m m') ∧
      ∀ p, plan = some p → ∃ m ∈ c.ingresses.val, p.channel_index = m.control_channel_index ∧
        p.header.controlled_link = m.controlled_link := by
  unfold credits at run
  split at run
  swap
  · cases run
  rename_i q one
  obtain ⟨c, which, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨s, d⟩, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨egress, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨incoming, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨plan', after⟩, freed, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨keeps, plans⟩ := returned_keeps freed
  exact ⟨q, c, one, which, keeps, plans⟩

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

/-- **A port with credits**, and without PFC or HPCC. Each monitor has its declared channel. -/
def Credited (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  ∀ q, kept.queues = [q] → ∃ c, q.pfc = some (.Credit c) ∧
    ∀ egress l, q.egress_link = some egress → linkOf net egress = some l →
      ∀ m ∈ c.ingresses.val, Reaches image net l.source.val m.control_channel_index m.controlled_link

/-- The start changes the discipline's scheduler, the counters and the credit state. -/
theorem credited_start (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    (credited via).start kept seen i parent = bare.start kept seen i parent ∨
      ∃ q plan c, (bare.start kept seen i parent).queues = [q] ∧ credits via kept seen i parent = some (plan, c) ∧
        (credited via).start kept seen i parent =
          { bare.start kept seen i parent with queues := [{ q with pfc := withCredit q.pfc c }] } := by
  simp only [credited]
  split
  · rename_i q plan c one run
    exact .inr ⟨q, plan, c, one, run, rfl⟩
  · exact .inl rfl

/-- The discipline's own step keeps the link and the link control. -/
theorem bare_port {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {q : RustTime.image.SwitchQueueState}
    (one : (bare.start kept seen i parent).queues = [q]) :
    ∃ q0, kept.queues = [q0] ∧ q.pfc = q0.pfc ∧ q.egress_link = q0.egress_link := by
  rcases bare_start kept seen i parent with eq | ⟨q0, scheduler, one', _, _, eq⟩ <;> rw [eq] at one
  · exact ⟨q, one, rfl, rfl⟩
  · obtain rfl := List.singleton_inj.mp one
    exact ⟨q0, one', rfl, rfl⟩

/-- The discipline's own step keeps the WFQ clock. -/
theorem bare_clock (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    wfqOf (bare.start kept seen i parent) = wfqOf kept := by
  rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, old, new, eq⟩ <;> rw [eq]
  · rfl
  · simp only [wfqOf, one]
    simp only [servesHead] at old new
    cases h : q.scheduler <;> cases h' : scheduler <;> simp_all

theorem credited_starts (via : Paths) : Starts (credited via) (Credited image net) where
  keeps {kept seen i parent} good := by
    rcases credited_start via kept seen i parent with eq | ⟨q, plan, c, one, run, eq⟩ <;> rw [eq] <;> intro q' one'
    · obtain ⟨q0, one0, pfc, link⟩ := bare_port one'
      rw [pfc, link]; exact good q0 one0
    · obtain rfl := List.singleton_inj.mp one'
      obtain ⟨q0, one0, pfc, link⟩ := bare_port one
      obtain ⟨q1, c1, one1, which, keeps, _⟩ := credits_eq run
      obtain rfl := List.singleton_inj.mp (one0.symm.trans one1)
      obtain ⟨c0, is, claims⟩ := good q0 one0
      obtain rfl : c0 = c1 := by rw [is] at which; exact Option.some.inj which
      refine ⟨c, by dsimp only; rw [pfc, is]; rfl, fun egress l link' look m mem => ?_⟩
      obtain ⟨m0, mem0, same, index⟩ := keeps m mem
      rw [same, index]
      exact claims egress l (link ▸ link') look m0 mem0
  clock {kept seen i parent} _ := by
    rcases credited_start via kept seen i parent with eq | ⟨q, plan, c, one, run, eq⟩ <;> rw [eq]
    · exact bare_clock kept seen i parent
    · rw [← bare_clock kept seen i parent]; simp only [wfqOf, one]
  order {kept seen i parent} _ := .turn fun q' one' => by
    rcases credited_start via kept seen i parent with eq | ⟨q, plan, c, one, run, eq⟩ <;> rw [eq] at one'
    · exact bare_order one'
    · obtain rfl := List.singleton_inj.mp one'
      obtain ⟨q0, one0, same⟩ := bare_order one
      exact ⟨q0, one0, same⟩
  wires {kept seen i parent} good := by
    rcases credited_start via kept seen i parent with eq | ⟨q, plan, c, one, run, eq⟩ <;> rw [eq]
    · exact bare_wires ..
    · rw [← bare_wires kept seen i parent, one]
      obtain ⟨q0, one0, pfc, _⟩ := bare_port one
      obtain ⟨c0, is, _⟩ := good q0 one0
      simp only [HostArm.wiresOf, List.map_cons, List.map_nil, pfc, is]; rfl
  classes {kept queue seen i parent cursor later} good _ _ _ _ _ _ := by
    intro q' control one' which
    exfalso
    rcases credited_start via kept seen i parent with eq | ⟨q, plan, c, one, run, eq⟩ <;> rw [eq] at one'
    · obtain ⟨q0, one0, pfc, _⟩ := bare_port one'
      obtain ⟨c0, is, _⟩ := good q0 one0
      rw [pfc, is] at which; cases which
    · obtain rfl := List.singleton_inj.mp one'
      obtain ⟨q0, one0, pfc, _⟩ := bare_port one
      obtain ⟨c0, is, _⟩ := good q0 one0
      dsimp only at which
      rw [pfc, is] at which; cases which

/-- **Each credit frame is allowed.** -/
theorem credited_frames {via : Paths} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) :
    Frames image net course fits (credited via) (Credited image net) := by
  intro n kept seen i a seq f d packet way link target mem owner good onNet path source sent
  obtain ⟨⟨plan, c'⟩, run, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨q, c, one, which, _, plans⟩ := credits_eq run
  obtain ⟨p, rfl, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨f', made, eq⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨m, mem', index, controlled⟩ := plans p rfl
  obtain ⟨c0, is, claims⟩ := good q one
  obtain rfl : c0 = c := by rw [is] at which; exact Option.some.inj which
  obtain ⟨egress, look, _⟩ := way_link path
  have linked : q.egress_link = some egress := by
    simp only [wayOut, one] at path
    obtain ⟨egress', link', path⟩ := Option.bind_eq_some_iff.mp path
    rw [link', link_named look |>.symm.trans (link_named (HostArm.via_link path)) |>.symm]
  have := claims egress link linked (onNet ▸ look) m mem'
  rw [source, ← owner] at this
  rw [onNet, index] at made
  exact sent_allowed controls mem owner this (h := ⟨p.header.controlled_link.val, 0, false⟩) rfl
    (by simp [creditPacket, RustTime.image.CREDIT_RETURN_FRAME_BYTES]) rfl
    (by change p.header.controlled_link.val = _; rw [controlled]) rfl made

end DispatchProof.SwitchReady
