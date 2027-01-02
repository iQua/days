import Proof.Dispatch.OnSpec.SwitchSound
import Proof.Hpcc.Int

/-! # Switch ports with the telemetry of HPCC

A port on a forward route of HPCC counts the bytes that leave, and stamps each HPCC data packet with a hop. The flag of HPCC changes
nothing else: the discipline, the pause frames and the credits of the port are those of a run without the flag. So the row
of a sending port is a row of [SwitchService](SwitchService.lean), [SwitchPfc](SwitchPfc.lean) or
[SwitchCredits](SwitchCredits.lean) for `base`, and `Accounts` says what the telemetry adds to `base`.

An arrival does not read the flag at all. Its row says in addition that the packet arrives with the record that the LP
before it handed over. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open HostArm (Paths flowOf Carried)
open HpccProof (hopOf)

/-- **The byte counter of a port after a packet leaves.** `data` says whether the packet is HPCC data. A port that stamps
    counts each packet as the specification does. The specification does not speak about a port that lies on no forward route of
    HPCC. The second case is about the shipped code only, and it is not a step of `HpccSpec`: the counter and the record stay as
    they are, and no HPCC data leaves there. Only HPCC data reads the counter. -/
def Counts (int : hpcc.SwitchIntState) (data : Bool) (waiting now size after : U64) (before hops : List HpccSpec.IntHop) : Prop :=
  if int.stamps = true then
    HpccSpec.stampDequeue true data waiting.val now.val int.tx_bytes.val size.val before = some (after.val, hops)
  else data = false ∧ after = int.tx_bytes ∧ hops = before

/-- **The stamp of a packet that leaves**: `after` is the new byte counter of the port, and `handed` is the record with which
    the packet arrives at the next LP. `waiting` is what the queue still holds. The record of HPCC data begins at the first
    switch of its route, and each later switch extends the record `kept`. A reply takes its record along unchanged. -/
def Stamped (net : image.SimulationImage) (egress : event.LinkId) (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor)
    (waiting now : U64) (kept handed : Option Hops) (after : U64) : Prop :=
  match packet.kind with
  | .HpccData _ => ∃ (f : image.FlowDescriptor) (before : List HpccSpec.IntHop) (hops : Hops),
      flowOf net packet.flow = some f ∧
      (if f.route.val[1]? = some egress then before = [] else kept.map (fun record => record.val.map hopOf) = some before) ∧
      handed = some hops ∧ Counts int true waiting now packet.size_bytes after before (hops.val.map hopOf)
  | .HpccAck _ | .HpccNack _ => ∃ record, kept = some record ∧ handed = some record ∧
      Counts int false waiting now packet.size_bytes after (record.val.map hopOf) (record.val.map hopOf)
  | _ => Counts int false waiting now packet.size_bytes after [] []

/-- **What the telemetry of a port adds to the send `base`.** At a port without telemetry it adds nothing. -/
def Accounts (carried : Carried) (a : Raw) (input : RoleState Rows .switch) (base res : TransitionResult Rows .switch) : Prop :=
  ∃ q rest, input.privateState.rest.queues = [q] ∧
    res = { base with nextState := { base.nextState with privateState := { base.nextState.privateState with rest := rest } } } ∧
    match intOf q.pfc with
    | none => rest = base.nextState.privateState.rest
    | some int => ∃ egress time packet waiting after, ∃ child ∈ res.children, q.egress_link = some egress ∧
        base.nextState.privateState.serving = [some (time, packet)] ∧
        base.nextState.privateState.rest.bytes.bind (·.val[0]?) = some waiting ∧
        child.kind = .remoteArrival ∧ base.nextState.committedService = [child.payload] ∧
        Stamped input.privateState.rest.net egress int packet waiting a.key.time_ns
          (input.privateState.rest.records packet.id.val) (carried child.payload child.target).1 after ∧
        rest = metering base.nextState.privateState.rest { bared int with tx_bytes := after }

/-- **What a switch port sends in a run with HPCC**: the send of a port of the same discipline without telemetry, and the
    stamp. For a port with telemetry on no forward route of HPCC, only `base` is a step of a specification (see `Counts`). -/
def StampedSends (via : Paths) (carried : Carried) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) :
    Prop :=
  ∃ base, (SwitchSends input base ∨ MeteredSends via a input base ∨ CreditSends via a input base) ∧ Accounts carried a input base res

/-- **What a switch does with an arriving packet in a run with HPCC**: the step of a port without telemetry. A packet that
    joins the queue has the record of HPCC and the blocks of SACK that the LP before this one handed over. -/
def RecordedTakes (via : Paths) (content : Nat → Nat → Option Content) (carried : Carried) (a : Raw) (mark : Bool)
    (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  (SwitchTakes content a mark input res ∨ MeteredTakes via content a mark input res ∨ CreditTakes via content a mark input res ∨
    Commanded content a input res ∨ Refunded content a input res) ∧
  (a.payload.val ∈ res.nextState.serviceQueue →
    (res.nextState.privateState.rest.records a.payload.val, res.nextState.privateState.rest.options a.payload.val) =
      ((carried a.payload.val a.target.val).1, (carried a.payload.val a.target.val).2))

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- The run without the flag of HPCC. The values of the run do not depend on the flag. -/
@[reducible] def quiet (r : Setting HeapT M A Y) : Setting HeapT M A Y := { r with HPCC := false }

/-! ## The stamp -/

theorem counted_spec {int : hpcc.SwitchIntState} {data : Bool} {waiting now size after : U64} {before : List HpccSpec.IntHop}
    (stamps : int.stamps = true) (add : U64.checked_add int.tx_bytes size = some after) :
    Counts int data waiting now size after before (if data then before ++ [⟨waiting.val, now.val, int.tx_bytes.val⟩] else before) := by
  have sum := U64.checked_add_bv_spec int.tx_bytes size
  rw [add] at sum
  obtain ⟨small, value, _⟩ := sum
  have small : ¬int.tx_bytes.val + size.val > HpccSpec.maxU64 := by
    rw [U64.max_eq] at small; simp only [HpccSpec.maxU64]; omega
  unfold Counts HpccSpec.stampDequeue
  simp only [stamps, ite_true, ite_eq_right small, value, Bool.true_and]

/-- A call that `result` reads returned. -/
theorem returned {α : Type} {run : Result α} {x : α} (is : ControlFrame.result run = some x) : run = ok x := by
  unfold ControlFrame.result at is
  cases run <;> simp_all

/-- The shipped test for the first switch of a route. -/
theorem first_switch {f : image.FlowDescriptor} {egress : event.LinkId} {first : Bool}
    (run : scalar.switch.leaves_first_switch f (some egress) = ok first) : first = true ↔ f.route.val[1]? = some egress := by
  unfold scalar.switch.leaves_first_switch at run
  dsimp only at run
  split at run
  · obtain ⟨link, at', run⟩ := bound run
    have at' := looked at'
    have at' : f.route.val[1]? = some link := at'
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.LinkId.Insts.CoreCmpPartialEqLinkId,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, ok.injEq] at run
    rw [at', ← run]
    simp
  · rename_i short
    cases same run
    have short : ¬1 < f.route.val.length := fun more => short (by
      change (1#usize).val < (alloc.vec.Vec.len f.route).val
      rw [alloc.vec.Vec.len_val]; exact more)
    simp [List.getElem?_eq_none (Nat.not_lt.mp short)]

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run
    rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at run

/-- **The stamp of the shipped port is the one of the specification.** -/
theorem stamp_spec {net : image.SimulationImage} {egress : event.LinkId} {int : hpcc.SwitchIntState} {packet : image.PacketDescriptor}
    {waiting now after : U64} {kept left handed : Option Hops} {first : Bool} (starts : begins net egress packet = some first)
    (run : SwitchReady.stamp first int packet waiting now kept = some (after, left)) (hands : ∀ hops, left = some hops → handed = some hops) :
    Stamped net egress int packet waiting now kept handed after := by
  have counter {before} (count : (if int.stamps then U64.checked_add int.tx_bytes packet.size_bytes else some int.tx_bytes) = some after) :
      Counts int false waiting now packet.size_bytes after before before := by
    cases stamps : int.stamps with
    | true => exact counted_spec (data := false) stamps (by simpa only [stamps, ite_true] using count)
    | false =>
      simp only [stamps, Bool.false_eq_true, ite_false, Option.some.injEq] at count
      simp [Counts, stamps, count]
  unfold Stamped
  unfold SwitchReady.stamp at run
  unfold begins at starts
  cases kind : packet.kind with
  | HpccData header =>
    simp only [kind] at run starts ⊢
    obtain ⟨f, known, starts⟩ := Option.bind_eq_some_iff.mp starts
    have first' := first_switch (returned starts)
    cases stamps : int.stamps with
    | false => simp [stamps] at run
    | true =>
    simp only [stamps, ite_true] at run
    obtain ⟨next, add, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨old, hops, before, push, rfl, rfl⟩ : ∃ old hops, (if first = true then some (alloc.vec.Vec.new hpcc.HpccIntHop) else kept) = some old ∧
        ControlFrame.result (alloc.vec.Vec.push old ⟨waiting, now, int.tx_bytes⟩) = some hops ∧ next = after ∧ some hops = left := by
      cases first <;> simp only [Bool.false_eq_true, ite_true, ite_false] at run ⊢ <;>
      · obtain ⟨old, before, run⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨hops, push, run⟩ := Option.bind_eq_some_iff.mp run
        exact ⟨old, hops, before, push, Prod.mk.inj (Option.some.inj run)⟩
    refine ⟨f, old.val.map hopOf, hops, known, ?_, hands _ rfl, ?_⟩
    · cases first with
      | true =>
        rw [ite_eq_left (first'.mp rfl)]
        obtain rfl := Option.some.inj before
        rfl
      | false =>
        rw [ite_eq_right fun is => by cases first'.mpr is]
        simp only [Bool.false_eq_true, ite_false] at before
        rw [before]; rfl
    · have := counted_spec (data := true) (waiting := waiting) (now := now) (before := old.val.map hopOf) stamps add
      rw [pushed (returned push), List.map_append]
      exact this
  | HpccAck header | HpccNack header =>
    simp only [kind] at run ⊢
    obtain ⟨next, count, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨record, is, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact ⟨record, is, hands _ rfl, counter count⟩
  | _ =>
    simp only [kind] at run ⊢
    obtain ⟨next, count, run⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj run
    exact counter count

/-! ## The ports -/

/-- What a start leaves of the byte counter of its queue, if no packet waits in the high queue. -/
theorem start_bytes {via : Paths} {kept : Kept} {seen : List Seen} {i : Nat} (low : SwitchArm.headers kept = 0) :
    ((disciplined via).start kept seen i a).bytes = charged kept.bytes seen i := by
  have base : (bare.start kept seen i a).bytes = charged kept.bytes seen i := by
    simp only [bare]
    split
    · rfl
    · simp only [rounds]; split <;> rfl
  have open' : (draining via kept seen i a).bytes = charged kept.bytes seen i := by
    rcases draining_eq via kept seen i a with ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ <;> rw [eq] <;> rfl
  change ((switched via).start kept seen i a).bytes = _
  simp only [switched, controlled, Policy.by]
  split
  · simp only [SwitchReady.credited]; split
    · exact base
    · exact base
  split
  · split
    · exact open'
    · simp only [openRounds]; split
      · exact open'
      · exact open'
  · simp only [SwitchReady.trimmed, low, ite_true]; exact base

/-- **A port that picks a packet does not rest**: the packet is the choice of its discipline, and the credits pay for it. -/
theorem picks_awake {via : Paths} {kept : Kept} {queue : List Nat} {waiting : List Seen} {i id : Nat} {q : image.SwitchQueueState}
    (low : SwitchArm.headers kept = 0) (one : kept.queues = [q]) (at' : queue[i]? = some id) (picks : (disciplined via).pick kept queue waiting = some i) :
    ∃ after, Chosen q (unpaused kept) waiting id after ∧ (onCredit kept = true → affords kept waiting (queue.idxOf id) = true) := by
  simp only [disciplined, low, ne_eq, not_true_eq_false, ite_false, one] at picks
  cases head : servesHead q with
  | true =>
    simp only [head, ite_true] at picks
    obtain ⟨found, pays⟩ := Option.filter_eq_some_iff.mp picks
    obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp found
    obtain rfl := named_at at' eq.symm
    refine ⟨q, chosen_head one head found, fun credit => ?_⟩
    rw [credit, ← eq] at pays
    simpa using pays
  | false =>
    simp only [head, Bool.false_eq_true, ite_false] at picks
    have other : byHead kept = false := by simp only [byHead, one, head]
    have rested : bare.pick kept queue waiting = (turn kept waiting).map fun service => queue.idxOf service.selected.id := by
      simp only [bare, other, Bool.false_eq_true, ite_false, rounds]
    -- The round of a port without pause frames.
    have free (control : pfcOf q.pfc = none) (found : bare.pick kept queue waiting = some i) :
        ∃ after, Chosen q (unpaused kept) waiting id after ∧ i = queue.idxOf id := by
      have open' : unpaused kept = fun _ => true := by
        funext d; simp only [unpaused, one, control]; rfl
      rw [rested] at found
      obtain ⟨service, turns, eq⟩ := Option.map_eq_some_iff.mp found
      obtain rfl := named_at at' eq.symm
      simp only [turn, one] at turns
      cases round : roundOf q.scheduler with
      | none => rw [round] at turns; cases turns
      | some state =>
        simp only [round] at turns
        split at turns
        · rename_i served spec
          subst turns
          exact ⟨_, by rw [open']; exact chosen_round head round (by simpa using spec), eq.symm⟩
        · cases turns
    cases credit : onCredit kept with
    | true =>
      have control : pfcOf q.pfc = none := by
        obtain ⟨c, paid⟩ : ∃ c, creditOf q.pfc = some c := by
          simpa only [onCredit, one, Option.isSome_iff_exists] using credit
        exact credit_alone paid
      rw [switched, (Policy.by_yes credit).1] at picks
      obtain ⟨found, pays⟩ := Option.filter_eq_some_iff.mp (show (bare.pick kept queue waiting).filter _ = some i from picks)
      obtain ⟨after, chosen, eq⟩ := free control found
      exact ⟨after, chosen, fun _ => eq ▸ pays⟩
    | false =>
      rw [switched, (Policy.by_no credit).1, controlled] at picks
      cases pfc : SwitchReady.paused kept with
      | false =>
        have control : pfcOf q.pfc = none := by simpa [SwitchReady.paused, one] using pfc
        rw [(Policy.by_no pfc).1] at picks
        simp only [SwitchReady.trimmed, low, ite_true] at picks
        obtain ⟨after, chosen, _⟩ := free control picks
        exact ⟨after, chosen, fun no => (by cases no)⟩
      | true =>
        obtain ⟨p, which⟩ : ∃ p, pfcOf q.pfc = some p := by
          simpa only [SwitchReady.paused, one, Option.isSome_iff_exists] using pfc
        have open' : unpaused kept = fun d => (flowAt kept.net d.flow).all fun f =>
            openAt p.paused_by_controller (PfcControl.Admission.packetClass f d.kind) := by
          funext d; simp only [unpaused, one, which, Option.all_some]
        rw [(Policy.by_yes pfc).1, (Policy.by_no other).1] at picks
        obtain ⟨service, turns, eq⟩ := Option.map_eq_some_iff.mp (show (openTurn kept waiting).map _ = some i from picks)
        obtain rfl := named_at at' eq.symm
        simp only [openTurn, one, which] at turns
        cases round : roundOf q.scheduler with
        | none => rw [round] at turns; cases turns
        | some state =>
          simp only [round] at turns
          split at turns
          · rename_i served spec
            subst turns
            exact ⟨_, by rw [open']; exact chosen_round head round spec, fun no => (by cases no)⟩
          · cases turns

/-- A service of the high queue changes the port. -/
theorem high_moves {via : Paths} {kept : Kept} {waiting : List Seen} {q : image.SwitchQueueState} {seen : Option Nat × image.PacketDescriptor}
    (one : kept.queues = [q]) (mix : Compatible q.pfc) (high : SwitchArm.headers kept ≠ 0) (wait : waiting[0]? = some (some seen)) :
    (disciplined via).start kept waiting 0 a ≠ kept := by
  obtain ⟨time, packet⟩ := seen
  have full : Completion.high q.pfc ≠ [] := by
    intro none'; exact high (by simp only [SwitchArm.headers, one, none', List.length_nil])
  have credit : onCredit kept = false := by
    cases paid : creditOf q.pfc with
    | none => simp only [onCredit, one, paid]; rfl
    | some c => exact absurd (high_paid paid) full
  have pfc : SwitchReady.paused kept = false := by
    cases which : pfcOf q.pfc with
    | none => simp only [SwitchReady.paused, one, which]; rfl
    | some p => exact absurd (high_pause mix which) full
  intro same
  have queues := congrArg SwitchArm.Kept.queues same
  change ((switched via).start kept waiting 0 a).queues = _ at queues
  rw [switched, (Policy.by_no credit).2.1, controlled, (Policy.by_no pfc).2.1] at queues
  simp only [SwitchReady.trimmed, high, ite_false, headersFirst, one, List.map_cons, List.map_nil, wait, Option.join_some, List.cons.injEq,
    and_true] at queues
  have shorter := congrArg (fun q : image.SwitchQueueState => (Completion.high q.pfc).length) queues
  simp only [high_shortened, List.length_tail] at shorter
  have := List.length_pos_iff.mpr full
  omega

/-- A stamp changes no request bit read by the shared publisher. -/
private theorem unstamped {via : Paths} {policy : Policy} {enabled : Bool} {k : Kept}
    {line : List Seen} {i : Nat} {frame : Option Recorded}
    (confirmed : Confirmed via k ((counting enabled policy).start k line i a) line i a frame) :
    Confirmed via k (policy.start k line i a) line i a frame := by
  intro on
  have chosen := confirmed on
  simp only [counting] at chosen
  split at chosen
  · rename_i int _ _
    let stamp := fun q : image.SwitchQueueState => {q with pfc := withInt q.pfc int}
    have same (link : event.LinkId) (p : Nat) :
        PfcControl.asks link p ∘ stamp = PfcControl.asks link p := by
      funext q
      have kept : PfcControl.queuePfc (stamp q) = PfcControl.queuePfc q := pfcOf_int _ _
      simp only [Function.comp_apply, PfcControl.asks, PfcControl.atLink, kept]
    have unaltered (qs : List image.SwitchQueueState) (plan : Option scalar.PfcFramePlan) :
        AdaptiveProof.Publication.publishPlan (qs.map stamp) plan =
          AdaptiveProof.Publication.publishPlan qs plan := by
      cases plan with
      | none => rfl
      | some f =>
        simp only [AdaptiveProof.Publication.publishPlan, Option.bind_some, List.length_map,
          AdaptiveProof.Publication.requests, List.countP_map]
        rw [same]
        exact if_congr Iff.rfl rfl rfl
    exact chosen.trans (congrArg Option.isSome (unaltered (policy.start k line i a).queues _))
  · exact chosen

/-- **A port with telemetry sends what the same port without it sends**, with the stamp. -/
theorem without_telemetry (port : OnSpec.Port a.key.time_ns.val input)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) (on : r.HPCC = true) :
    ∃ base, Serves r.image (quiet r).port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req base ∧
      (SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest ∨
        ¬(SwitchRests a input ∧ base.nextState.privateState.rest = input.privateState.rest) ∧ Accounts r.values.carried a input base res) := by
  obtain ⟨q0, one⟩ := port.single
  replace call := (Serves.one port.layout).mp call
  obtain ⟨p, q, marks, member, owner, ready, branch, phase, plain, rfl, unique, valid, none', pick⟩ := call
  have single : p.layout = none := port.layout
  split at pick
  · rename_i nothing
    refine ⟨res, (Serves.one port.layout).mpr ⟨p, q, marks, member, owner, ready, branch, phase, plain, rfl, unique, valid, none', ?_⟩, .inl ⟨.wake ready fun q id after one choice =>
      picks_chosen one choice nothing, by rw [pick.2]; simp only [idleFrame, Private.spend, single]; rfl⟩⟩
    have nothing : (quiet r).port.pick .switch p.rest a q p.waiting = none := nothing
    simp only [nothing]
    exact pick
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, ahead, sent, rfl⟩ := pick
  have picks : (quiet r).port.pick .switch p.rest a q p.waiting = some i := picks
  refine ⟨(serveFrame r.image ⟨id, .switch, slot⟩ p
      { started p ((quiet r).port.start .switch p.rest p.waiting i a) i s.seq.val with
        serving := (quiet r).port.sends .switch p.waiting[i]?.toList a } q marks i s d arr next
      ((quiet r).port.ahead .switch p.rest p.waiting i a seq) (recordedAt r.image r.port p i s)).result,
    (Serves.one port.layout).mpr ⟨p, q, marks, member, owner, ready, branch, phase, plain, rfl, unique, valid, none', ?_⟩, .inr ⟨fun rests => ?_, ?_⟩⟩
  · simp only [picks]
    exact ⟨s, d, arr, next, { leaves with
      handed := ⟨fun no => (by cases no), leaves.handed.2⟩
      confirmed := unstamped (policy := disciplined (HostArm.pathsOf r.values.chosen))
        (enabled := r.HPCC) leaves.confirmed }, ahead, sent, rfl⟩
  · obtain ⟨rests, same⟩ := rests
    by_cases low : SwitchArm.headers p.rest = 0
    case neg =>
      obtain rfl : i = 0 := by
        have picks : (disciplined (HostArm.pathsOf r.values.chosen)).pick p.rest q p.waiting = some i := picks
        simpa only [disciplined, ite_eq_left low, Option.some.injEq, eq_comm] using picks
      obtain ⟨time, packet, wait, _⟩ := leaves.packet
      exact high_moves one (port.lined.controls _ one) low wait same
    obtain ⟨after, chosen, pays⟩ := picks_awake (via := HostArm.pathsOf r.values.chosen) low one leaves.at' picks
    cases rests with
    | wake _ none' =>
      obtain ⟨credit, poor⟩ := none' q0 _ after one chosen
      exact Bool.false_ne_true (poor.symm.trans (pays credit))
    | sent kind => cases ready.symm.trans kind
  obtain ⟨time, packet, waits, _, _⟩ := leaves.packet
  have one : p.rest.queues = [q0] := one
  refine ⟨q0, (counting r.HPCC (disciplined (HostArm.pathsOf r.values.chosen))).start p.rest p.waiting i a, one, rfl, ?_⟩
  have look : departing p.rest p.waiting i a.key.time_ns =
      gauged (intOf q0.pfc) (q0.egress_link.bind fun egress => begins p.rest.net egress packet)
        ((charged p.rest.bytes p.waiting i).bind (·.val[0]?)) packet a.key.time_ns (p.rest.records packet.id.val) := by
    simp only [departing, one, waits, Option.join_some]
  cases has : intOf q0.pfc with
  | none =>
    have none' : departing p.rest p.waiting i a.key.time_ns = none := by rw [look, has]; rfl
    simp only [counting, on, ite_true, none']
    rfl
  | some int =>
    have low : SwitchArm.headers p.rest = 0 := by
      have empty : Completion.high q0.pfc = [] := by
        by_contra full
        have trims : (trimOf q0.pfc).isSome = true := by
          revert full
          rcases q0.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> simp [Completion.high, trimOf]
        rw [trimmed_plain (port.lined.controls _ one) trims] at has; cases has
      simp only [SwitchArm.headers, one, empty, List.length_nil]
    obtain ⟨counts, hands⟩ := leaves.handed.1 on
    rw [leaves.parent] at counts hands
    obtain ⟨⟨int', left⟩, gave⟩ := Option.ne_none_iff_exists'.mp (counts q0 int one has)
    have shown := gave
    rw [look, has] at shown
    obtain ⟨_, is, shown⟩ := Option.bind_eq_some_iff.mp shown
    obtain rfl := Option.some.inj is
    obtain ⟨first, starts, shown⟩ := Option.bind_eq_some_iff.mp shown
    obtain ⟨egress, link, starts⟩ := Option.bind_eq_some_iff.mp starts
    obtain ⟨waiting, holds, shown⟩ := Option.bind_eq_some_iff.mp shown
    obtain ⟨⟨after, left'⟩, stamps, shown⟩ := Option.map_eq_some_iff.mp shown
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj shown
    refine ⟨egress, time, packet, waiting, after, (s.arrival arr next).wire, ?_, link, ?_, ?_, rfl, by simp only [serveFrame, Private.engage, single]; rfl, ?_, ?_⟩
    · change _ ∈ (_ ++ servicePair s d arr next).map Recorded.wire
      simp [servicePair]
    · change p.waiting[i]?.toList = _
      rw [waits]; rfl
    · change (((disciplined _).start p.rest p.waiting i a).bytes).bind _ = _
      have same : ((disciplined (HostArm.pathsOf r.values.chosen)).start p.rest p.waiting i a).bytes = charged p.rest.bytes p.waiting i := start_bytes low
      exact (congrArg (fun b : Option (alloc.vec.Vec U64) => b.bind (·.val[0]?)) same).trans holds
    · exact stamp_spec starts stamps fun hops is => hands _ hops (gave.trans (by rw [is]))
    · simp only [counting, on, ite_true, gave]
      rfl

/-- **Each packet that a switch port sends in a run with HPCC** is the one that the port sends without telemetry, with the
    stamp of the specification, or no packet may leave and nothing changes. -/
theorem stamped_sends (on : r.HPCC = true) (port : OnSpec.Port a.key.time_ns.val input) (classes : Classed input.privateState.rest.net)
    (good : ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    StampedSends (HostArm.pathsOf r.values.chosen) r.values.carried a input res ∨
      SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨base, call, adds⟩ := without_telemetry port call on
  have sends : (SwitchSends input base ∨ MeteredSends (HostArm.pathsOf r.values.chosen) a input base ∨
      CreditSends (HostArm.pathsOf r.values.chosen) a input base) ∨
      SwitchRests a input ∧ base.nextState.privateState.rest = input.privateState.rest := by
    rcases kinds (r := quiet r) rfl input.privateState.rest with plain | plain | plain
    · exact (switch_sends port plain call).imp_left .inl
    · exact (metered_sends port plain classes good call).imp_left fun row => .inr (.inl row)
    · exact (credit_sends port plain call).imp_left fun row => .inr (.inr row)
  rcases adds with rests | ⟨awake, adds⟩
  · exact .inr rests
  · exact .inl ⟨base, sends.resolve_right fun rests => awake rests, adds⟩

end DispatchProof.OnSpec
