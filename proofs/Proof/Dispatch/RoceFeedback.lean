import Proof.Dispatch.Inbound
import Proof.Dispatch.HostBorrow
import Proof.Dispatch.HostReply
import Proof.Roce.Settle

/-! # RoCE feedback at its sender, on the shipped code

`host_roce_feedback_arrival` ends the ACK or NACK, lets the flow's pair react, sends the
timers that the reaction asks for, and releases the timer that it replaced. `Reacts` names
the shipped functions of the reaction in the order in which the handler calls them. The
theorem `fed` says what one successful call does to the run. It covers a host with and
without PFC. It does not cover a flow that completes a stage of a collective. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The acknowledgment that ends a pair**, with the time at which its packet was sent and the bytes of
    the packet. The window reached the last byte in this call. -/
def pairEnded (before after total : U64) (ack : U64 × U64 × U64) : Option (U64 × U64 × U64) :=
  if before.val < total.val ∧ total.val ≤ after.val then some ack else none

/-- What the feedback leaves of a pair, and what it asks for. -/
structure Reaction where
  generator : image.FlowGeneratorState
  sender : image.RoceGenerator
  pfc : Option image.HostPfcState
  timers : scalar.qp.Timers
  ended : Option (U64 × U64 × U64)

/-- **The reaction of one pair to its feedback.** It is counted. The controller applies
    its instants up to now, the window moves, and the echo cuts the rate. Then the pair's
    parked slot is settled. The full trace does not change any of this (`Reacts.of`). -/
def Reacts (node : event.NodeId) (stop : U64) (cls : U8) (packet : image.PacketDescriptor)
    (header : image.RoceAckHeader) (nack : Bool) (pfc : Option image.HostPfcState) (position : Usize)
    (g : image.FlowGeneratorState) (a : Raw) (out : Reaction) : Prop :=
  ∃ r g1 g2 una answer, g.kind = .Roce r ∧
    scalar.qp.note_feedback g node = ok (.Ok (), g1) ∧
    scalar.qp.feedback g1 r node a packet header nack stop false =
      ok (.Ok (out.timers, none, una), g2, out.sender) ∧
    scalar.host.response nack header = ok answer ∧
    scalar.host.link_respond pfc a cls answer position g2 out.sender none = ok (none, out.pfc, out.generator) ∧
    out.ended = pairEnded una out.sender.snd_una out.sender.pacer.total_bytes
      (header.acknowledgment, header.echoed_sent_time_ns, core.convert.num.FromU64U32.from header.acknowledged_bytes)

/-! ## The trace flag changes only the records -/

/-- The feedback step without its records. -/
theorem feedback_quiet {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack full : Bool} {stop una : U64}
    {timers : scalar.qp.Timers} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.qp.feedback g r node a packet header nack stop full = ok (.Ok (timers, row, una), g', r')) :
    scalar.qp.feedback g r node a packet header nack stop false = ok (.Ok (timers, none, una), g', r') := by
  unfold scalar.qp.feedback at run ⊢
  obtain ⟨⟨o, before⟩, h1, run⟩ := bound run
  rw [h1, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨advance, h2, run⟩ := bound run
  rw [h2, bind_ok]
  obtain ⟨⟨res, g1, r1⟩, h3, run⟩ := bound run
  rw [h3, bind_ok]
  cases res with
  | Err e => simp at run
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  obtain ⟨⟨g2, r2, froze⟩, h4, run⟩ := bound run
  rw [h4, bind_ok]
  try simp only [uncurry] at run
  try simp only [uncurry]
  obtain ⟨⟨r3, advance1⟩, h5, run⟩ := bound run
  rw [h5, bind_ok]
  try simp only [uncurry] at run
  try simp only [uncurry]
  obtain ⟨⟨r4, echoed⟩, h6, run⟩ := bound run
  rw [h6, bind_ok]
  try simp only [uncurry] at run
  try simp only [uncurry]
  obtain ⟨⟨g3, r5, advance2, t⟩, h7, run⟩ := bound run
  rw [h7, bind_ok]
  try simp only [uncurry] at run
  try simp only [uncurry]
  simp only [Bool.false_eq_true, ite_false]
  repeat' first
    | (cases same run; rfl)
    | split at run
    | (obtain ⟨_, _, run⟩ := bound run)

/-- The end of the reaction without its record, on a host state without HPCC records.
    The pair keeps its flow. -/
theorem respond_quiet {link link' : Option image.HostPfcState} {a : Raw} {cls : U8} {answer : scalar.pfc.Response}
    {position : Usize} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {before : Option roce.RoceSenderView} {row : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.host.link_respond link a cls answer position g r before = ok (row, link', g')) :
    scalar.host.link_respond (unrecorded link) a cls answer position g r none = ok (none, unrecorded link', g') ∧
      recordsOf link' = recordsOf link ∧ g'.flow = g.flow := by
  have finish : ∀ {tracked parked : Option Usize} {record},
      scalar.pfc.Response.finish answer a cls tracked g r before = ok ((parked, record), g') →
      scalar.pfc.Response.finish answer a cls tracked g r none = ok ((parked, none), g') ∧ g'.flow = g.flow := by
    intro tracked parked record run
    unfold scalar.pfc.Response.finish at run ⊢
    obtain ⟨g1, settled, run⟩ := bound run
    obtain ⟨⟨se, rp, remove⟩, parts, run⟩ := bound run
    obtain ⟨rec, _, run⟩ := bound run
    rw [settled, bind_ok, parts, bind_ok]
    cases same run
    refine ⟨by simp [core.option.Option.map], ?_⟩
    unfold scalar.settle_roce_sender at settled
    obtain ⟨_, _, settled⟩ := bound settled
    obtain ⟨_, _, settled⟩ := bound settled
    cases same settled; rfl
  unfold scalar.host.link_respond at run ⊢
  cases link with
  | none =>
    dsimp only at run
    obtain ⟨⟨o, g1, o1⟩, respond, run⟩ := bound run
    cases same run
    unfold scalar.pfc.host.respond at respond
    obtain ⟨tracked, track, respond⟩ := bound respond
    obtain ⟨⟨⟨discard, row'⟩, g2⟩, fin, respond⟩ := bound respond
    obtain ⟨p1, gone, respond⟩ := bound respond
    cases same respond
    obtain ⟨fin, flow⟩ := finish fin
    refine ⟨?_, rfl, flow⟩
    simp only [unrecorded]
    unfold scalar.pfc.host.respond
    dsimp only
    rw [track, bind_ok, fin, bind_ok]
    simp only [uncurry, gone, bind_ok]
  | some link =>
    dsimp only at run
    obtain ⟨⟨o, g1, o1⟩, respond, run⟩ := bound run
    cases same run
    unfold scalar.pfc.host.respond at respond
    obtain ⟨tracked, track, respond⟩ := bound respond
    obtain ⟨⟨⟨discard, row'⟩, g2⟩, fin, respond⟩ := bound respond
    obtain ⟨p1, gone, respond⟩ := bound respond
    cases same respond
    obtain ⟨fin, flow⟩ := finish fin
    have again : scalar.pfc.host.respond
        alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked
        a cls answer position g (some link.pause_parked) r none = ok (none, g', o1) := by
      unfold scalar.pfc.host.respond
      dsimp only
      rw [track, bind_ok, fin, bind_ok]
      simp only [uncurry, gone, bind_ok]
    rcases link with ⟨paused, parked, _ | (_ | _ | _)⟩ <;>
      (refine ⟨?_, rfl, flow⟩; dsimp only [unrecorded]; rw [again, bind_ok]; rfl)

/-! ## What the reaction keeps -/

/-- A step before the end of the reaction sends nothing and finishes nothing. -/
structure Stays (g g' : image.FlowGeneratorState) : Prop where
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  idle : Idle g' → Idle g

theorem Stays.refl (g : image.FlowGeneratorState) : Stays g g := ⟨rfl, rfl, id⟩

theorem Stays.trans {a b c : image.FlowGeneratorState} (first : Stays a b) (second : Stays b c) : Stays a c :=
  ⟨second.flow.trans first.flow, second.bytes.trans first.bytes, first.idle ∘ second.idle⟩

/-- A pair that no longer paces is stopped, which is not finished. -/
private theorem Stays.stopped {g g' : image.FlowGeneratorState} (flow : g'.flow = g.flow := by rfl)
    (bytes : g'.bytes_emitted = g.bytes_emitted := by rfl)
    (status : g'.next_emission.status = .Stopped := by rfl) : Stays g g' :=
  ⟨flow, bytes, fun idle => by unfold Idle at idle; rw [status] at idle; cases idle⟩

/-- The pair keeps its token and its size, and its acknowledged bytes never fall. -/
structure Keeps (r r' : image.RoceGenerator) : Prop where
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  una : r.snd_una.val ≤ r'.snd_una.val

theorem Keeps.trans {a b c : image.RoceGenerator} (first : Keeps a b) (second : Keeps b c) : Keeps a c :=
  ⟨second.token.trans first.token, second.mtu.trans first.mtu, second.total.trans first.total, first.una.trans second.una⟩

/-- Every successful result of `m` has the property `P`. -/
private def All {α : Type} (P : α → Prop) (m : Result α) : Prop := ∀ v, m = ok v → P v

private theorem All.ok {α : Type} {P : α → Prop} {v : α} (h : P v) : All P (ok v) :=
  fun _ eq => same eq ▸ h

private theorem All.bind {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β}
    (h : ∀ v, m = Result.ok v → All P (f v)) : All P (m >>= f) := fun b eq => by
  obtain ⟨v, first, rest⟩ := bound eq
  exact h v first b rest

private theorem All.ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Result α}
    (left : All P a) (right : All P b) : All P (if c then a else b) := by
  split <;> assumption

private theorem restart_keeps {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {now stop : U64} {fed : Bool} {res : core.result.Result (Option U64) scalar.ExecutionError}
    (run : scalar.restart_roce_pacer g r now stop fed = ok (res, g', r')) : Stays g g' ∧ Keeps r r' := by
  suffices h : All (fun v => Stays g v.2.1 ∧ Keeps r v.2.2) (scalar.restart_roce_pacer g r now stop fed)
    from h _ run
  unfold scalar.restart_roce_pacer
  dsimp only [core.mem.replace, uncurry]
  repeat' first
    | exact All.ok ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨⟨rfl, rfl, id⟩, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨.stopped, rfl, rfl, rfl, Nat.le_refl _⟩
    | apply All.ite
    | (refine All.bind fun _ _ => ?_)
    | split

private theorem recheck_keeps {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {now stop : U64}
    {o : Option U64} (run : scalar.recheck_window_park_due g r now stop = ok (o, g', r')) :
    Stays g g' ∧ Keeps r r' := by
  suffices h : All (fun v => Stays g v.2.1 ∧ Keeps r v.2.2) (scalar.recheck_window_park_due g r now stop)
    from h _ run
  unfold scalar.recheck_window_park_due
  repeat' first
    | exact All.ok ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨⟨rfl, rfl, id⟩, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨.stopped, rfl, rfl, rfl, Nat.le_refl _⟩
    | apply All.ite
    | (refine All.bind fun _ _ => ?_)

private theorem most_least {a b c : U64} (most : lift (core.cmp.impls.OrdU64.max a b) = ok c) :
    a.val ≤ c.val := by
  have most := same most
  rw [← most]
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

private theorem acknowledge_keeps {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {packet : image.PacketDescriptor} {ack now stop : U64} {nack : Bool}
    {res : core.result.Result scalar.qp.Timers scalar.ExecutionError}
    (run : scalar.qp.acknowledge g r packet ack nack now stop = ok (res, g', r')) :
    Stays g g' ∧ Keeps r r' := by
  suffices h : All (fun v => Stays g v.2.1 ∧ Keeps r v.2.2) (scalar.qp.acknowledge g r packet ack nack now stop)
    from h _ run
  unfold scalar.qp.acknowledge
  repeat' first
    | exact All.ok ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨⟨rfl, rfl, id⟩, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨.stopped, rfl, rfl, rfl, Nat.le_refl _⟩
    | exact All.ok ⟨.refl _, rfl, rfl, rfl, most_least ‹lift (core.cmp.impls.OrdU64.max r.snd_una _) = ok _›⟩
    | (have kept := restart_keeps ‹scalar.restart_roce_pacer _ _ _ _ _ = _›
       exact All.ok ⟨kept.1, kept.2.token, kept.2.mtu, kept.2.total,
         (most_least ‹lift (core.cmp.impls.OrdU64.max r.snd_una _) = ok _›).trans kept.2.una⟩)
    | (have kept := restart_keeps ‹scalar.restart_roce_pacer _ _ _ _ _ = _›
       exact All.ok ⟨kept.1, kept.2.token, kept.2.mtu, kept.2.total, kept.2.una⟩)
    | apply All.ite
    | (refine All.bind fun ⟨_, _, _⟩ _ => ?_; dsimp only [uncurry])
    | (refine All.bind fun _ _ => ?_)
    | split

theorem feedback_keeps {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {stop una : U64}
    {timers : scalar.qp.Timers} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.qp.feedback g r node a packet header nack stop false = ok (.Ok (timers, row, una), g', r')) :
    Stays g g' ∧ Keeps r r' := by
  unfold scalar.qp.feedback at run
  obtain ⟨⟨o, before⟩, h1, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨advance, h2, run⟩ := bound run
  obtain ⟨⟨res, g1, r1⟩, h3, run⟩ := bound run
  have first := acknowledge_keeps h3
  have first' : Keeps r r1 := ⟨first.2.token, first.2.mtu, first.2.total, first.2.una⟩
  cases res with
  | Err e => simp at run
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨g2, r2, froze⟩, h4, run⟩ := bound run
  have second : g2 = g1 ∧ r2 = r1 := by
    split at h4
    · obtain ⟨_, _, h4⟩ := bound h4; cases same h4; exact ⟨rfl, rfl⟩
    · cases same h4; exact ⟨rfl, rfl⟩
  try dsimp only at run
  obtain ⟨⟨r3, advance1⟩, h5, run⟩ := bound run
  have settled : Keeps r2 r3 := by
    refine (?_ : All (fun v => Keeps r2 v.1) _) _ h5
    refine All.ite (All.bind fun ⟨_, _⟩ _ => All.bind fun _ _ => All.bind fun _ _ => All.bind fun _ _ => ?_)
      (All.ok ⟨rfl, rfl, rfl, Nat.le_refl _⟩)
    exact All.ok ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  obtain ⟨⟨r4, echoed⟩, h6, run⟩ := bound run
  have tested : r4 = r3 := by
    split at h6
    · obtain ⟨_, _, h6⟩ := bound h6; cases same h6; rfl
    · cases same h6; rfl
  obtain ⟨⟨g3, r5, advance2, t⟩, h7, run⟩ := bound run
  have third : Stays g2 g3 ∧ Keeps r4 r5 := by
    cases echoed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h7; cases same h7; exact ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩
    | true =>
      simp only [ite_true] at h7
      obtain ⟨⟨fed, dc⟩, _, h7⟩ := bound h7
      try simp only [uncurry] at h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨_, _, h7⟩ := bound h7
      obtain ⟨⟨g4, r4', t'⟩, inner, h7⟩ := bound h7
      cases same h7
      refine (?_ : All (fun v => Stays g2 v.1 ∧ Keeps r4 v.2.1) _) _ inner
      refine All.bind fun _ _ => All.ite (All.ite (All.bind fun ⟨_, _, _⟩ again => ?_)
        (All.ok ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩)) (All.ok ⟨.refl _, rfl, rfl, rfl, Nat.le_refl _⟩)
      have kept := recheck_keeps again
      exact All.ok ⟨kept.1, kept.2.token, kept.2.mtu, kept.2.total, kept.2.una⟩
  simp only [Bool.false_eq_true, ite_false] at run
  cases same run
  rw [second.2] at settled
  rw [second.1, tested] at third
  exact ⟨first.1.trans third.1, first'.trans (settled.trans third.2)⟩

/-- **The end of the reaction.** The pair is finished if all its data is acknowledged, and
    not before. It stores its own state and has sent no more. -/
structure Ended (g g' : image.FlowGeneratorState) (r : image.RoceGenerator) : Prop where
  kind : g'.kind = .Roce r
  bytes : g'.bytes_emitted = g.bytes_emitted
  done : r.pacer.total_bytes.val ≤ r.snd_una.val → Idle g'
  just : Idle g' → r.pacer.total_bytes.val ≤ r.snd_una.val ∨ Idle g

theorem respond_ended {link link' : Option image.HostPfcState} {a : Raw} {cls : U8} {answer : scalar.pfc.Response}
    {position : Usize} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {before : Option roce.RoceSenderView} {row : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.host.link_respond link a cls answer position g r before = ok (row, link', g')) :
    Ended g g' r := by
  have finish : ∀ {tracked : Option Usize} {out},
      scalar.pfc.Response.finish answer a cls tracked g r before = ok (out, g') → Ended g g' r := by
    intro tracked out run
    unfold scalar.pfc.Response.finish at run
    obtain ⟨g1, settled, run⟩ := bound run
    obtain ⟨status, bytes⟩ : g1.next_emission.status = RoceProof.machineSettled r g.next_emission.status ∧
        g1.bytes_emitted = g.bytes_emitted := by
      unfold scalar.settle_roce_sender at settled
      rw [RoceProof.settled_status_all, bind_ok] at settled
      obtain ⟨_, _, settled⟩ := bound settled
      cases same settled
      exact ⟨rfl, rfl⟩
    obtain ⟨⟨se, rp, remove⟩, parts, run⟩ := bound run
    have kept : se.status = g1.next_emission.status := by
      split at parts
      · cases same parts; rfl
      · obtain ⟨⟨gs, b⟩, named, parts⟩ := bound parts
        have gs_eq : gs = g1.next_emission.status := by
          cases k : g1.next_emission.status <;> rw [k] at named <;> cases same named <;> rfl
        simp only [uncurry] at parts
        obtain ⟨⟨_, _⟩, _, parts⟩ := bound parts
        cases same parts
        exact gs_eq
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    have over : Idle { g1 with next_emission := se, kind := .Roce r } ↔
        RoceProof.machineSettled r g.next_emission.status = .Finished := by
      rw [← status, ← kept]; exact Iff.rfl
    refine ⟨rfl, bytes, fun done => over.mpr (by simp [RoceProof.machineSettled, done]), fun idle => ?_⟩
    have idle := over.mp idle
    unfold RoceProof.machineSettled RoceProof.machineArmed at idle
    split at idle
    · rename_i done; exact .inl done
    · split at idle
      · split at idle
        · cases idle
        · split at idle <;> cases idle
      · exact .inr idle
  unfold scalar.host.link_respond at run
  cases link <;>
  · dsimp only at run
    obtain ⟨⟨o, g1, o1⟩, respond, run⟩ := bound run
    cases same run
    unfold scalar.pfc.host.respond at respond
    obtain ⟨tracked, track, respond⟩ := bound respond
    obtain ⟨⟨⟨discard, row'⟩, g2⟩, fin, respond⟩ := bound respond
    obtain ⟨p1, gone, respond⟩ := bound respond
    cases same respond
    exact finish fin

/-- **What the whole reaction to an acknowledgment of `ack` keeps of the pair.** -/
structure Reacted (g g' : image.FlowGeneratorState) (r r' : image.RoceGenerator) (ack : Nat) : Prop where
  before : g.kind = .Roce r
  after : g'.kind = .Roce r'
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  keeps : Keeps r r'
  done : r'.pacer.total_bytes.val ≤ r'.snd_una.val → Idle g'
  just : Idle g' → r'.pacer.total_bytes.val ≤ r'.snd_una.val ∨ Idle g
  /-- The shipped reaction, which moves the two sequence numbers. -/
  moved : ∃ g1 g2 node a packet header nack stop v, header.acknowledgment.val = ack ∧
    scalar.qp.feedback g1 r node a packet header nack stop false = ok (.Ok v, g2, r')

/-! ## The shipped handler -/

/-- No pair of the host is a stage of a collective. -/
def Unstaged (s : image.HostState) : Prop := ∀ o ∈ s.stages.val, o = none

/-- **The end of a pair that is no stage** changes nothing. -/
theorem complete_unstaged {x y : Rust} {node : image.NodeDescriptor} {ack : image.PacketDescriptor}
    {number origin bytes : U64} {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (unstaged : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → Unstaged s)
    (run : scalar.host.TransitionState.complete_pair x node ack number origin bytes causes =
      ok (.Ok (), y, causes')) :
    causes' = causes ∧ ∃ hs, y = { x with hosts := hs } ∧ states hs = states x.hosts ∧
      layout hs = layout x.hosts := by
  unfold scalar.host.TransitionState.complete_pair at run
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  unfold scalar.TransitionState.host_parts_mut at borrow
  obtain ⟨r0, slot, borrow⟩ := bound borrow
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at borrow
  obtain ⟨⟨o, entry⟩, read, borrow⟩ := bound borrow
  cases o with
  | none => cases same borrow; simp at run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at borrow
  cases same borrow
  simp only [uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  have stay : states (entry (some (s, i))) = states x.hosts := by
    rw [E.stored]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.state
    exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)
  have kept : layout (entry (some (s, i))) = layout x.hosts := E.kept _
  cases o1 with
  | none =>
    cases same run
    exact ⟨rfl, entry (some (s, i)), rfl, stay, kept⟩
  | some position =>
    try dsimp only at run
    obtain ⟨o, look, run⟩ := bound run
    have nothing : o = none := by
      unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at look
      dsimp only at look
      split at look
      · unfold Slice.index_usize at look
        split at look
        · simp at look
        · rename_i found
          cases same look
          exact unstaged s (at' ▸ E.state) o (List.mem_of_getElem? found)
      · exact (same look).symm
    subst nothing
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true] at run
    cases same run
    exact ⟨rfl, entry (some (s, i)), rfl, stay, kept⟩

/-- **The last part of the shipped feedback arrivals.** If the pair has `ended`, the stages that wait
    for its flow count it, and the ready ones start. `StagePair.lean` says what this does. -/
def AfterPair (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (ack : image.PacketDescriptor)
    (ended : Option (U64 × U64 × U64)) (mid out : Children) : Prop :=
  match ended with
  | none => y = x ∧ out = mid
  | some (number, origin, bytes) => ∃ causes0 x1 causes, scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes0 ∧
      scalar.host.TransitionState.complete_pair x node ack number origin bytes causes0 = ok (.Ok (), x1, causes) ∧
      scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, out)

/-- **What one successful call does to the run**, without its last part (`AfterPair`). `out` is the pair's reaction. -/
structure Feeds (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (header : image.RoceAckHeader) (nack : Bool) (blank children : Children) (s s' : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (cls : U8)
    (cursor : U64) (out : Reaction) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  priority : scalar.image_flow_priority x.image packet.flow = ok (.Ok cls)
  reacts : Reacts node.id x.image.stop_time_ns cls packet header nack (unrecorded s.pfc) position g a
    { out with pfc := unrecorded out.pfc }
  records : recordsOf out.pfc = recordsOf s.pfc
  pair : ∃ r, Reacted g out.generator r out.sender header.acknowledgment.val
  row : s' = { s with generators := s.generators.set position out.generator, pfc := out.pfc
                      next_origin_seq := cursor }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  indices : layout y.hosts = layout x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  paths : KeepsPaths x y
  sent : scalar.qp.timers node.id a out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
    s.next_origin_seq blank = ok (.Ok (), cursor, children)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.timers.superseded_ns.map fun t => (⟨node.id, out.sender.pacing_timer_payload, t⟩ :
      scalar.SupersededTimer)).toList

/-- The borrow of the pair and its reaction, inside one host. -/
theorem roce_fed {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {rows rows' : scalar.host.RoceRows} {blank children : Children}
    {settled : scalar.host.Settled} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.roce_feedback x node a packet header nack rows blank =
      ok (.Ok settled, y, rows', children)) :
    ∃ s i g position cls cursor, ∃ out : Reaction, (states x.hosts)[node.state_slot.val]? = some s ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      s.generators.val[position.val]? = some g ∧
      scalar.image_flow_priority x.image packet.flow = ok (.Ok cls) ∧
      Reacts node.id x.image.stop_time_ns cls packet header nack (unrecorded s.pfc) position g a
        { out with pfc := unrecorded out.pfc } ∧
      recordsOf out.pfc = recordsOf s.pfc ∧ (∃ r, Reacted g out.generator r out.sender header.acknowledgment.val) ∧
      (∃ hs, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
          generators := s.generators.set position out.generator, pfc := out.pfc, next_origin_seq := cursor }) ∧
      scalar.qp.timers node.id a out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
        s.next_origin_seq blank = ok (.Ok (), cursor, children) ∧
      settled.token = out.sender.pacing_timer_payload ∧ settled.superseded_ns = out.timers.superseded_ns ∧
      out.ended = (if settled.completed then some (header.acknowledgment, header.echoed_sent_time_ns,
        core.convert.num.FromU64U32.from header.acknowledged_bytes) else none) := by
  unfold scalar.host.TransitionState.roce_feedback at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have priority : scalar.image_flow_priority x.image packet.flow = ok (.Ok flow.priority) := by
    unfold scalar.TransitionState.flow at look
    unfold scalar.image_flow_priority
    rw [look]; simp
  obtain ⟨wrong, _, run⟩ := bound run
  cases wrong with
  | true => simp only [ite_true] at run; cases same run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, borrow, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent whole borrow
  simp only at run
  have g_eq : (SourceTick.view s g x.packets).generator = g := rfl
  rw [g_eq] at run
  cases kind : g.kind <;> simp only [kind] at run
  case Roce r =>
    obtain ⟨⟨r2, g1⟩, note, run⟩ := bound run
    simp only [uncurry] at run
    cases r2 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨before, _, run⟩ := bound run
    obtain ⟨⟨r3, g2, r'⟩, react, run⟩ := bound run
    simp only [uncurry] at run
    cases r3 with
    | Err e => simp at run
    | Ok val =>
    obtain ⟨timers, controller, una⟩ := val
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨o1, _, run⟩ := bound run
    obtain ⟨answer, answered, run⟩ := bound run
    obtain ⟨⟨row, pfc, g3⟩, respond, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨o3, _, run⟩ := bound run
    obtain ⟨⟨r5, cursor, kids⟩, sent, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    have quiet := feedback_quiet react
    obtain ⟨stay, keep⟩ := feedback_keeps quiet
    have ended := respond_ended respond
    obtain ⟨respond, records, flow'⟩ := respond_quiet respond
    have noted : Stays g g1 := by
      unfold scalar.qp.note_feedback at note
      obtain ⟨_, _, note⟩ := bound note
      obtain ⟨_, _, note⟩ := bound note
      obtain ⟨cf, _, note⟩ := bound note
      cases cf with
      | Continue _ => cases same note; exact ⟨rfl, rfl, id⟩
      | Break _ => obtain ⟨_, _, note⟩ := bound note; cases same note; exact .refl _
    obtain ⟨hs, put, index, state⟩ := L.back { SourceTick.view s g x.packets with
      generator := g3, pfc := pfc
      port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }
    refine ⟨s, i, g, position, flow.priority, cursor, ⟨g3, r', pfc, timers, pairEnded una r'.snd_una r'.pacer.total_bytes
        (header.acknowledgment, header.echoed_sent_time_ns, core.convert.num.FromU64U32.from header.acknowledged_bytes)⟩, L.state, L.index, L.first,
      L.generator, priority, ⟨r, g1, g2, una, answer, kind, note, quiet, answered, respond, rfl⟩, records,
      ⟨r, kind, ended.kind, flow'.trans (noted.trans stay).flow, ended.bytes.trans (noted.trans stay).bytes, keep,
        ended.done, fun idle => (ended.just idle).imp_right (noted.trans stay).idle,
        g1, g2, node.id, a, packet, header, nack, _, _, rfl, quiet⟩, ?_⟩
    split at run <;> rename_i less <;> cases same run <;> refine ⟨⟨hs, put, index, state⟩, sent, rfl, rfl, ?_⟩
    · have less : una.val < r'.pacer.total_bytes.val := less
      simp only [pairEnded, less, true_and, decide_eq_true_eq]; rfl
    · have less : ¬una.val < r'.pacer.total_bytes.val := less
      simp [pairEnded, less]
  all_goals cases same run

/-- Releasing a timer adds one request to the run's list. -/
theorem superseded {x y : Rust} {node : event.NodeId} {token : event.PayloadId} {deadline : Option U64}
    (run : scalar.host.TransitionState.supersede x node token deadline = ok y) :
    ∃ ts, y = { x with superseded_timers := ts } ∧ ts.val = x.superseded_timers.val ++
      (deadline.map fun t => (⟨node, token, t⟩ : scalar.SupersededTimer)).toList := by
  unfold scalar.host.TransitionState.supersede at run
  cases deadline with
  | none => cases same run; exact ⟨_, rfl, by simp⟩
  | some t =>
    dsimp only at run
    obtain ⟨v, push, run⟩ := bound run
    cases same run
    refine ⟨v, rfl, ?_⟩
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; simp
    · simp at push

/-- **`host_roce_feedback_arrival` on the shipped code.** -/
theorem fed {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_roce_feedback_arrival x node a packet header nack blank =
      ok (.Ok (), y, children)) :
    ∃ x1 mid s s' i g position cls cursor out,
      Feeds x x1 node a packet header nack blank mid s s' i g position cls cursor out ∧
      AfterPair false x1 y node a packet out.ended mid children := by
  unfold scalar.host.TransitionState.host_roce_feedback_arrival at run
  obtain ⟨⟨r, x1⟩, ends, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨settled, store', drop, paths⟩ := HostReply.delivered (.inr rfl) store ends
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : x1.hosts = x.hosts ∧
      x1.image = x.image ∧ x1.local_node = x.local_node ∧ x1.tcp_sent_segments = x.tcp_sent_segments ∧
      x1.superseded_timers = x.superseded_timers ∧ x1.has_selective_roce = x.has_selective_roce ∧ (x1.switch_states = x.switch_states ∧
        x1.switch_queue_bytes = x.switch_queue_bytes ∧ x1.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r1, x2, rows, kids⟩, feed, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok outcome =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  try dsimp only at run
  obtain ⟨s, i, g, position, cls, cursor, out, host, index, first, generator, priority, reacts, records, own,
    ⟨hs, rfl, kept, state⟩, sent, token, released, over⟩ := roce_fed (node1.trans whole) feed
  obtain ⟨x3, supersede, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨v, _, run⟩ := bound run
  obtain ⟨ts, rfl, asked⟩ := superseded supersede
  rw [token, released] at asked
  refine ⟨{ x1 with hosts := hs, superseded_timers := ts, mechanism_transitions := v }, kids, s,
    { s with generators := s.generators.set position out.generator, pfc := out.pfc, next_origin_seq := cursor }, i, g, position, cls,
    cursor, out, ?_, ?_⟩
  · rw [hosts1] at host index state kept
    rw [image1] at priority reacts
    exact ⟨host, index, first, generator, priority, reacts, records, own, rfl, state, kept, switches1, node1, image1,
      ledger1, flag1, store', drop, paths.around rfl rfl rfl rfl rfl, sent, by rw [← timers1]; exact asked⟩
  · rw [over]
    cases done : outcome.completed <;> simp only [done, Bool.false_eq_true, ite_true, ite_false] at run ⊢
    · cases same run; exact ⟨rfl, rfl⟩
    · obtain ⟨causes, blank', run⟩ := bound run
      obtain ⟨n, bytes, run⟩ := bound run
      cases same bytes
      obtain ⟨⟨r2, x4, causes'⟩, complete, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      exact ⟨causes, x4, causes', blank', complete, run⟩

end DispatchProof.HostArm
