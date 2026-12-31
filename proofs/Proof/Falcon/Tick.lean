import Proof.Falcon.Ends
import Proof.Falcon.Holds
import Proof.Roce.Frame

/-!
# The tick and the frame of a sender of Falcon

`host::pair::tick` runs when the tick of a sender comes, and `host::pair::frame` when the card of its host has chosen it. For Falcon they
are `FalconSpec.onTick` and `FalconSpec.onFrame`. Both end with `settle`, so both can move the pending timeout.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec
open CardProof (needOf pacerOf Kept ran)
open RoceProof (freshPayload)

variable {T stop k : Nat} {g g' : FlowGeneratorState} {h h' : FalconHandle} {s : falcon.FalconSender} {c : Config}
  {m : FalconSpec.Sender}

/-- A sender that waits at the card can send. -/
theorem Stands.can_send (stands : Stands T stop g h s c k m) (waits : m.pacer = .waiting) : need c m = .send := by
  have fits := stands.kept.fits
  rw [← stands.pacer, waits] at fits
  exact fits

theorem Stands.fits (stands : Stands T stop g h s c k m) : m.pacer.Fits (need c m) := by
  rw [stands.pacer]; exact stands.kept.fits

/-- A second look at the same time, after which nothing has changed, changes nothing. -/
theorem settle_fixed {by_ : Nat} (fits : m.pacer.Fits (need c m)) : settle c by_ stop m = m := by
  have : m.pacer.next (need c m) (turnNs m) (turnNs m) by_ stop = m.pacer := by
    cases pacer : m.pacer <;> rw [pacer] at fits <;> simp_all [LeanGuard.Days.Turn.Pacer.Fits, LeanGuard.Days.Turn.Pacer.next]
  unfold settle
  rw [this]

/-- `settle` reads the pacer only as the state from which it goes on. -/
theorem settle_again {by_ : Nat} (x : FalconSpec.Sender) :
    settle c by_ stop { settle c by_ stop x with pacer := x.pacer } = settle c by_ stop x := rfl

/-- **`host::pair::tick` is `onTick`.** The host refuses every tick but the one that the sender has set (`Due`). -/
theorem tick_spec {context : scalar.host.pair.Context}
    {ends ends' : Option roce_selective.HostSelectiveRoceState × Option SwiftHostReceivers} {rows rows' : scalar.host.RoceRows}
    {timers : scalar.qp.Timers} (stands : Stands T context.stop_time_ns.val g h s c k m) (hc : TxConfig c)
    (at_ : senderAt ends.2 g.flow = some s) (later : T ≤ context.parent.key.time_ns.val)
    (order : context.parent.key.time_ns.val ≤ context.stop_time_ns.val)
    (early : context.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (run : scalar.host.pair.tick context g ends rows = ok (.Ok timers, g', ends', rows')) :
    CardProof.Due context g h.pacer_armed h.pacing_timer_payload ∧ ends' = ends ∧ rows' = rows ∧ ∃ h',
      Stands context.parent.key.time_ns.val context.stop_time_ns.val g' h' s c k
        (onTick c m context.stop_time_ns.val context.parent.key.time_ns.val) ∧
      Moved g h g' h' ∧ Replaces h.timer_ns h'.timer_ns timers ∧ g'.feedback.arrivals = g.feedback.arrivals ∧
      timers.tick_ns.map (·.val) = (onTick c m context.stop_time_ns.val context.parent.key.time_ns.val).pacer.due := by
  unfold scalar.host.pair.tick at run
  rw [stands.kind] at run
  try dsimp only at run
  obtain ⟨res, asked, run⟩ := ran run
  pass run as u
  refine ⟨CardProof.expected_spec asked, ?_⟩
  have on := (CardProof.expected_spec asked).armed
  obtain ⟨⟨o, g₁, store⟩, ticked, run⟩ := ran run
  try dsimp only [uncurry_apply_pair] at run
  unfold scalar.host.falcon.tick at ticked
  obtain ⟨⟨o', back⟩, look, ticked⟩ := ran ticked
  obtain ⟨found, -, keep⟩ := sender_mut_ran look
  rw [at_] at found
  subst found
  obtain ⟨same, -⟩ := keep s rfl
  try dsimp only [uncurry_apply_pair] at ticked
  obtain ⟨⟨next, armed⟩, freed, ticked⟩ := ran ticked
  obtain ⟨rfl, rfl, rests⟩ := CardProof.release_spec freed
  try dsimp only [uncurry_apply_pair] at ticked
  obtain ⟨⟨r, g₂⟩, settled, ticked⟩ := ran ticked
  cases CardProof.same ticked
  cases CardProof.same run
  obtain ⟨h', stands', moved, replaces, arrivals, tick⟩ := settle_spec (was := false)
    (g := { g with next_emission := { g.next_emission with status := .Blocked } }) (h := { h with pacer_armed := false })
    (stands.sends.pace .resting) hc order early stands.packets stands.bytes (by simp) (fun _ => ⟨by simp, by simp⟩) rests.symm later settled
  refine ⟨by rw [same], rfl, h', stands', ⟨moved.handle, moved.generator⟩, replaces, arrivals, ?_⟩
  rw [tick]
  rfl

/-- A packet is one of the flow exactly if its first byte is. -/
theorem packet_starts (mtu : 0 < c.swift.mtuBytes) (psn : Nat) : psn < c.packets ↔ psn * c.swift.mtuBytes < c.swift.totalBytes := by
  unfold Config.packets SwiftSpec.packetsForBytes SwiftSpec.divCeil
  rw [ite_eq_right (by omega), Nat.lt_div_iff_mul_lt mtu]
  omega

/-- What a frame of the specification does to the counts. -/
theorem frame_counts {pair : PlbSpec.Pair} {now end_ : Nat} {m' : FalconSpec.Sender} {d : DataPacket} (hc : TxConfig c)
    (sent : m.next ≤ c.packets)
    (step : onFrame c pair m stop now end_ = .ok (m', d)) :
    settle c end_ stop { m' with pacer := .resting } = m' ∧ m'.base = m.base ∧ d.bytes = c.bytesOf d.psn ∧ d.t1Ns = now ∧
      0 < d.bytes ∧ m'.departures = m.departures + 1 ∧
      (d.psn < m.next ∧ m'.next = m.next ∨ d.psn = m.next ∧ m'.next = m.next + 1 ∧
        bytesBelow c m'.next = bytesBelow c m.next + d.bytes) := by
  have mtu := hc.mtu
  unfold onFrame at step
  cases pick : choice c m with
  | nothing => rw [pick] at step; cases step
  | first =>
    rw [pick] at step
    cases step
    have room : m.next < c.packets := by
      unfold choice at pick
      split at pick
      · split at pick <;> cases pick
      · split at pick
        · rename_i may; simp only [mayLeaveFirst, Bool.and_eq_true, decide_eq_true_eq] at may; tauto
        · cases pick
    have wide := (packet_starts mtu _).mp room
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, .inr ⟨rfl, ?_, ?_⟩⟩
    · show 0 < c.bytesOf m.next
      unfold Config.bytesOf SwiftSpec.packetSize; omega
    · show m.base + (m.packets ++ _).length = _; rw [List.length_append]; rfl
    · show bytesBelow c (m.base + (m.packets ++ _).length) = _ + c.bytesOf m.next
      rw [List.length_append]
      show bytesBelow c (m.next + 1) = _
      unfold bytesBelow Config.bytesOf SwiftSpec.packetSize
      rw [Nat.add_mul]; omega
  | again psn probe =>
    rw [pick] at step
    cases step
    have inside : m.base ≤ psn ∧ psn < m.next ∧ psn < c.packets := by
      unfold choice at pick
      split at pick
      · rename_i low
        split at pick <;> cases pick
        obtain ⟨i, p, at_, -, rfl⟩ := lowestWaiting_index low
        have := (List.getElem?_eq_some_iff.mp at_).1
        unfold FalconSpec.Sender.next at sent ⊢
        omega
      · split at pick <;> cases pick
    have wide := (packet_starts mtu _).mp inside.2.2
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, .inl ⟨inside.2.1, ?_⟩⟩
    · show 0 < c.bytesOf psn
      unfold Config.bytesOf SwiftSpec.packetSize; omega
    · show m.base + (m.packets.modify _ _).length = _; rw [List.length_modify]; rfl

/-- **What a frame does.** `end_` is when it has left the card, and `d` is the packet of the specification. Its label comes from PLB and
is no part of the packet that the sender builds (`labels` in Proof/Plb). -/
structure Frames (context : scalar.host.pair.Context) (link : LinkDescriptor) (g : FlowGeneratorState) (h : FalconHandle)
    (c : Config) (k : Nat) (pair : PlbSpec.Pair) (m : FalconSpec.Sender) (next sourced : U64) (frame : scalar.host.pair.Frame)
    (g' : FlowGeneratorState) (h' : FalconHandle) (s' : falcon.FalconSender) (m' : FalconSpec.Sender) (d : DataPacket)
    (next' sourced' end_ : U64) : Prop where
  leaves : end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs d.bytes link.rate_bps.val
  step : onFrame c pair m context.stop_time_ns.val context.parent.key.time_ns.val end_.val = .ok (m', d)
  stands : Stands context.parent.key.time_ns.val context.stop_time_ns.val g' h' s' c k m'
  data : ∃ header, frame.data.kind = .FalconData header ∧ header.psn.val = d.psn ∧ header.t1_ns.val = d.t1Ns ∧
    header.ack_request = d.ackRequest ∧ header.eack_request = d.eackRequest
  packet : frame.data.flow = g.flow ∧ frame.data.size_bytes.val = d.bytes ∧ frame.data.ecn_marked = false
  fresh : freshPayload context.node context.node_count next sourced frame.data.id next' sourced'
  timers : Replaces h.timer_ns h'.timer_ns ⟨frame.superseded_ns, frame.timer_ns, frame.tick_ns⟩
  tick : frame.tick_ns.map (·.val) = m'.pacer.due
  moved : Moved g h g' h'
  arrivals : g'.feedback.arrivals = g.feedback.arrivals

/-- **`host::pair::frame` is `onFrame`.** `few`: the number of departures is stored in 64 bits. A pair has fewer departures than the run
has ns, because no two frames of a card overlap. -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {ends ends' : Option roce_selective.HostSelectiveRoceState × Option SwiftHostReceivers} {rows rows' : scalar.host.RoceRows}
    {frame : scalar.host.pair.Frame} (pair : PlbSpec.Pair) (stands : Stands T context.stop_time_ns.val g h s c k m) (hc : TxConfig c)
    (at_ : senderAt ends.2 g.flow = some s) (later : T ≤ context.parent.key.time_ns.val)
    (order : context.parent.key.time_ns.val ≤ context.stop_time_ns.val)
    (early : context.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs) (few : m.departures < 2 ^ 64 - 1)
    (run : scalar.host.pair.frame context g ends next sourced link rows = ok (.Ok frame, g', ends', next', sourced', rows')) :
    ends'.1 = ends.1 ∧ rows' = rows ∧ ∃ h' s' m' d end_, PutSender g.flow s' ends.2 ends'.2 ∧
      Frames context link g h c k pair m next sourced frame g' h' s' m' d next' sourced' end_ := by
  unfold scalar.host.pair.frame at run
  rw [stands.kind] at run
  try dsimp only at run
  obtain ⟨⟨res, g₁, store, n₁, s₁⟩, framed, run⟩ := ran run
  pass run as both
  obtain ⟨data, timers⟩ := both
  cases CardProof.same run
  unfold scalar.host.falcon.frame at framed
  try dsimp only at framed
  obtain ⟨⟨o', back⟩, look, framed⟩ := ran framed
  obtain ⟨found, -, keep⟩ := sender_mut_ran look
  rw [at_] at found
  subst found
  obtain ⟨-, put⟩ := keep s rfl
  try dsimp only at framed
  obtain ⟨⟨r, sender⟩, built, framed⟩ := ran framed
  try dsimp only at framed
  cases r with
  | Err e =>
    obtain ⟨_, _, framed⟩ := ran framed
    cases CardProof.same framed
  | Ok sent =>
  try dsimp only at framed
  obtain ⟨⟨packets, bytes⟩, counted, framed⟩ := ran framed
  try dsimp only at framed
  obtain ⟨⟨res, n₂, s₂⟩, taken, framed⟩ := ran framed
  try dsimp only at framed
  pass framed as id
  obtain ⟨⟨next₀, armed⟩, freed, framed⟩ := ran framed
  obtain ⟨rfl, rfl, rests⟩ := CardProof.release_spec freed
  try dsimp only at framed
  obtain ⟨res, ends_, framed⟩ := ran framed
  pass framed as end_
  obtain ⟨⟨res, g₂⟩, settled, framed⟩ := ran framed
  try dsimp only at framed
  pass framed as timers'
  cases CardProof.same framed
  have now := order.trans early
  obtain ⟨r, again, step⟩ := success (on_frame_spec stands.sends hc pair context.stop_time_ns.val end_.val context.parent.key.time_ns
    later now few)
  obtain rfl := CardProof.same (built.symm.trans again)
  cases spec : onFrame c pair m context.stop_time_ns.val context.parent.key.time_ns.val end_.val with
  | error e => rw [spec] at step; exact absurd (congrArg Prod.fst step) (by simp)
  | ok both =>
  obtain ⟨m', d⟩ := both
  rw [spec] at step
  obtain ⟨f, is, frame_, sends'⟩ := step
  obtain rfl : sent = f := by simpa using is
  obtain ⟨fixed, base, -, -, some_, -, counts⟩ := frame_counts hc stands.sends.next spec
  have packets_ : packets.val = m'.next ∧ bytes.val = bytesBelow c m'.next := by
    have repeated := frame_.2.2.2.2.2
    rcases counts with ⟨old, same⟩ | ⟨new, more, add⟩
    · rw [repeated, decide_eq_true old, ite_eq_left rfl] at counted
      cases CardProof.same counted
      exact ⟨stands.packets.trans same.symm, by rw [same]; exact stands.bytes⟩
    · rw [repeated, decide_eq_false (by omega)] at counted
      simp only [Bool.false_eq_true, ite_false] at counted
      obtain ⟨a, one, counted⟩ := ran counted
      obtain ⟨b, two, counted⟩ := ran counted
      cases CardProof.same counted
      have one := CardProof.more one
      have two := CardProof.more two
      exact ⟨by rw [one, stands.packets, more]; rfl, by rw [two, stands.bytes, add, frame_.1]⟩
  obtain ⟨h', stands', moved, replaces, arrivals, tick⟩ := settle_spec (was := false) (sends'.pace .resting) hc order early
    packets_.1 packets_.2 (by simp) (fun _ => ⟨by simp, by simp⟩) rests.symm (Nat.le_refl _) settled
  rw [fixed] at stands' tick
  refine ⟨rfl, rfl, h', sender, m', d, end_, put sender, ?_⟩
  exact {
    leaves := by rw [← frame_.1]; exact RoceProof.end_ns_spec ends_
    step := spec
    stands := stands'
    data := ⟨sent.header, rfl, frame_.2.1, frame_.2.2.1, frame_.2.2.2.1, frame_.2.2.2.2.1⟩
    packet := ⟨rfl, frame_.1, rfl⟩
    fresh := RoceProof.allocated taken
    timers := ⟨replaces.superseded, replaces.timer⟩
    tick := tick
    moved := ⟨moved.handle, moved.generator⟩
    arrivals := arrivals }

end FalconProof
