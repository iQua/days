import Proof.Nscc.Pack
import Proof.Nscc.Sender
import Proof.Selective.Receiver
import Proof.Selective.Trim
import Proof.Roce.Allocate

/-!
# What an ACK of NSCC says

The receiver of a pair with NSCC counts the bytes that it has accepted. An ACK reports this count, repeats the resend flag of the data
packet that it answers, and carries the time that the packet was on its way. When the ACK leaves its host, the stamp becomes the send
time of the data packet plus the time that the ACK has waited. A packet that was trimmed gets a NACK with the send time and the flag of
the copy that was cut.
-/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image
open RustTime.roce_selective (RoceSelectiveAckHeader RoceSelectiveReceiverState)
open SelectiveProof (ReceiverInv receiverState receiverAction ackMatches)
open CardProof (ran same less)
open SelectiveProof (receive_selective_refines validReceiverState_of_ReceiverInv legalAckAnchor_of_onData)
open SelectiveProof (closePrefix_spec insertOrd_sorted mem_insertOrd)
open SelectiveSpec (ReceiverState SelectiveAck mem sizeOfOrd totalPackets)

/-! ## Two facts about the specification -/

/-- The bytes that the controller reckons with: those of the flow, in whole units of 256. -/
def flowBytes (r : RoceGenerator) : Nat := 256 * NsccSpec.rcvdUnits r.pacer.total_bytes.val

theorem ord_of_frontier {mtu total ord : Nat} (pos : 0 < mtu) (most : ord ≤ totalPackets mtu total) :
    SelectiveSpec.ordOfFrontier mtu total (SelectiveSpec.frontierBytes mtu total ord) = ord := by
  unfold SelectiveSpec.ordOfFrontier SelectiveSpec.frontierBytes totalPackets at *
  have up := (Nat.le_div_iff_mul_le pos).mp most
  by_cases full : total ≤ ord * mtu
  · rw [Nat.min_eq_right full, ite_eq_left rfl]
    apply Nat.le_antisymm _ most
    rw [Nat.div_le_iff_le_mul_add_pred pos]
    rw [Nat.mul_comm] at full
    omega
  · rw [Nat.min_eq_left (by omega), ite_eq_right (by omega), Nat.mul_div_cancel _ pos]

/-- The receiver has accepted packet `ord`. -/
def held (x : ReceiverState) (ord : Nat) : Bool := decide (ord < x.expectedOrd) || mem ord x.received

/-- **The bytes of all packets that the receiver has accepted**, each once. -/
def heldBytes (mtu total : Nat) (x : ReceiverState) : Nat :=
  (((List.range (totalPackets mtu total)).filter (held x)).map (sizeOfOrd mtu total)).sum

theorem sum_insert (f : Nat → Nat) (p p' : Nat → Bool) (a : Nat) (new : p a = false) (is : ∀ x, p' x = (p x || decide (x = a))) :
    ∀ l : List Nat, l.Nodup → a ∈ l → ((l.filter p').map f).sum = ((l.filter p).map f).sum + f a := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons x l ih =>
    intro nodup member
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    by_cases first : x = a
    · subst first
      have rest : l.filter p' = l.filter p := List.filter_congr fun y hy => by
        have : y ≠ x := fun e => out (e ▸ hy)
        simp [is, this]
      rw [List.filter_cons_of_pos (by simp [is]), List.filter_cons_of_neg (by simp [new]), rest, List.map_cons, List.sum_cons, Nat.add_comm]
    · have rest := ih nodup ((List.mem_cons.mp member).resolve_left (Ne.symm first))
      have same : p' x = p x := by simp [is, first]
      cases at_ : p x
      · rw [List.filter_cons_of_neg (by simp [same, at_]), List.filter_cons_of_neg (by simp [at_]), rest]
      · rw [List.filter_cons_of_pos (by rw [same, at_]), List.filter_cons_of_pos at_, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, rest, Nat.add_assoc]

/-- The packets of a flow have all its bytes. -/
theorem sum_sizes (mtu total : Nat) : ∀ n, ((List.range n).map (sizeOfOrd mtu total)).sum = min (n * mtu) total
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_sizes mtu total n, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sizeOfOrd]
    omega

theorem sum_filter_le (f : Nat → Nat) (p : Nat → Bool) (l : List Nat) : ((l.filter p).map f).sum ≤ (l.map f).sum :=
  ((List.filter_sublist (p := p) (l := l)).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **The receiver never counts more than the bytes of the flow.** -/
theorem held_le_total (mtu total : Nat) (x : ReceiverState) : heldBytes mtu total x ≤ total :=
  (sum_filter_le ..).trans (by rw [sum_sizes]; exact Nat.min_le_right _ _)

/-- **What one data packet does to the receiver of the specification.** The count grows by the packet if the packet is accepted, and
only then. No other packet becomes one that the receiver holds. The answer names this packet. -/
theorem arrives {c : SelectiveSpec.Config} {x : ReceiverState} {packet : LeanGuard.Days.Roce.DataArrival} {out : SelectiveSpec.ReceiverResult}
    (valid : SelectiveSpec.validReceiverState c x = true)
    (step : SelectiveSpec.onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets x packet = some out) :
    let ord := packet.psn / c.sender.mtuBytes
    packet.psn = SelectiveSpec.psnOfOrd c.sender.mtuBytes ord ∧ packet.bytes = sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord ∧
    heldBytes c.sender.mtuBytes c.sender.totalBytes out.state =
      NsccSpec.countRcvd (heldBytes c.sender.mtuBytes c.sender.totalBytes x) packet.bytes out.action ∧
    (∀ o, held out.state o = true → held x o = true ∨ o = ord) ∧
    (out.reply = none → ∀ n, NsccSpec.countRcvd n packet.bytes out.action = n) ∧
    ∀ a, out.reply = some a → a.triggerOrd = ord ∧ a.cackOrd = out.state.expectedOrd ∧
      a.cackPsn = SelectiveSpec.frontierBytes c.sender.mtuBytes c.sender.totalBytes out.state.expectedOrd ∧
      a.sackBaseOrd = SelectiveSpec.sackAnchor out.state.expectedOrd ord ∧ out.state.expectedOrd ≤ ord + c.reorderPackets ∧
      ord < out.state.expectedOrd + c.reorderPackets ∧
      out.state.expectedOrd ≤ totalPackets c.sender.mtuBytes c.sender.totalBytes := by
  dsimp only
  simp only [SelectiveSpec.validReceiverState, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨low, high⟩, sorted⟩, -⟩, -⟩ := valid
  unfold SelectiveSpec.onData at step
  by_cases ok_ : SelectiveSpec.validDataPacket c.sender.mtuBytes c.sender.totalBytes packet.psn packet.bytes = true
  swap
  · rw [Bool.eq_false_iff.mpr ok_] at step; simp at step
  simp only [ok_, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step
  simp only [SelectiveSpec.validDataPacket, Bool.and_eq_true, decide_eq_true_eq] at ok_
  obtain ⟨⟨⟨pos, inside⟩, aligned⟩, size⟩ := ok_
  have psn : packet.psn = SelectiveSpec.psnOfOrd c.sender.mtuBytes (packet.psn / c.sender.mtuBytes) := by
    have := Nat.div_add_mod packet.psn c.sender.mtuBytes
    rw [aligned, Nat.mul_comm] at this
    exact this.symm
  generalize packet.psn / c.sender.mtuBytes = ord at step size psn ⊢
  have below : ord < totalPackets c.sender.mtuBytes c.sender.totalBytes := by
    unfold totalPackets
    rw [Nat.lt_div_iff_mul_lt pos]
    rw [psn] at inside
    unfold SelectiveSpec.psnOfOrd at inside
    omega
  refine ⟨psn, size, ?_⟩
  by_cases h1 : ord ≥ x.expectedOrd + c.reorderPackets
  · rw [ite_eq_left h1] at step; cases step
    exact ⟨rfl, fun _ => .inl, fun _ _ => rfl, fun _ h => by cases h⟩
  rw [ite_eq_right h1] at step
  by_cases h2 : ord + c.reorderPackets < x.expectedOrd
  · rw [ite_eq_left h2] at step; cases step
    exact ⟨rfl, fun _ => .inl, fun _ _ => rfl, fun _ h => by cases h⟩
  rw [ite_eq_right h2] at step
  by_cases h3 : ord < x.expectedOrd
  · rw [ite_eq_left h3] at step; cases step
    exact ⟨rfl, fun _ => .inl, fun h => (by cases h), fun _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
  rw [ite_eq_right h3] at step
  by_cases h4 : mem ord x.received = true
  · rw [ite_eq_left h4] at step; cases step
    exact ⟨rfl, fun _ => .inl, fun h => (by cases h), fun _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
  rw [ite_eq_right h4] at step
  have new : held x ord = false := by simp [held, h3, h4]
  -- Both ways to accept a packet leave the receiver with what it had, and this packet.
  suffices ∀ y : ReceiverState, (∀ o, held y o = (held x o || decide (o = ord))) →
      heldBytes c.sender.mtuBytes c.sender.totalBytes y = heldBytes c.sender.mtuBytes c.sender.totalBytes x + packet.bytes ∧
      ∀ o, held y o = true → held x o = true ∨ o = ord by
    by_cases next : ord = x.expectedOrd
    · have closes := closePrefix_spec x.expectedOrd (max x.highOrd (ord + 1)) (SelectiveSpec.insertOrd ord x.received)
        (insertOrd_sorted ord sorted) (by omega)
      simp only [ite_eq_left next] at step
      generalize SelectiveSpec.closePrefix x.expectedOrd (max x.highOrd (ord + 1)) (SelectiveSpec.insertOrd ord x.received) = res at step closes
      obtain ⟨e, l⟩ := res
      obtain ⟨c1, c2, c3, -, -, c6⟩ := closes
      dsimp only at c1 c2 c3 c6 step
      cases step
      obtain ⟨t1, t2⟩ := this ⟨e, max x.highOrd (ord + 1), l⟩ (fun o => by
        simp only [held, c6]
        by_cases old : o < x.expectedOrd
        · simp [old, show o < e by omega]
        by_cases closed : o < e
        · have := c3 o ⟨by omega, closed⟩
          rw [mem_insertOrd] at this
          simp only [closed, old, decide_true, decide_false, Bool.true_or, Bool.false_or]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at this
          rcases this with h | h <;> simp [h]
        · simp only [closed, old, decide_false, Bool.false_or, show e ≤ o by omega, decide_true, Bool.true_and, mem_insertOrd]
          rw [Bool.or_comm])
      refine ⟨?_, t2, fun h => (by cases h), fun _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      rw [t1]; simp [NsccSpec.countRcvd]
    · simp only [next, ite_false] at step
      cases step
      obtain ⟨t1, t2⟩ := this ⟨x.expectedOrd, max x.highOrd (ord + 1), SelectiveSpec.insertOrd ord x.received⟩ (fun o => by
        simp only [held, mem_insertOrd]
        rw [Bool.or_assoc, Bool.or_comm (mem o x.received)])
      refine ⟨?_, t2, fun h => (by cases h), fun _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      rw [t1]; simp [NsccSpec.countRcvd]
  intro y is
  refine ⟨?_, fun o h => by simpa [is] using h⟩
  rw [size]
  exact sum_insert _ _ _ ord new is _ List.nodup_range (List.mem_range.mpr below)

/-! ## The ACK -/

/-- **What an ACK is about:** a copy of a data packet that left at `sent`, a repair if `again`, arrived at `arrived`. With it the receiver
has accepted `counted` bytes, and selective recovery answers with `ack`. -/
structure Trip where
  ack : SelectiveAck
  sent : Nat
  again : Bool
  arrived : Nat
  counted : Nat

/-- The packet that arrived. -/
def Trip.ord (t : Trip) : Nat := t.ack.triggerOrd

/-- What the sender reads out of an ACK of this trip that left at `left`. -/
structure Trip.Reads (t : Trip) (left units : Nat) (again : Bool) (time trigger : Nat) : Prop where
  units : units = NsccSpec.rcvdUnits t.counted
  again : again = t.again
  /-- The send time of this copy, plus the time that the ACK waited at its host. -/
  time : time = t.sent + (left - t.arrived)
  trigger : trigger = t.ord

/-- **The ACK that the receiver has made and that has not left.** Its time is that of the data packet on its way. The other facts are the
bounds with which the words of the wire hold their values. -/
def AckWaits (mtu total : U64) (t : Trip) (hdr : nscc.RoceNsccAckHeader) : Prop :=
  ∃ (reply : RoceSelectiveAckHeader) (expected rcvd way : U64),
    nscc.RoceNsccAckHeader.new reply expected rcvd way t.again = ok hdr ∧ rcvd.val = t.counted ∧
    t.sent ≤ t.arrived ∧ way.val = t.arrived - t.sent ∧ ackMatches expected.val reply t.ack ∧
    t.ack.cackPsn = SelectiveSpec.frontierBytes mtu.val total.val expected.val ∧
    t.ack.sackBaseOrd = SelectiveSpec.sackAnchor expected.val t.ord ∧ 0 < mtu.val ∧
    expected.val ≤ totalPackets mtu.val total.val ∧ expected.val < 4294967296 ∧ NsccSpec.rcvdUnits rcvd.val < 4294967296 ∧
    expected.val ≤ t.ord + 32640 ∧ t.ord < expected.val + 32640

/-- All results of a call have a property. -/
def All {α : Type} (run : Result α) (P : α → Prop) : Prop := ∀ a, run = ok a → P a

theorem All.pure {α : Type} {P : α → Prop} {b : α} (h : P b) : All (ok b) P := fun _ e => same e ▸ h

theorem All.bind {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : ∀ a, All (f a) P) : All (m >>= f) P := fun _ e => by
  obtain ⟨a, -, e⟩ := ran e
  exact h a _ e

theorem All.either {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {m n : Result α} (yes : All m P) (no : All n P) :
    All (if c then m else n) P := by
  split
  · exact yes
  · exact no

/-- A data packet changes only what the receiver holds. -/
theorem receive_keeps {p p' : RoceSelectiveReceiverState} {psn size : U64} {ce : Bool} {o : Option roce_selective.SelectiveReceiveOutcome}
    (run : roce_selective.receive_selective p psn size ce = ok (o, p')) :
    p' = { p with expected_ord := p'.expected_ord, expected_psn := p'.expected_psn, high_ord := p'.high_ord, received := p'.received } := by
  refine (?_ : All _ fun v : Option roce_selective.SelectiveReceiveOutcome × RoceSelectiveReceiverState =>
    v.2 = { p with expected_ord := v.2.expected_ord, expected_psn := v.2.expected_psn, high_ord := v.2.high_ord, received := v.2.received }) _ run
  clear run
  unfold roce_selective.receive_selective
  repeat' first
    | refine All.bind fun _ => ?_
    | exact All.pure rfl
    | refine All.either ?_ ?_

theorem wakes_a_transmitter {idle pending ready after : Bool}
    (first : (if idle = true then ok (decide ¬pending = true) else ok false : Result Bool) = ok ready)
    (second : (if ready = true then ok true else ok pending : Result Bool) = ok after) :
    ready = (idle && !pending) ∧ after = (pending || ready) := by
  cases idle <;> cases pending <;> simp at first <;> subst first <;> simp at second <;> subst second <;> exact ⟨rfl, rfl⟩

/-- **The receiver of a pair with NSCC.** The validator gives all four at the start (`Checked.hears`), and each data packet keeps
them (`answers`). -/
structure Receiver (p : RoceSelectiveReceiverState) (count : U64) : Prop where
  inv : ReceiverInv p
  /-- The counter of the row has the bytes of the packets that the receiver holds. -/
  count : count.val = heldBytes p.mtu_bytes.val p.total_bytes.val (receiverState p)
  /-- `nscc::admits`: the numbers of the packets and the units fit into the fields of the ACK. -/
  packets : totalPackets p.mtu_bytes.val p.total_bytes.val ≤ 4294967295
  units : NsccSpec.rcvdUnits p.total_bytes.val < 4294967296

theorem units_mono {a b : Nat} (h : a ≤ b) : NsccSpec.rcvdUnits a ≤ NsccSpec.rcvdUnits b :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

/-- **A data packet at the receiver of a pair with NSCC.** The two calls are those of the host: `arrive` places the packet, and `answer`
counts it and makes the ACK. The step is `onData` with `countRcvd`. If the specification answers, the packet that leaves is an ACK
that waits for the link (`AckWaits`), about this copy of the packet. -/
theorem answers {node : event.NodeId} {nodes : U64} {key : event.EventKey} {packet : PacketDescriptor} {header : RoceDataHeader}
    {p p' : RoceSelectiveReceiverState} {count received next sourced received' next' sourced' : U64} {counted : Option U64}
    {idle pending full ready pending' : Bool} {arrival : scalar.selective.SelectiveArrival}
    {feedback : Option scalar.selective.SelectiveFeedback} {trace : Option mechanism_trace.MechanismTransitionRecord}
    (h : Receiver p count) (data : packet.kind = .RoceData header)
    (arrive : scalar.selective.arrive p packet header = ok (.Ok arrival, p'))
    (answer : scalar.selective.answer node nodes key packet header p' arrival (some count) received next sourced idle pending full =
      ok (.Ok (feedback, ready, trace), counted, received', next', sourced', pending')) :
    ∃ count' out, counted = some count' ∧ Receiver p' count' ∧
      SelectiveSpec.onData p.mtu_bytes.val p.total_bytes.val p.reorder_packets.val (receiverState p)
        ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
      receiverState p' = out.state ∧ count'.val = NsccSpec.countRcvd count.val packet.size_bytes.val out.action ∧
      p' = { p with expected_ord := p'.expected_ord, expected_psn := p'.expected_psn, high_ord := p'.high_ord, received := p'.received } ∧
      received'.val = received.val + 1 ∧
      match out.reply, feedback with
      | none, none => ready = false ∧ next' = next ∧ sourced' = sourced ∧ pending' = pending
      | some ack, some f => ∃ hdr, f.kind = .RoceNsccAck hdr ∧ f.bytes = p.ack_size_bytes ∧
          RoceProof.freshPayload node nodes next sourced f.payload next' sourced' ∧ ready = (idle && !pending) ∧
          pending' = (pending || ready) ∧ ack.triggerOrd = header.psn.val / p.mtu_bytes.val ∧
          AckWaits p.mtu_bytes p.total_bytes ⟨ack, header.sent_time_ns.val, header.retransmission, key.time_ns.val, count'.val⟩ hdr
      | _, _ => False := by
  obtain ⟨inv, count_, packets, units⟩ := h
  -- `arrive` is `onData`.
  unfold scalar.selective.arrive at arrive
  obtain ⟨_, -, arrive⟩ := ran arrive
  obtain ⟨point, code, arrive⟩ := ran arrive
  obtain ⟨ce, mark, arrive⟩ := ran arrive
  obtain ⟨⟨o, p₁⟩, receive, arrive⟩ := ran arrive
  obtain rfl : packet.ecn_marked = ce := by
    unfold image.PacketDescriptor.ecn_codepoint at code
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.travels_forward, image.PacketKind.is_data] at code <;> subst code <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using mark
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at arrive
  | some o =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at arrive
  have both := same arrive
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at both
  obtain ⟨rfl, rfl⟩ := both
  clear arrive code mark
  have keeps := receive_keeps receive
  have mtu : p₁.mtu_bytes = p.mtu_bytes := by rw [keeps]
  have total : p₁.total_bytes = p.total_bytes := by rw [keeps]
  have size : p₁.ack_size_bytes = p.ack_size_bytes := by rw [keeps]
  let c : SelectiveSpec.Config := ⟨⟨p.mtu_bytes.val, p.total_bytes.val, 0, 0, false, 0, 0, .none⟩, 0, p.reorder_packets.val, 0⟩
  obtain ⟨out, p₂, run, spec⟩ := receive_selective_refines (c := c) rfl rfl rfl inv header.psn packet.size_bytes packet.ecn_marked
  have both := same (receive.symm.trans run)
  simp only [Prod.mk.injEq] at both
  obtain ⟨rfl, rfl⟩ := both
  clear receive run
  split at spec
  · rename_i no; cases no
  swap
  · exact spec.elim
  rename_i res out step is
  obtain rfl := Option.some.inj is
  clear is
  obtain ⟨inv', -, state, action, -, reply⟩ := spec
  have valid := validReceiverState_of_ReceiverInv (c := c) rfl rfl rfl inv
  obtain ⟨-, one, grows, -, drops, about⟩ := arrives valid step
  have reorder := inv.2.2.2.1
  have mtuPos := inv.1
  -- The count.
  have fits : count.val + packet.size_bytes.val < 18446744073709551616 := by
    have h1 : count.val ≤ p.total_bytes.val := count_ ▸ held_le_total ..
    have h2 : packet.size_bytes.val ≤ p.total_bytes.val := by
      change packet.size_bytes.val = sizeOfOrd _ _ _ at one
      rw [one]
      exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
    unfold NsccSpec.rcvdUnits at units
    omega
  obtain ⟨count', add, value⟩ := NsccProof.count_received_refines count packet.size_bytes o.action fits
  have action' : NsccProof.actionOf o.action = res.action := by rw [← action]; rfl
  rw [action'] at value
  have held' : count'.val = heldBytes p₁.mtu_bytes.val p₁.total_bytes.val (receiverState p₁) := by
    rw [value, count_, mtu, total, state]
    exact grows.symm
  have good : Receiver p₁ count' := ⟨inv', held', by rw [mtu, total]; exact packets, by rw [total]; exact units⟩
  have most : count'.val ≤ p.total_bytes.val := by rw [held', total]; exact held_le_total ..
  -- The answer.
  unfold scalar.selective.answer at answer
  obtain ⟨more, checked, answer⟩ := ran answer
  cases more with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at answer
  | some all =>
  have grown : all.val = received.val + 1 := by
    have v := U64.checked_add_bv_spec received 1#u64
    rw [show U64.checked_add received 1#u64 = some all from same checked] at v
    simpa using v.2.1
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at answer
  obtain ⟨_, -, answer⟩ := ran answer
  obtain ⟨_, -, answer⟩ := ran answer
  cases made : o.reply with
  | none =>
    rw [made] at reply answer
    have silent : res.reply = none := by
      cases at_ : res.reply with
      | none => rfl
      | some => rw [at_] at reply; exact reply.elim
    have result : feedback = none ∧ ready = false ∧ counted = some count ∧ all = received' ∧ next = next' ∧ sourced = sourced' ∧
        pending = pending' := by
      by_cases f : full = true
      · simp only [f, ite_true] at answer
        obtain ⟨_, -, answer⟩ := ran answer
        have is := same answer
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at is
        obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl, rfl, rfl, rfl⟩ := is
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [f] at answer
        have is := same answer
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at is
        obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl, rfl, rfl, rfl⟩ := is
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := result
    obtain rfl : count' = count := UScalar.eq_of_val_eq (value.trans (drops silent _))
    refine ⟨count', res, rfl, good, step, state, value, keeps, grown, ?_⟩
    rw [silent]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some head =>
    rw [made] at reply answer
    obtain ⟨ack, said⟩ : ∃ ack, res.reply = some ack := by
      cases at_ : res.reply with
      | some a => exact ⟨a, rfl⟩
      | none => rw [at_] at reply; exact reply.elim
    rw [said] at reply
    obtain ⟨trigger, frontier, psn, anchor, near1, near2, inside⟩ := about ack said
    obtain ⟨⟨r₁, n₁, s₁⟩, issue, answer⟩ := ran answer
    cases r₁ with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at answer
    | Ok id =>
    have fresh : RoceProof.freshPayload node nodes next sourced id n₁ s₁ := RoceProof.allocated issue
    simp only [uncurry, bind_ok] at answer
    obtain ⟨wakes, woken, answer⟩ := ran answer
    obtain ⟨waits, waited, answer⟩ := ran answer
    obtain ⟨⟨k₁, q₁, h₁, kind, back⟩, body, answer⟩ := ran answer
    obtain ⟨count₂, add₂, body⟩ := ran body
    obtain rfl := same (add.symm.trans add₂)
    obtain ⟨way, took, body⟩ := ran body
    obtain ⟨hdr, new_, body⟩ := ran body
    have is := same body
    simp only [Prod.mk.injEq] at is
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
    obtain ⟨order, way_⟩ := less took
    have result : feedback = some ⟨id, p₁.ack_size_bytes, .RoceNsccAck hdr⟩ ∧ ready = wakes ∧ counted = some count' ∧ all = received' ∧
        n₁ = next' ∧ s₁ = sourced' ∧ waits = pending' := by
      by_cases f : full = true
      · simp only [f, ite_true] at answer
        obtain ⟨_, -, answer⟩ := ran answer
        have is := same answer
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at is
        obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl, rfl, rfl, rfl⟩ := is
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [f] at answer
        have is := same answer
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at is
        obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl, rfl, rfl, rfl⟩ := is
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := result
    refine ⟨count', res, rfl, good, step, state, value, keeps, grown, ?_⟩
    rw [said]
    have expected : res.state.expectedOrd = p₁.expected_ord.val := by rw [← state]; rfl
    rw [expected] at reply frontier psn anchor near1 near2 inside
    change _ ≤ _ + p.reorder_packets.val at near1
    change _ < _ + p.reorder_packets.val at near2
    have reorder' : p.reorder_packets.val ≤ 32640 := reorder
    rw [← trigger] at near1 near2
    refine ⟨hdr, rfl, size, fresh, ?_, ?_, trigger, head, p₁.expected_ord, count', way, new_, rfl, order, way_, reply, psn,
      by rw [anchor, ← trigger]; rfl, mtuPos, inside, ?_, ?_, ?_, ?_⟩
    · exact (wakes_a_transmitter woken waited).1
    · exact (wakes_a_transmitter woken waited).2
    · exact Nat.lt_of_le_of_lt inside (Nat.lt_succ_of_le packets)
    · exact Nat.lt_of_le_of_lt (units_mono most) units
    · show _ ≤ ack.triggerOrd + _
      omega
    · show ack.triggerOrd < _
      omega

/-- The ACK of selective recovery that a header stands for, at a sender with this MTU and size. -/
def sackOf (mtu total : Nat) (reply : RoceSelectiveAckHeader) : SelectiveAck :=
  let cack := SelectiveSpec.ordOfFrontier mtu total reply.acknowledgment.val
  { cackOrd := cack
    cackPsn := reply.acknowledgment.val
    triggerOrd := (cack + reply.trigger_offset.val : Int).toNat
    sackBaseOrd := cack + reply.sack_offset.val
    sackBitmap := reply.sack_bitmap.val
    ceEcho := reply.ce_echo }

/-- What this ACK says to the sender: the ACK of selective recovery as the receiver meant it, the bytes counted, the time at the host,
and the flag of the copy. -/
def Trip.packet (t : Trip) (left : Nat) : NsccSpec.AckPacket :=
  { sack := t.ack, rcvdUnits := NsccSpec.rcvdUnits t.counted, serviceNs := left - t.arrived, retx := t.again }

/-- **The ACK that left its host at `left`.** The header says what `Trip.packet` has, and its time is the send time of the data packet
plus the time that the ACK waited. `reply` is the part for selective recovery. -/
def AckLeft (mtu total : U64) (t : Trip) (left : Nat) (hdr : nscc.RoceNsccAckHeader) (reply : RoceSelectiveAckHeader) : Prop :=
  nscc.RoceNsccAckHeader.selective hdr mtu total = ok reply ∧ sackOf mtu.val total.val reply = t.ack ∧ t.arrived ≤ left ∧
  ∃ time trigger : U64, NsccProof.Says hdr (t.packet left) time trigger ∧ t.Reads left hdr.rcvd_units.val t.again time.val trigger.val

/-- **The stamp at departure.** The host writes the stamp when the ACK gets the link, and never refuses it. The ACK then says all that
`AckLeft` has. `later`: an ACK does not leave before it is made. `early`: the run ends before the last time that NSCC admits. -/
theorem AckWaits.departure {mtu total now : U64} {t : Trip} {hdr : nscc.RoceNsccAckHeader} (h : AckWaits mtu total t hdr)
    (later : t.arrived ≤ now.val) (early : now.val ≤ NsccProof.maxTimeNs) :
    ∃ hdr' reply, nscc.RoceNsccAckHeader.depart hdr now = ok (some hdr') ∧ AckLeft mtu total t now.val hdr' reply := by
  obtain ⟨reply, expected, rcvd, way, made, counted, order, is, ⟨m1, m2, m3, m4, m5, m6⟩, frontier, anchor, mtuPos, most, ordTop, unitTop,
    near1, near2⟩ := h
  unfold Trip.ord at near1 near2 anchor
  obtain ⟨a, b, time, o, e1, e2, -, -, e3, v3, v4, e5, e6, e7, v7, e8⟩ := NsccProof.ack_carries reply expected rcvd way now mtu total t.again
    t.sent t.arrived ordTop unitTop order later early is (by omega) (by omega) mtuPos (m2.trans frontier)
    (by rw [← m3, Int.toNat_natCast, ← m4]; exact anchor)
  obtain rfl := CardProof.same (made.symm.trans e1)
  have cack : SelectiveSpec.ordOfFrontier mtu.val total.val reply.acknowledgment.val = expected.val := by
    rw [m2, frontier]
    exact ord_of_frontier mtuPos most
  have sack : sackOf mtu.val total.val reply = t.ack := by
    unfold sackOf
    rw [cack]
    cases at_ : t.ack
    simp only [at_] at m1 m2 m3 m4 m5 m6
    simp only [SelectiveAck.mk.injEq]
    exact ⟨m1.symm, m2, by omega, m4.symm, m5, m6⟩
  refine ⟨b, reply, e2, e8, sack, later, time, o, ⟨by rw [v4, counted]; rfl, e5.trans (by rw [m6]; rfl), e6, e3, e7, ?_⟩, ⟨by rw [v4, counted], rfl, v3, ?_⟩⟩
  · show o.val = t.ack.triggerOrd
    omega
  · show o.val = t.ack.triggerOrd
    omega

/-- An observed successful departure returns this stamped header and reply. -/
theorem AckWaits.leaves {mtu total now : U64} {t : Trip} {hdr : nscc.RoceNsccAckHeader} (h : AckWaits mtu total t hdr)
    {out : Option nscc.RoceNsccAckHeader} (later : t.arrived ≤ now.val) (early : now.val ≤ NsccProof.maxTimeNs)
    (run : nscc.RoceNsccAckHeader.depart hdr now = ok out) :
    ∃ hdr' reply, out = some hdr' ∧ AckLeft mtu total t now.val hdr' reply := by
  obtain ⟨hdr', reply, sent, words⟩ := h.departure later early
  exact ⟨hdr', reply, same (run.symm.trans sent), words⟩

/-! ## The NACK for a trimmed packet -/

/-- **The switch leaves the three words that name the copy**: the first byte, the send time and the flag. -/
theorem trimmed_keeps {d : RoceDataHeader} {last : Bool} {h : RoceTrimmedHeader} (run : trim.trimmed_header d last = ok h) :
    h.psn = d.psn ∧ h.sent_time_ns = d.sent_time_ns ∧ h.retransmission = d.retransmission := by
  cases same run
  exact ⟨rfl, rfl, rfl⟩

/-- **The receiver echoes the copy that was cut.** A trimmed packet does not change the receiver. If there is an answer, it is the NACK with
the first byte, the send time and the flag of what arrived. -/
theorem trimmed_answers {state next : HostState} {node : event.NodeId} {count : U64} {packet : PacketDescriptor} {h : RoceTrimmedHeader}
    {p : RoceSelectiveReceiverState} {counted : Option U64} {answer : Option (PacketDescriptor × Bool)}
    {back : Option (RoceSelectiveReceiverState × Option U64) → Option roce_selective.HostSelectiveRoceState}
    (small : p.mtu_bytes.val < 2 ^ 32)
    (lookup : scalar.selective.find_receiver_mut state.roce_selective packet.flow = ok (some (p, counted), back))
    (run : scalar.selective.trimmed_reply state node count packet h = ok (.Ok answer, next)) :
    next.roce_selective = state.roce_selective ∧
    ∀ reply wake, answer = some (reply, wake) → ∃ nack, reply.kind = .RoceSelectiveNack nack ∧
      nack.acknowledgment.val = h.psn.val ∧ nack.echoed_sent_time_ns = h.sent_time_ns ∧ nack.retransmission = h.retransmission := by
  obtain ⟨rows, out, step, -, -, both⟩ := SelectiveProof.trimmed_reply_refines state next node count packet h none p small counted back
    lookup answer run
  refine ⟨rows, fun reply wake is => ?_⟩
  subst is
  cases said : out.reply with
  | none => rw [said] at both; exact both.elim
  | some n =>
  rw [said] at both
  obtain ⟨nack, tells, -, echo, -, is, -⟩ := both
  refine ⟨nack, by rw [is], tells.psn.trans ?_, echo, tells.retransmission.trans ?_⟩ <;>
  · unfold TrimSpec.onTrimmed at step
    split at step
    · cases step
    cases step
    dsimp only at said
    split at said
    · cases said
    cases said
    rfl

end DispatchProof.OnSpec.Nscc
