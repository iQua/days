import Proof.Dispatch.HostChoice

/-! # What a service does at a host

The network card of a host takes its choice in small steps (`executor/src/scalar/host.rs`). `host_choice` spends the
ready token and asks the card. `next_round` starts the round again after a packet of the queue. `host_service` takes
the packet off the queue and pays for it. Each lemma here reads one step off a successful call: only this host
changes. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm
open CardSpec (Choice)

/-! ## The specification -/

/-- The position of the packet that leaves the queue, if the card takes the queue. -/
def picked (kept : Kept) (seen : List Seen) : Option Nat :=
  if takes kept.net kept.state seen = some .queue then firstOf kept.net kept.state.pfc seen else none

/-- The credits left after a packet: a partly used unit is spent whole. -/
def pay (credit : image.CreditEgressState) (packet : Seen) : image.CreditEgressState :=
  match packet with
  | none => credit
  | some p => { credit with available_credits :=
      ⟨BitVec.ofNat _ (credit.available_credits.val - CreditSpec.cost credit.unit_bytes.val p.2.size_bytes.val)⟩ }

/-- The link's flow control after a packet leaves: only credits change. -/
def bill (packet : Seen) : Option image.HostLinkExtra → Option image.HostLinkExtra
  | some (.Credit credit) => some (.Credit (pay credit packet))
  | some (.CreditHpcc credit hpcc) => some (.CreditHpcc (pay credit packet) hpcc)
  | extra => extra

def billed (packet : Seen) (port : Option image.HostPfcState) : Option image.HostPfcState :=
  port.map fun link => { link with extra := bill packet link.extra }

/-- After a packet of the queue the round starts again. A control packet does not change the round. -/
def rounded (packet : Seen) (port : Option image.HostPfcState) : Option image.HostPfcState :=
  port.map fun link => if packet.any (control ·.2.kind) then link else { link with next := 0#usize }

/-- HPCC's records do not matter for the credits, and paying keeps them. -/
theorem billed_unrecorded (packet : Seen) (port : Option image.HostPfcState) :
    billed packet (unrecorded port) = unrecorded (billed packet port) := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

theorem billed_records (packet : Seen) (port : Option image.HostPfcState) :
    recordsOf (billed packet port) = recordsOf port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

theorem rounded_unrecorded (packet : Seen) (port : Option image.HostPfcState) :
    rounded packet (unrecorded port) = unrecorded (rounded packet port) := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> simp only [rounded, unrecorded, Option.map_some, Option.map_none] <;>
    split <;> rfl

theorem rounded_records (packet : Seen) (port : Option image.HostPfcState) :
    recordsOf (rounded packet port) = recordsOf port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> simp only [rounded, Option.map_some, Option.map_none] <;> split <;> rfl

/-! ## One step at a host -/

/-- The fields that no step here writes, and the one host that it does. -/
structure Framed (x y : Rust) (slot : Usize) (s s' : image.HostState) : Prop where
  read : (states x.hosts)[slot.val]? = some s
  states : states y.hosts = (states x.hosts).set slot.val s'
  indices : layout y.hosts = layout x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  switches : y.switch_states = x.switch_states
  bytes : y.switch_queue_bytes = x.switch_queue_bytes
  orders : y.switch_pfc_orders = x.switch_pfc_orders
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  choices : y.spray = x.spray
  calm : Calm x y
  silent : ledger y = ledger x

variable {x y z : Rust} {slot : Usize} {s t u : image.HostState}

/-- Two steps at one host. -/
theorem Framed.trans (F : Framed x y slot s t) (G : Framed y z slot t u) : Framed x z slot s u where
  read := F.read
  states := by rw [G.states, F.states, List.set_set]
  indices := G.indices.trans F.indices
  segments := G.segments.trans F.segments
  switches := G.switches.trans F.switches
  bytes := G.bytes.trans F.bytes
  orders := G.orders.trans F.orders
  timers := G.timers.trans F.timers
  whole := G.whole.trans F.whole
  net := G.net.trans F.net
  choices := G.choices.trans F.choices
  calm := ⟨G.calm.1.trans F.calm.1, G.calm.2.trans F.calm.2, G.calm.3.trans F.calm.3⟩
  silent := G.silent.trans F.silent

/-- The host after the step. -/
theorem Framed.now (F : Framed x y slot s t) : (HostArm.states y.hosts)[slot.val]? = some t := by
  rw [F.states, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.read).1]

/-- A call that borrows the host `slot` and gives back `t`. -/
theorem borrowed {back} {i : stage_index.HostStageSlot}
    (enter : scalar.HostStore.entry_mut x.hosts slot = ok (some (s, i), back)) (t : image.HostState) :
    Framed x { x with hosts := back (some (t, i)) } slot s t := by
  have E := entered enter
  exact {
    read := E.state, states := E.stored _ _, indices := E.kept _
    segments := rfl, switches := rfl, bytes := rfl, orders := rfl, timers := rfl
    whole := rfl, net := rfl, choices := rfl, calm := ⟨rfl, rfl, E.formed _ _⟩, silent := rfl }

/-! ## The steps -/

/-- **The token is spent, and the card chooses.** -/
theorem chosen_at {node : image.NodeDescriptor} {o : Option card.Choice}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (seats : ∀ s link, (HostArm.states x.hosts)[slot.val]? = some s → s.pfc = some link → Orderly link s.generators.val.length)
    (run : host.TransitionState.host_choice x node slot = ok (.Ok o, y)) :
    ∃ s, s.in_service = none ∧ y.packets = x.packets ∧ Framed x y slot s { s with tx_ready_pending := false } ∧
      o.map choice = takes x.image s (seenOf x s.queue.contents) ∧
      (∀ i id, o = some (.Queue i id) → firstOf x.image s.pfc (seenOf x s.queue.contents) = some i.val ∧
        s.queue.contents[i.val]? = some id) ∧
      ∀ place c, o = some (.Sender place c) → ∃ link, s.pfc = some link ∧ ∃ k : CardSpec.Class, c.val = k.val ∧
        place.val ∈ (card link).waiting k := by
  unfold host.TransitionState.host_choice at run
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨e, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  dsimp only [uncurry] at run
  cases busy : s.in_service with
  | some _ => rw [busy] at run; cases same run
  | none =>
  rw [show core.option.Option.is_some s.in_service = false by rw [busy]; rfl] at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨r, sends, run⟩ := bound run
  cases same run
  have E := entered enter
  exact ⟨s, busy, rfl, borrowed enter _, sends_refines (s := { s with tx_ready_pending := false }) store
    (by funext id; rfl) (fun f k => rfl) (fun link is => seats s link E.state is) sends⟩

/-- **After a packet of the queue the round starts again.** -/
theorem round_at {node : image.NodeDescriptor} {payload : event.PayloadId}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : host.TransitionState.next_round x node slot payload = ok (.Ok (), y)) :
    ∃ s, y.packets = x.packets ∧ Framed x y slot s { s with pfc := rounded (seenAt x payload) s.pfc } := by
  unfold host.TransitionState.next_round at run
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨e, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  dsimp only [uncurry] at run
  have unchanged : rounded (seenAt x payload) s.pfc = s.pfc →
      Framed x { x with hosts := back (some (s, i)) } slot s { s with pfc := rounded (seenAt x payload) s.pfc } := by
    intro eq
    rw [eq]; exact borrowed enter s
  cases port : s.pfc with
  | none =>
    rw [port] at run
    cases same run
    exact ⟨s, rfl, port ▸ unchanged (by rw [port]; rfl)⟩
  | some link =>
  rw [port] at run
  dsimp only [uncurry] at run
  split at run
  · obtain ⟨r, read, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok d =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read store read
    obtain ⟨b, kind, run⟩ := bound run
    have shown : (seenAt x payload).any (control ·.2.kind) = b := by
      simp only [seenAt, stored, Option.map_some, Option.any_some]; exact control_kind kind
    cases b with
    | true =>
      cases same run
      exact ⟨s, rfl, port ▸ unchanged (by rw [port, rounded, Option.map_some, shown]; rfl)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      cases same run
      refine ⟨s, rfl, ?_⟩
      rw [rounded, port, Option.map_some, shown]
      exact borrowed enter _
  · next zero =>
    cases same run
    have zero : link.next = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
    refine ⟨s, rfl, port ▸ unchanged ?_⟩
    rw [port, rounded, Option.map_some]
    split
    · rfl
    · rw [← zero]

/-- **The packet at `position` leaves the queue, and the host pays for it.** -/
theorem service_at {node : image.NodeDescriptor} {position : Usize} {egress : event.LinkId} {id : event.PayloadId}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : host.TransitionState.host_service x node slot position = ok (.Ok (egress, id), y)) :
    ∃ s q, y.packets = x.packets ∧ s.queue.contents[position.val]? = some id ∧
      q.contents = s.queue.contents.eraseIdx position.val ∧ egress = s.egress_link ∧
      Framed x y slot s { s with queue := q, in_service := some id, pfc := billed (seenAt x id) s.pfc } := by
  unfold host.TransitionState.host_service at run
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨e, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  dsimp only [uncurry] at run
  obtain ⟨⟨o1, q⟩, taken, run⟩ := bound run
  cases o1 with
  | none => cases same run
  | some payload =>
  -- The packet leaves the queue.
  have left : s.queue.contents[position.val]? = some payload ∧ q.contents = s.queue.contents.eraseIdx position.val := by
    unfold host.take at taken
    split at taken
    · next zero =>
      subst zero
      simp only [alloc.collections.vec_deque.VecDeque.pop_front, ok.injEq, Prod.mk.injEq] at taken
      refine ⟨by rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?]; exact taken.1, ?_⟩
      rw [← taken.2]; exact List.eraseIdx_zero.symm
    · cases found : s.queue.contents[position.val]? with
      | none => simp [alloc.collections.vec_deque.VecDeque.remove, found] at taken
      | some _ =>
        simp only [alloc.collections.vec_deque.VecDeque.remove, found] at taken
        cases same taken
        exact ⟨rfl, rfl⟩
  dsimp only [uncurry] at run
  obtain ⟨⟨r, port⟩, paid, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  cases same run
  refine ⟨s, q, rfl, left.1, left.2, rfl, ?_⟩
  -- The credits.
  suffices port = billed (seenAt x id) s.pfc by subst this; exact borrowed enter _
  unfold credit.spend at paid
  cases control : s.pfc with
  | none => rw [control] at paid; cases same paid; rfl
  | some link =>
  rw [control] at paid
  dsimp only [uncurry] at paid
  obtain ⟨⟨o, back⟩, lent, paid⟩ := bound paid
  -- What the packet costs.
  have charge : ∀ {money : image.CreditEgressState}, o = some money →
      port = some (back (some (pay money (seenAt x id)))) := by
    rintro money rfl
    dsimp only [uncurry] at paid
    obtain ⟨r, read, paid⟩ := bound paid
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at paid
    | Ok d =>
    obtain ⟨cf, again, paid⟩ := bound paid
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read store read
    obtain ⟨n, units, paid⟩ := bound paid
    simp only [lift, bind_ok] at paid
    have sub := U64.checked_sub_bv_spec money.available_credits n
    cases rest : U64.checked_sub money.available_credits n with
    | none => rw [rest] at paid; cases same paid
    | some new =>
    rw [rest] at sub paid
    obtain ⟨_, rfl⟩ := Prod.mk.inj (same paid)
    have seen : seenAt x id = some (e.sourceTime, { e.descriptor with ecn_marked := false }) := by
      simp [seenAt, stored, resident, Resident.seen]
    simp only [pay, seen, Option.some.injEq]
    congr 3
    refine UScalar.eq_of_val_eq ?_
    have value := CreditProof.egress_cost units
    have less := money.available_credits.hBounds
    change new.val = (BitVec.ofNat _ _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at less ⊢; omega), ← value]
    exact sub.2.1
  obtain ⟨a, b, extra, c⟩ := link
  unfold image.HostPfcState.credit_state_mut at lent
  rcases extra with _ | (money | _ | ⟨money, _⟩) <;> cases same lent
  · cases same paid; rfl
  · rw [charge rfl]; rfl
  · cases same paid; rfl
  · rw [charge rfl]; rfl

end DispatchProof.HostArm
