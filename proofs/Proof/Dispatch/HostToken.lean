import Proof.Dispatch.HostAsk
import Proof.Dispatch.Facts

/-! # The token that a host sends itself

Every call after which a sender may have to wait for the card, or a class of the host may be open again, ends with
`ask_card`. It asks the card whether it would take somebody, and if so the host sends itself one ready event. `tokenOf`
says which packet the event names, and `ask_at` that the shipped call does this and nothing else. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.scalar
open Model Completion SwitchArm

variable {x y : Rust}

/-- The packet of the timers of a sender. A token for the sender names it. -/
def timerOf (g : image.FlowGeneratorState) : Option event.PayloadId :=
  match g.kind with
  | .Roce r => some r.pacing_timer_payload
  | .Hpcc q => some q.pacing_timer_payload
  | .Swift q => some q.pacing_timer_payload
  | .Falcon h => some h.pacing_timer_payload
  | _ => none

private theorem timer_read {g : image.FlowGeneratorState} {o : Option event.PayloadId} (run : card.token g = ok o) :
    o = timerOf g := by
  unfold card.token at run
  unfold timerOf
  cases kind : g.kind <;> rw [kind] at run <;> exact (same run).symm

/-- A sender that waits for the card has such a packet. -/
theorem waits_timer {g : image.FlowGeneratorState} (waits : card.waits g = ok true) : ∃ t, timerOf g = some t := by
  unfold card.waits at waits
  unfold timerOf
  cases kind : g.kind <;> rw [kind] at waits <;> first | exact ⟨_, rfl⟩ | cases same waits

/-- **The packet that the next token of the host names**, if the host sends one: the packet of the queue that may leave,
    or the timer packet of the sender that the card takes. `busy` is the packet in service, and `wake` says that a token
    is on its way. In both cases the host does not ask. -/
def tokenOf (busy : Option Nat) (wake : Bool) (net : image.SimulationImage) (s : image.HostState) (seen : List Seen)
    (queue : List Nat) : Option Nat :=
  if busy.isNone && !wake then
    (takes net s seen).bind fun
      | .queue => (firstOf net s.pfc seen).bind (queue[·]?)
      | .sender p => (s.generators.val[p]?).bind fun g => (timerOf g).map (·.val)
  else none

theorem tokenOf_erase (busy : Option Nat) (wake : Bool) (net : image.SimulationImage) (s : image.HostState) (seen : List Seen)
    (queue : List Nat) : tokenOf busy wake net (erase s) seen queue = tokenOf busy wake net s seen queue := by
  unfold tokenOf
  rw [takes_erase]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pfc, _, _, _, _, _⟩ := s
  rcases pfc with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

/-- The card of a host is in order, if no sender is lost at it. -/
theorem Attended.orderly {net : image.SimulationImage} {s : image.HostState}
    (old : Attended net s.generators.val (waitingOf s.pfc)) (turns : turnsOf s.generators.val.length s.pfc = true) :
    ∀ link, s.pfc = some link → Orderly link s.generators.val.length := by
  intro link port
  simp only [waitingOf, turnsOf, port, Option.map_some, Option.all_some, decide_eq_true_eq] at old turns
  refine ⟨old.1, fun k p waits => ?_, turns⟩
  obtain ⟨g, at', _⟩ := (old.2 k p).mp (by simpa [card] using waits)
  exact (List.getElem?_eq_some_iff.mp at').1

/-- **`ask_card` sends at most one token**, that of `tokenOf`, and changes nothing else. -/
theorem ask_at {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (owner : node.id = parent.target)
    (attended : ∀ s, (states x.hosts)[node.state_slot.val]? = some s →
      Attended x.image s.generators.val (waitingOf s.pfc) ∧ turnsOf s.generators.val.length s.pfc = true)
    (run : host.TransitionState.ask_card x node parent before = ok (.Ok (), y, out)) :
    ∃ (s : image.HostState) (last : U64) (token : Option event.PayloadId), y.packets = x.packets ∧
      token.map (·.val) = tokenOf (s.in_service.map (·.val)) s.tx_ready_pending x.image s (seenOf x s.queue.contents)
        (s.queue.contents.map (·.val)) ∧
      Framed x y (UScalar.cast .Usize node.state_slot) s
        { s with tx_ready_pending := s.tx_ready_pending || token.isSome, next_origin_seq := last } ∧
      pfc.egress.Suffix.emit (.Wake token) parent s.next_origin_seq before = ok (.Ok (), last, out) := by
  unfold host.TransitionState.ask_card at run
  obtain ⟨r, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok slot =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  simp only [TransitionState.local_state_slot, whole, state_slot, lift, bind_ok] at place
  obtain rfl := core.result.Result.Ok.inj (same place)
  dsimp only at run
  have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨e, _, run⟩ := bound run; simp at run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  dsimp only [uncurry] at run
  obtain ⟨⟨r, s1⟩, ask, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o =>
  have E := entered enter
  have here := E.state
  rw [slotted] at here
  obtain ⟨old, turns⟩ := attended s here
  obtain ⟨rfl, some', chosen⟩ := ask_spec store (by funext id; rfl) (fun f k => rfl) (old.orderly turns) ask
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only [uncurry] at run
  obtain ⟨token, named, run⟩ := bound run
  -- The token is there exactly if the card takes somebody, and it names the packet of `tokenOf`.
  have told : token.isSome = tokenDue x.image s (seenOf x s.queue.contents) ∧
      token.map (·.val) = tokenOf (s.in_service.map (·.val)) s.tx_ready_pending x.image s (seenOf x s.queue.contents)
        (s.queue.contents.map (·.val)) := by
    rw [← some']
    cases o with
    | none =>
      cases same named
      refine ⟨rfl, ?_⟩
      have no : tokenDue x.image s (seenOf x s.queue.contents) = false := some'.symm
      simp only [tokenDue, Bool.and_eq_false_iff] at no
      unfold tokenOf
      rcases no with no | no
      · rw [ite_eq_right (by cases busy : s.in_service <;> cases wake : s.tx_ready_pending <;> simp_all)]; rfl
      · rw [show takes x.image s (seenOf x s.queue.contents) = none by simpa using no]; simp
    | some c =>
      have C := chosen rfl
      have open' : ((s.in_service.map (·.val)).isNone && !s.tx_ready_pending) = true := by
        have yes : tokenDue x.image s (seenOf x s.queue.contents) = true := some'.symm
        simp only [tokenDue, Bool.and_eq_true] at yes
        simpa using yes.1
      unfold tokenOf
      rw [ite_eq_left open', ← C.choice]
      cases c with
      | Queue j id =>
        cases same named
        obtain ⟨first, at'⟩ := C.queue j id rfl
        refine ⟨rfl, ?_⟩
        simp [choice, first, at']
      | Sender p c =>
        obtain ⟨g, look, named⟩ := bound named
        obtain ⟨link, port, k, _, waits⟩ := C.sender p c rfl
        have at' := looked look
        simp only [waitingOf, port, Option.map_some] at old
        obtain ⟨g', there, may, _⟩ := (old.2 k p.val).mp (by simpa [card] using waits)
        have at' : s.generators.val[p.val]? = some g := by
          change (alloc.vec.Vec.deref s.generators).val[p.val]? = some g at at'
          rwa [show (alloc.vec.Vec.deref s.generators).val = s.generators.val by simp [alloc.vec.Vec.deref]] at at'
        obtain rfl := Option.some.inj (at'.symm.trans there)
        obtain ⟨t, timer⟩ := waits_timer may
        have eq := timer_read named
        rw [timer] at eq
        subst eq
        exact ⟨rfl, by simp [choice, at', timer]⟩
  obtain ⟨rose, names⟩ := told
  cases token with
  | none =>
    cases same run
    refine ⟨s, s.next_origin_seq, none, rfl, names, ?_, by simp [pfc.egress.Suffix.emit]⟩
    rw [← rose]
    exact borrowed enter _
  | some id =>
    dsimp only [uncurry] at run
    rw [ready_emit owner] at run
    obtain ⟨⟨r, last, sent⟩, send, run⟩ := bound run
    cases same run
    refine ⟨s, last, some id, rfl, names, ?_, send⟩
    rw [← rose]
    exact borrowed enter _

end DispatchProof.HostArm
