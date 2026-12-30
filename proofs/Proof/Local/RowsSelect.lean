import Proof.Local.RowsAtSwitch

/-! # The packet selected by switch service cannot have a hidden reply -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {HPCC S T : Bool} {F : Rows} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {port : scalar.switch.SwitchPort}

/-- Both the ordinary line and the high trimming line are covered. -/
def Waiting (F : Rows) (i c : Nat) (g : State) : Prop :=
  ∀ s q, g.switch_states.val[i]? = some s → s.queues.val[c]? = some q →
    ∀ p ∈ Completion.waitingPackets q, F p.val = none

theorem Waiting.of_undue {a : event.PayloadId} (own : Undue R n g a .SwitchTxReady) (c : Nat) :
    Waiting (R.at n) (home n).val c g := by
  intro s q atS atQ p mem
  exact own _ atS _ (List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? atQ, List.mem_map.mpr ⟨p, mem, rfl⟩⟩)

theorem Waiting.low {i c : Nat} (own : Waiting F i c g) :
    ∀ s q, g.switch_states.val[i]? = some s → s.queues.val[c]? = some q →
    ∀ p ∈ q.queue.contents, F p.val = none :=
  fun s q h e p m => own s q h e p (List.mem_append_right _ m)

theorem Waiting.lent {i c : Usize} {v' : alloc.vec.Vec image.SwitchState} {w' : alloc.vec.Vec image.SwitchQueueState}
    {s u b b' d d'} (own : Waiting F i.val c.val g) (S : Site g.switch_states v' i s b b')
    (B : Bay s.queues w' c u d d') {p : event.PayloadId} (mem : p ∈ u.queue.contents) : F p.val = none :=
  own.low _ _ S.here B.here p mem

abbrev Clear (F : Rows) (r : Option scalar.switch.ServedPacket) : Prop := ∀ v, r = some v → F v.packet.id.val = none

/-- The scan for the first packet that may leave finds one that waits there. -/
@[agree] theorem first_eligible {slot at' : Usize} {u : image.SwitchQueueState} {ctrl : Option image.SwitchLinkControl} {pfc} (O : Owing R g k) :
    Follow (Tries fun a b => a = b ∧ ∀ j p, a.1 = some (j, p) → p ∈ u.queue.contents)
      (scalar.switch.TransitionState.pfc_first_eligible g n slot at' u pfc) (scalar.switch.TransitionState.pfc_first_eligible k n slot at' { u with pfc := ctrl } pfc) := by
  rintro r run ⟨⟨a, m⟩, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq⟩ := switch_pfc_first_eligible (ctrl := ctrl) O _ run ⟨_, rfl⟩
  cases i
  exact ⟨b, two, _, b', rfl, j, eq, fun j p is => by dsimp only at is; subst is; exact List.mem_of_getElem? (eligible_place run)⟩

@[agree] theorem serve_first (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Waiting F port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ Clear F a)
      (scalar.switch.TransitionState.serve_first HPCC S g n parent port) (scalar.switch.TransitionState.serve_first HPCC S k n parent port) := by
  unfold scalar.switch.TransitionState.serve_first
  walk <;> first | contradiction | (
            cases ‹some _ = some _›
            exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans (own.low _ _ ‹_› ‹_› _ (‹∀ j p, _ = some (j, p) → p ∈ _› _ _ rfl)))

@[agree] theorem serve_head (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Waiting F port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ Clear F a)
      (scalar.switch.TransitionState.serve_head S g parent port) (scalar.switch.TransitionState.serve_head S k parent port) := by
  unfold scalar.switch.TransitionState.serve_head
  walk <;> first | contradiction | (
            cases ‹some _ = some _›
            exact (congrArg _ (congrArg UScalar.val (started_id store ‹_›))).trans
              (own.lent ‹_› ‹_› (List.mem_of_head? (read_head ‹alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarPfcHostQueue.head _ = _›))))

@[agree] theorem eligible (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Waiting F port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ ∀ v ∈ a.packets.val, F v.id.val = none)
      (scalar.switch.TransitionState.eligible_packets HPCC g port) (scalar.switch.TransitionState.eligible_packets HPCC k port) := by
  unfold scalar.switch.TransitionState.eligible_packets scalar.switch.unpaused_packets
  walk <;> exact offered_from (P := fun a => F a.id.val = none)
    (fun p mem a run => (congrArg _ (congrArg UScalar.val (read_id store run))).trans (own.low _ _ ‹_› ‹_› p mem)) ‹_› _ ‹_›

@[agree] theorem serve_round (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : Waiting F port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ Clear F a)
      (scalar.switch.TransitionState.serve_round_robin HPCC S g n parent port) (scalar.switch.TransitionState.serve_round_robin HPCC S k n parent port) := by
  unfold scalar.switch.TransitionState.serve_round_robin
  walk <;> first | contradiction | (cases ‹some _ = some _›; exact ‹∀ v ∈ (_ : List Packet), F v.id.val = none› _ (service_from ‹_›))

end LocalProof.Rows
