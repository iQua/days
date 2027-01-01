import Proof.Dispatch.OnSpec.PfcContenders

/-! # The candidates of a successful round-robin call

Compare the scheduler inputs before choosing. The resident descriptor
has its CE bit erased in the queue view, which does not affect the
round-robin packet or its traffic class. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open scoped HostArm

variable {x y : Rust} {s : image.SwitchState} {q : image.SwitchQueueState}
    {port : scalar.switch.SwitchPort} {k : Kept} {offers : scalar.pfc.order.Eligible}
    {cursor : Nat}

def candidates (k : Kept) (line : List Seen) :=
  ((descriptors line).filter (unpaused k)).map RoundProof.packet

theorem offered (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s)
    (found : s.queues.val[port.queue_slot.val]? = some q)
    (queues : k.queues = [erase q]) (net : k.net = x.image)
    (known : Telemetric false q.pfc)
    (names : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (lines : Lines k cursor (seenOf x q.queue.contents))
    (gather : scalar.switch.TransitionState.eligible_packets false x port = ok (.Ok offers, y)) :
    y.switch_states = x.switch_states ∧
      offers.packets.val.map RoundProof.packet = candidates k (seenOf x q.queue.contents) := by
  unfold scalar.switch.TransitionState.eligible_packets at gather
  obtain ⟨s0, readS, gather⟩ := bound gather
  obtain ⟨q0, readQ, gather⟩ := bound gather
  obtain rfl : s = s0 := Option.some.inj (read.symm.trans (looked readS))
  obtain rfl : q = q0 := Option.some.inj (found.symm.trans (looked readQ))
  rw [pfc_read known, bind_ok] at gather
  have list {l r : Slice event.PayloadId}
      (cut : alloc.collections.vec_deque.VecDeque.as_slices q.queue = ok (l, r)) :
      l.val ++ r.val = q.queue.contents := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  cases which : pfcOf q.pfc with
  | none =>
    rw [which] at gather
    obtain ⟨r, offer, gather⟩ := bound gather
    cases same gather
    obtain ⟨ds, all, seen⟩ := standing store names
    unfold scalar.switch.unpaused_packets scalar.pfc.order.candidates at offer
    obtain ⟨⟨l, r⟩, cut, offer⟩ := bound offer
    have ring := list cut
    obtain ⟨got, _⟩ := competing (ring ▸ all) 0#usize (Nat.zero_le _) rfl offer
    have sent : offers.packets.val = ds := by simpa using got
    have free : unpaused k = fun _ => true := by
      funext d; simp only [unpaused, queues, erase, pfcOf_unrecorded, which]; rfl
    exact ⟨rfl, by rw [sent, candidates, free, List.filter_true, seen, erased]⟩
  | some p =>
    rw [which] at gather
    obtain ⟨_, _, gather⟩ := bound gather
    obtain ⟨probe, _, gather⟩ := bound gather
    obtain ⟨r, offer, gather⟩ := bound gather
    cases same gather
    have lined := lines.classes _ p queues ((pfcOf_unrecorded q.pfc).trans which)
    rw [net] at lined
    obtain ⟨xs, all⟩ := entries names lined
    unfold scalar.pfc.order.candidates at offer
    obtain ⟨⟨l, r⟩, cut, offer⟩ := bound offer
    have ring := list cut
    obtain ⟨got, _⟩ := competing_open store (ring ▸ all) 0#usize (Nat.zero_le _) offer
    have sent : offers.packets.val = (rivals p.paused_by_controller xs).map (·.1.2) := by
      simpa [rivals] using got
    have firsts : (rivals p.paused_by_controller xs).map (·.1.2) =
        (xs.filter (SwitchReady.clear p.paused_by_controller)).map Prod.snd := by
      rw [← fst_filter, List.map_map]; rfl
    refine ⟨rfl, ?_⟩
    rw [sent, firsts, candidates, seen_packets all, List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun z mem => ?_
    obtain ⟨_, here⟩ := entry_of all z mem
    simp only [Function.comp_apply, unpaused, queues, erase, pfcOf_unrecorded, which,
      Option.all_some, net, here.flow, SwitchReady.clear]

end DispatchProof.OnSpec.Adaptive.Pause
