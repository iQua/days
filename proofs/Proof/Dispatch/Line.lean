import Proof.Dispatch.TcpPlan

/-! # The queue after sourced packets join it, in the shipped order

`line` lets the packets `ps` join one after the other, each at its place (`spot`).
It works on the ids of the queue and on what its packets show, so it is a function
of the host's state. `lined` says that the segments of a TCP plan join this way. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick TcpSend TcpTimeout
open Model (Seen)

/-- What the table shows of a waiting packet: its source time, and its descriptor
    without the CE bit. -/
def seesIn (m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (p : Nat) : Seen :=
  (m p).map fun e => (e.sourceTime, { e.descriptor with ecn_marked := false })

/-- One packet joins the queue. -/
def enter (time : U64) (l : List Nat × List Seen) (p : image.PacketDescriptor) : List Nat × List Seen :=
  (l.1.insertIdx (spot p time l.2) p.id.val,
    l.2.insertIdx (spot p time l.2) (some (some time.val, { p with ecn_marked := false })))

/-- The packets `ps` join the queue `l`, one after the other. -/
def line (time : U64) (l : List Nat × List Seen) (ps : List image.PacketDescriptor) : List Nat × List Seen :=
  ps.foldl (enter time) l

theorem spot_le (p : image.PacketDescriptor) (time : U64) (w : List Seen) : spot p time w ≤ w.length := by
  unfold spot; dsimp only
  split
  · exact (List.takeWhile_sublist _).length_le
  · omega

theorem enter_length {time : U64} {l : List Nat × List Seen} {p : image.PacketDescriptor}
    (even : l.1.length = l.2.length) :
    (enter time l p).1.length = l.1.length + 1 ∧ (enter time l p).2.length = l.2.length + 1 := by
  have fits := spot_le p time l.2
  exact ⟨List.length_insertIdx_of_le_length (even ▸ fits) _, List.length_insertIdx_of_le_length fits _⟩

/-- The ids and what they show keep one length. -/
theorem line_even {time : U64} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen}, l.1.length = l.2.length →
    (line time l ps).1.length = (line time l ps).2.length
  | [], _, even => even
  | p :: ps, l, even => by
    obtain ⟨one, two⟩ := enter_length (time := time) (p := p) even
    exact line_even (ps := ps) (l := enter time l p) (by omega)


/-- The old packets stay and the new ones are there. -/
theorem line_perm {time : U64} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen},
    l.1.length = l.2.length → (line time l ps).1.Perm (l.1 ++ ps.map (·.id.val))
  | [], l, _ => by simp [line]
  | p :: ps, l, even => by
    obtain ⟨one, two⟩ := enter_length (time := time) (p := p) even
    refine (line_perm (ps := ps) (l := enter time l p) (by omega)).trans ?_
    have first : (enter time l p).1.Perm (p.id.val :: l.1) :=
      List.perm_insertIdx _ _ (even ▸ spot_le p time l.2)
    refine (first.append_right _).trans ?_
    rw [List.map_cons, List.cons_append]
    exact List.perm_middle.symm

/-- **One shipped join is one step of `line`.** -/
theorem entered_line {look : Look} {packet : image.PacketDescriptor} {time : U64} {q q' : List event.PayloadId}
    {m m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)}
    (order : q' = placed look packet time q)
    (looks : ∀ p ∈ q, (look p).map shows = seesIn m p.val) (stay : ∀ p ∈ q, seesIn m' p.val = seesIn m p.val)
    (new : seesIn m' packet.id.val = some (some time.val, { packet with ecn_marked := false })) :
    (q'.map (·.val), (q'.map (·.val)).map (seesIn m')) =
      enter time (q.map (·.val), (q.map (·.val)).map (seesIn m)) packet := by
  have same : (q.map fun p => (look p).map shows) = (q.map (·.val)).map (seesIn m) := by
    rw [List.map_map]
    exact List.map_congr_left looks
  have stays : (q.map (·.val)).map (seesIn m') = (q.map (·.val)).map (seesIn m) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left stay
  rw [order, placed, place_spot, same]
  simp only [enter, List.map_insertIdx, stays, new]

/-- **The segments of a plan join the queue in their order.** -/
theorem lined {SPRAY : Bool} {node : image.NodeDescriptor} {now : U64} : ∀ (ps : List image.PacketDescriptor) {x y : Rust}
    {t : scalar.HostTables} {h : image.HostState},
    x.local_node = none → tableOf x.hosts = some t → t.states.val[node.state_slot.val]? = some h →
    Inv x.packets → Leave SPRAY node now x ps y →
    (∀ q ∈ h.queue.contents, ∀ p ∈ ps, q.val ≠ p.id.val) →
    ∃ s h', tableOf y.hosts = some s ∧ s.states.val[node.state_slot.val]? = some h' ∧
      (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (entries y))) =
        line now (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (entries x))) ps := by
  intro ps
  induction ps with
  | nil =>
    intro x y t h whole table hostAt inv run _
    subst run
    exact ⟨t, h, table, hostAt, rfl⟩
  | cons p ps more =>
    intro x y t h whole table hostAt inv run apart
    obtain ⟨_, _, _, _, _, distinct, _, _, _⟩ := TcpSend.left (p :: ps) whole table hostAt inv run
    obtain ⟨z, send, rest⟩ := run
    obtain ⟨v, sprayer, w, enter, _, wait, kept, _⟩ := TcpSend.segment send
    obtain ⟨absent, ⟨packets, rfl⟩, inv', after⟩ := SourceTick.entered inv enter
    obtain ⟨h0, q, at0, order, states, moved, set⟩ :=
      enqueued (x := { x with packets := packets, spray := sprayer }) whole table (reads_of inv') wait
    subst moved
    obtain rfl := Option.some.inj (at0.symm.trans hostAt)
    obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
    have hostAt' : states.val[node.state_slot.val]? = some { h0 with queue := q } := by
      rw [set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at0).1]
    have view : entries { x with packets := packets } =
        (entries x).put p.id.val ⟨p, some now.val, ⟨0, false⟩⟩ := after
    have step := entered_line (m := entries x) (m' := entries { x with packets := packets }) order
      (fun r mem => by
        have ne : r.val ≠ p.id.val := apart r mem p List.mem_cons_self
        have here : entries { x with packets := packets } r.val = entries x r.val := by
          rw [view, StoreSpec.Map.put, if_neg ne]
        unfold seesIn
        rw [← here]
        change _ = ((StoreProof.storeView packets r.val).map StoreProof.entryOf).map _
        rw [Option.map_map]; rfl)
      (fun r mem => by
        have ne : r.val ≠ p.id.val := apart r mem p List.mem_cons_self
        unfold seesIn
        rw [view, StoreSpec.Map.put, if_neg ne])
      (by unfold seesIn; rw [view, StoreSpec.Map.put, if_pos rfl]; rfl)
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨s, h', table', at', eq⟩ :=
      more (x := { x with
          packets := packets, spray := sprayer, hosts := retable x.hosts { t with states := states }, summary := summary
          observed_packets := observed, departures := departures, mechanism_transitions := mechanism })
        whole (tableOf_retable _ _) hostAt' inv' rest
        (fun r mem s inside eq => by
          have mem : r ∈ q.contents := mem
          rw [order] at mem
          rcases List.mem_cons.mp ((placed_perm _ _ _ _).mem_iff.mp mem) with rfl | old
          · exact distinct.1 (eq ▸ List.mem_map_of_mem inside)
          · exact apart r old s (List.mem_cons_of_mem _ inside) eq)
    refine ⟨s, h', table', at', eq.trans ?_⟩
    exact congrArg (fun l => line now l ps) step

/-- **The queue after `install_tcp_attempts`.** -/
theorem installs_line {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {plan : scalar.TcpSendPlan} {before out : Children} {t : scalar.HostTables} {h : image.HostState}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (hostAt : t.states.val[node.state_slot.val]? = some h)
    (inv : Inv x.packets)
    (apart : ∀ q ∈ h.queue.contents, ∀ p ∈ plan.packets.val, q.val ≠ p.id.val)
    (run : scalar.host.TransitionState.install_tcp_attempts SPRAY x node parent plan before =
      ok (.Ok (), y, out)) :
    ∃ s h', tableOf y.hosts = some s ∧ s.states.val[node.state_slot.val]? = some h' ∧
      (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (entries y))) =
        line parent.key.time_ns
          (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (entries x))) plan.packets.val := by
  obtain ⟨w, leave, last⟩ := TcpSend.installed run
  obtain ⟨s, h1, table1, at1, eq⟩ := lined _ whole table hostAt inv leave apart
  obtain ⟨q, sent, _⟩ := TcpSend.left _ whole table hostAt inv leave
  obtain ⟨h', ready, pending, seq, at', wake, send, states', rfl, set'⟩ := TcpSend.issued (sent.whole.1.trans whole) table1 last
  obtain rfl := Option.some.inj (at'.symm.trans at1)
  refine ⟨{ s with states := states' }, { h' with tx_ready_pending := pending, next_origin_seq := seq }, tableOf_retable _ _, ?_, eq⟩
  change states'.val[_]? = _
  rw [set', List.getElem?_set_self (List.getElem?_eq_some_iff.mp at1).1]

/-- New packets without a record change nothing of what the queue shows. -/
theorem shown_joined {α : Type} {old new : List Nat} {ps : List RustTime.image.PacketDescriptor} (f : Nat → Option α)
    (perm : new.Perm (old ++ ps.map (·.id.val))) (blank : ∀ p ∈ ps, f p.id.val = none) :
    (fun p => if p ∈ new then f p else none) = fun p => if p ∈ old then f p else none := by
  funext p
  by_cases was : p ∈ old
  · rw [ite_eq_left was, ite_eq_left (perm.mem_iff.mpr (List.mem_append_left _ was))]
  · rw [ite_eq_right was]
    split
    · rename_i now
      obtain ⟨r, is, rfl⟩ := List.mem_map.mp ((List.mem_append.mp (perm.mem_iff.mp now)).resolve_left was)
      exact blank r is
    · rfl

end DispatchProof.HostArm
