import Proof.Dispatch.Completion

/-! # The production storage of the switches

`storage` decodes the extracted `TransitionState`. `Real` is the invariant of
the Rust state, and `Effect` is what one completion does to it. The names stay
in the namespace of the arm, `SwitchArm.lean`. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

/-- A queue without its packets: what its policies keep. -/
def erase (q : image.SwitchQueueState) : image.SwitchQueueState :=
  { q with queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false }

abbrev Order := scalar.pfc.order.PfcClassOrder (alloc.collections.vec_deque.VecDeque U64 alloc.alloc.Global)

/-- The entry of an LP's queue in the map that all switches share. -/
def orderAt (orders : Option scalar.PfcClassOrders) (slot : Nat) : Option Order :=
  orders.bind fun map => (map.entries.find? fun e => e.1.1.val = slot ∧ e.1.2.val = 0).map (·.2)

/-- Everything of a switch LP that no `Row` field names. -/
structure Kept where
  physical : U64
  queues : List image.SwitchQueueState
  arrived : U64
  dropped : U64
  bytes : Option (alloc.vec.Vec U64)
  /-- The class order of the LP's queue, if a class was ever paused. -/
  order : Option Order
  /-- The image, which never changes. -/
  net : image.SimulationImage

/-- One switch LP. An admitted LP has exactly one queue (`Real.single`). -/
def row (bytes : Slice (alloc.vec.Vec U64)) (orders : Option scalar.PfcClassOrders)
    (net : image.SimulationImage) (slot : Nat) (s : image.SwitchState) : Row Kept where
  queue := (s.queues.val.head?.map fun q => q.queue.contents.map (·.val)).getD []
  busy := s.queues.val.head?.bind fun q => q.in_service.map (·.val)
  wake := s.queues.val.head?.any (·.tx_ready_pending)
  departed := s.departed_packets.val
  cursor := s.next_origin_seq.val
  rest := ⟨s.physical_switch, s.queues.val.map erase, s.arrived_packets, s.dropped_packets,
    bytes.val[slot]?, orderAt orders slot, net⟩

variable {H : Type}

/-- The private rest of either role. `H` is the host's. -/
def Role (H : Type) : NodeKind → Type
  | .host => H
  | .switch => Kept

/-- What the decoding keeps of a stored packet. -/
def resident (e : StoreSpec.Entry image.PacketDescriptor) : Model.Resident :=
  ⟨e.descriptor.ecn_marked, e.sourceTime, { e.descriptor with ecn_marked := false }⟩

abbrev packets (x : Rust) := StoreProof.specOf StoreProof.storeView x.packets

/-- The production storage. `hosts` decodes the host table. -/
def storage (hosts : Rust → List (Row H)) : Storage Rust (Role H) where
  rows x k := match k with
    | .host => hosts x
    | .switch => x.switch_states.val.mapIdx (row x.switch_queue_bytes x.switch_pfc_orders x.image)
  table x p := (packets x p).map resident
  timers x := x.superseded_timers.val

/-- How often a packet is in service, over all LPs. -/
def serving (S : Storage Rust (Role H)) (x : Rust) (p : Nat) : Nat :=
  (S.rows x .host).countP (·.busy = some p) + (S.rows x .switch).countP (·.busy = some p)

/-- **What `TransitionState::new` establishes and every arm keeps.** All LPs
    share one packet table, and a completion may drop a terminal packet from
    it. `idle` says that no other LP still decodes that packet. -/
structure Real (S : Storage Rust (Role H)) (x : Rust) : Prop where
  whole : x.local_node = none
  single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1
  store : StoreProof.StoreInv StoreProof.payloadOf x.packets
  counted : ∀ p e, packets x p = some e → serving S x p ≤ e.resident.transmitters
  idle : ∀ p e, packets x p = some e → e.resident.terminal = true →
    ∀ k, ∀ r ∈ S.rows x k, p ∉ r.queue

/-- `index_mut` reads one slot and writes back that slot. -/
theorem taken {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ ∀ b, (back b).val = v.val.set i.val b := by
  by_cases h : i.val < v.val.length
  · rw [StoreProof.vindex_mut v i h] at run
    cases same run
    exact ⟨List.getElem?_eq_getElem h, fun b => by simp⟩
  · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.not_lt.mp h)] at run

/-- Finishing changes at most the completed packet's entry, and drops it
    only if it is terminal and this was its last transmission. -/
theorem finished {x y : Rust} {node : event.NodeId} {payload : event.PayloadId}
    {packet : image.PacketDescriptor} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.finish_transmission x node payload = ok (.Ok packet, y)) :
    ∃ e, packets x payload.val = some e ∧ packet = e.descriptor ∧ 0 < e.resident.transmitters ∧
      (∃ ps, y = { x with packets := ps }) ∧
      StoreProof.StoreInv StoreProof.payloadOf y.packets ∧
      packets y = fun p => if p = payload.val then
        (if e.resident.transmitters = 1 ∧ e.resident.terminal = true then none
         else some { e with resident := { e.resident with
           transmitters := e.resident.transmitters - 1 } })
        else packets x p := by
  unfold scalar.TransitionState.finish_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  have spec := StoreProof.shipped_finish x.packets store node payload false
  simp only [whole, core.option.Option.is_some, Option.isSome_none] at step
  unfold StoreSpec.finish at spec
  cases entry : packets x payload.val with
  | none =>
    simp only [packets] at entry
    rw [entry] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | some e =>
    have entry' := entry
    simp only [packets] at entry'
    rw [entry'] at spec
    by_cases idle : e.resident.transmitters = 0
    · simp only [QueueSpec.Resident.finish, idle, ite_true] at spec
      obtain ⟨_, ran, _⟩ := spec
      cases same (step.symm.trans ran)
    · simp only [QueueSpec.Resident.finish, idle, ite_false] at spec
      obtain ⟨t, ran, inv, view⟩ := spec
      cases same (step.symm.trans ran)
      refine ⟨e, rfl, rfl, Nat.pos_of_ne_zero idle, ⟨_, rfl⟩, inv, ?_⟩
      funext p
      simp only [packets, view, StoreSpec.settle, QueueSpec.Resident.released]
      have one : e.resident.transmitters - 1 = 0 ↔ e.resident.transmitters = 1 := by omega
      by_cases last : e.resident.transmitters = 1 <;> by_cases gone : e.resident.terminal = true <;>
        by_cases here : p = payload.val <;>
        simp [StoreSpec.Map.erase, StoreSpec.Map.put, one, last, gone, here]

variable {hosts : Rust → List (Row H)} {x y : Rust}

theorem row_at {slot : Nat} {s : image.SwitchState} (here : x.switch_states.val[slot]? = some s) :
    ((storage hosts).rows x .switch)[slot]? =
      some (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := by
  have at' : (x.switch_states.val.mapIdx (row x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? =
      some (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := by
    rw [List.getElem?_mapIdx, here]; rfl
  exact at'

/-- One queue: the list view of a single-queue LP. -/
theorem lone {s : image.SwitchState} (single : s.queues.val.length = 1)
    {i : Nat} {q : image.SwitchQueueState} (here : s.queues.val[i]? = some q) :
    i = 0 ∧ s.queues.val = [q] := by
  obtain ⟨a, shape⟩ := List.length_eq_one_iff.mp single
  rw [shape] at here ⊢
  cases i <;> simp_all

/-- **What one completion does to the real state.** The LP at `slot` had one
    queue, `q`, with the parent's packet in service. -/
structure Effect (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before out : alloc.vec.Vec event.Event) (slot : Nat) (s s' : image.SwitchState)
    (q q' : image.SwitchQueueState) (next : Option event.PayloadId)
    (e : StoreSpec.Entry image.PacketDescriptor) (rate : U64) : Prop where
  read : x.switch_states.val[slot]? = some s
  lone : s.queues.val = [q]
  busy : q.in_service = some parent.payload
  step : Advanced q e.descriptor parent.key.time_ns rate node.id q'
  queues : s'.queues.val = [freed q' next]
  physical : s'.physical_switch = s.physical_switch
  arrived : s'.arrived_packets = s.arrived_packets
  dropped : s'.dropped_packets = s.dropped_packets
  departed : s'.departed_packets.val = s.departed_packets.val + 1
  states : y.switch_states.val = x.switch_states.val.set slot s'
  send : scalar.pfc.egress.Suffix.emit (.Wake (if q'.tx_ready_pending then none else next)) parent
    s.next_origin_seq before = ok (.Ok (), s'.next_origin_seq, out)
  stored : packets x parent.payload.val = some e
  sending : 0 < e.resident.transmitters
  table : packets y = fun p => if p = parent.payload.val then
    (if e.resident.transmitters = 1 ∧ e.resident.terminal = true then none
      else some { e with resident := { e.resident with
        transmitters := e.resident.transmitters - 1 } }) else packets x p
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  whole : y.local_node = x.local_node
  hosts : y.hosts = x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  timers : y.superseded_timers = x.superseded_timers
  bytes : y.switch_queue_bytes = x.switch_queue_bytes
  orders : y.switch_pfc_orders = x.switch_pfc_orders
  net : y.image = x.image

theorem effect {SPRAY : Bool} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (storage hosts) x)
    (run : scalar.switch.TransitionState.switch_tx_complete SPRAY x node parent before =
      ok (.Ok (), y, out)) :
    ∃ c x', scalar.switch.TransitionState.switch_completion x' node parent.payload = ok (.Ok c) ∧
      (∃ choices, x' = { x with packets := y.packets, spray := choices }) ∧ ∃ s s' q q' e,
        Effect x y node parent before out c.state_slot.val s s' q q' c.next e c.rate_bps := by
  obtain ⟨packet, x', c, state, putState, queue, putQueue, queue', finish, decide, readState,
    readQueue, step, tail⟩ := arm_split run
  obtain ⟨x1, ended, choices, rfl⟩ := finish_mode finish
  obtain ⟨e, stored, rfl, left, ⟨ps, rfl⟩, inv, view⟩ := finished real.whole real.store ended
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain ⟨busy, count, last, z, held, put, counted, ⟨a, b, d, m, rfl⟩, reread, send, rfl⟩ :=
    rest_effect tail
  obtain ⟨atHeld, writeHeld⟩ := taken reread
  obtain ⟨zero, lone⟩ := lone (real.single state (List.mem_of_getElem? atState)) atQueue
  have fits := (List.getElem?_eq_some_iff.mp atState).1
  simp only [writeState, List.getElem?_set_self fits, Option.some.injEq] at atHeld
  subst atHeld
  have serve : queue.in_service = some parent.payload := by
    unfold Advanced at step
    split at step
    · obtain ⟨_, _, rfl⟩ := step; exact busy
    · subst step; exact busy
  exact ⟨c, _, decide, ⟨choices, rfl⟩, state,
    { state with queues := putQueue (freed queue' c.next), departed_packets := count,
                 next_origin_seq := last }, queue, queue', e,
    { read := atState, lone := lone, busy := serve, step := step
      queues := by simp [writeQueue, lone, zero], physical := rfl, arrived := rfl, dropped := rfl
      departed := counted, states := by simp [writeHeld, writeState], send := send
      stored := stored, sending := left, table := view, store := inv, whole := rfl, hosts := rfl
      segments := rfl, timers := rfl, bytes := rfl, orders := rfl, net := rfl }⟩

section Counting

variable {α : Type} {P : α → Bool} {l : List α} {i j : Nat} {a b : α}

theorem countP_replaced (at' : l[i]? = some a) :
    (l.set i b).countP P + (if P a then 1 else 0) = l.countP P + (if P b then 1 else 0) := by
  induction l generalizing i with
  | nil => simp at at'
  | cons c l ih =>
    cases i with
    | zero => simp at at'; subst at'; simp [List.countP_cons]; omega
    | succ i => simp at at'; simp [List.countP_cons]; have := ih at'; omega

theorem countP_two (at' : l[i]? = some a) (at'' : l[j]? = some b) (ne : i ≠ j)
    (pa : P a = true) (pb : P b = true) : 2 ≤ l.countP P := by
  induction l generalizing i j with
  | nil => simp at at'
  | cons c l ih =>
    cases i <;> cases j <;> simp at at' at'' <;> try omega
    · subst at'
      have := List.countP_pos_iff.mpr ⟨b, List.mem_of_getElem? at'', pb⟩
      rw [List.countP_cons_of_pos pa]; omega
    · subst at''
      have := List.countP_pos_iff.mpr ⟨a, List.mem_of_getElem? at', pa⟩
      rw [List.countP_cons_of_pos pb]; omega
    · have := ih at' at'' (by omega); simp [List.countP_cons]; omega

theorem countP_one (at' : l[i]? = some a) (pa : P a = true) : 1 ≤ l.countP P :=
  List.countP_pos_iff.mpr ⟨a, List.mem_of_getElem? at', pa⟩

end Counting

section Frame

variable {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
  {slot : Nat} {s s' : image.SwitchState} {q q' : image.SwitchQueueState}
  {next : Option event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor} {rate : U64}

/-- The written row. -/
abbrev Effect.new (_ : Effect x y node parent before out slot s s' q q' next e rate) : Row Kept :=
  row x.switch_queue_bytes x.switch_pfc_orders x.image slot s'

theorem advanced_keeps {q q' : image.SwitchQueueState} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (step : Advanced q packet now rate node q') :
    q'.queue = q.queue ∧ q'.tx_ready_pending = q.tx_ready_pending ∧ q'.in_service = q.in_service := by
  unfold Advanced at step
  split at step
  · obtain ⟨_, _, rfl⟩ := step; exact ⟨rfl, rfl, rfl⟩
  · subst step; exact ⟨rfl, rfl, rfl⟩

variable (E : Effect x y node parent before out slot s s' q q' next e rate)
include E

theorem Effect.rows : (storage hosts).rows y .switch =
    ((storage hosts).rows x .switch).set slot (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s') := by
  have eq : y.switch_states.val.mapIdx (row y.switch_queue_bytes y.switch_pfc_orders y.image) =
      (x.switch_states.val.mapIdx (row x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot
        (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s') := by
    rw [E.states, E.bytes, E.orders, E.net]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases here : slot = i
    · subst here
      by_cases fits : slot < x.switch_states.val.length <;> simp [fits]
    · simp [here]
  exact eq

theorem Effect.old : ((storage hosts).rows x .switch)[slot]? =
    some (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := row_at E.read

theorem Effect.busy' : (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s).busy =
    some parent.payload.val := by simp [row, E.lone, E.busy]

theorem Effect.free : (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s').busy = none := by
  simp [row, E.queues, freed]

theorem Effect.queue : (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s').queue =
    (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue := by
  simp [row, E.queues, E.lone, freed, (advanced_keeps E.step).1]

/-- **The shared packet table.** No other LP decodes a packet this one drops. -/
theorem Effect.others (real : Real (storage hosts) x) (k : NodeKind) (i : Nat)
    (r : Row (Role H k)) (at' : ((storage hosts).rows x k)[i]? = some r)
    (other : ¬(k = .switch ∧ i = slot)) (p : Nat) (mem : p ∈ r.wire) :
    (storage hosts).table y p = (storage hosts).table x p := by
  change (packets y p).map resident = (packets x p).map resident
  rw [E.table]
  by_cases here : p = parent.payload.val
  · subst here
    simp only [ite_true, E.stored]
    split
    · rename_i gone
      exfalso
      rcases List.mem_append.mp mem with waits | sends
      · exact real.idle _ e E.stored gone.2 k r (List.mem_of_getElem? at') waits
      · have sends : r.busy = some parent.payload.val := by simpa using sends
        have most := real.counted _ e E.stored
        have mine := E.busy'
        have here := E.old (hosts := hosts)
        simp only [serving, gone.1] at most
        cases k with
        | host =>
          have one : 1 ≤ ((storage hosts).rows x .host).countP (·.busy = some parent.payload.val) :=
            countP_one at' (by simpa using sends)
          have two : 1 ≤ ((storage hosts).rows x .switch).countP (·.busy = some parent.payload.val) :=
            countP_one here (by simpa using mine)
          omega
        | switch =>
          have two : 2 ≤ ((storage hosts).rows x .switch).countP (·.busy = some parent.payload.val) :=
            countP_two at' here (fun eq => other ⟨rfl, eq⟩) (by simpa using sends) (by simpa using mine)
          omega
    · rfl
  · simp [here]

/-- **`Real` survives the arm.** -/
theorem Effect.real (real : Real (storage hosts) x)
    (agree : hosts y = hosts x) : Real (storage hosts) y := by
  have hostRows : (storage hosts).rows y .host = (storage hosts).rows x .host := agree
  refine ⟨E.whole.trans real.whole, ?_, E.store, ?_, ?_⟩
  · intro t mem
    rw [E.states] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact real.single t old
    · simp [E.queues]
  · intro p e' stored
    have count := countP_replaced (P := fun r : Row Kept => decide (r.busy = some p))
      (b := row x.switch_queue_bytes x.switch_pfc_orders x.image slot s') (E.old (hosts := hosts))
    have total : serving (storage hosts) y p + (if parent.payload.val = p then 1 else 0) =
        serving (storage hosts) x p := by
      simp only [serving, hostRows, E.rows]
      simp only [E.busy', E.free, Option.some.injEq, decide_eq_true_eq, reduceCtorEq, decide_false,
        Bool.false_eq_true, ite_false, Nat.add_zero] at count
      have count' : (((storage hosts).rows x .switch).set slot
          (row x.switch_queue_bytes x.switch_pfc_orders x.image slot s')).countP (·.busy = some p) +
          (if parent.payload.val = p then 1 else 0) =
          ((storage hosts).rows x .switch).countP (·.busy = some p) := count
      omega
    rw [E.table] at stored
    by_cases here : p = parent.payload.val
    · subst here
      simp only [ite_true] at stored total
      split at stored
      · cases stored
      · obtain rfl := Option.some.inj stored
        have := real.counted _ e E.stored
        simp only; omega
    · simp only [here, ite_false] at stored
      have := real.counted _ e' stored
      omega
  · intro p e' stored gone k r mem
    rw [E.table] at stored
    obtain ⟨e0, stored0, gone0⟩ : ∃ e0, packets x p = some e0 ∧ e0.resident.terminal = true := by
      by_cases here : p = parent.payload.val
      · subst here
        simp only [ite_true] at stored
        split at stored
        · cases stored
        · obtain rfl := Option.some.inj stored; exact ⟨e, E.stored, gone⟩
      · simp only [here, ite_false] at stored; exact ⟨e', stored, gone⟩
    cases k with
    | host => exact real.idle p e0 stored0 gone0 .host r (hostRows ▸ mem)
    | switch =>
      rw [E.rows] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact real.idle p e0 stored0 gone0 .switch r old
      · rw [E.queue]
        exact real.idle p e0 stored0 gone0 .switch _ (List.mem_of_getElem? (E.old (hosts := hosts)))

end Frame

end DispatchProof.SwitchArm
