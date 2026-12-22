import Proof.Dispatch.Completion
import Proof.Dispatch.ArmSpec
import Proof.Dispatch.Course
import Proof.Dispatch.Rational
import Proof.Wfq.Complete

/-! # The production storage of the switches, and the arm `switch_tx_complete` -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

/-- A queue without its packets: what its policies keep. -/
def erase (q : image.SwitchQueueState) : image.SwitchQueueState :=
  { q with queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false }

/-- Everything of a switch LP that no `Row` field names. -/
structure Kept where
  physical : U64
  queues : List image.SwitchQueueState
  arrived : U64
  dropped : U64
  bytes : Option (alloc.vec.Vec U64)
  orders : Option scalar.PfcClassOrders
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
    bytes.val[slot]?, orders, net⟩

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
      (∃ ps choices, x' = { x with packets := ps, spray := choices }) ∧ ∃ s s' q q' e,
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
  exact ⟨c, _, decide, ⟨ps, choices, rfl⟩, state,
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

/-! ## The arm at D1g's interface -/

/-- `dispatch_into` clears its buffer and calls the arm. `dispatch_selected`
    extracts only when all nine arms do, so until then this is a premise,
    the same for each arm. -/
def Routes {A Y : Type} (d : Driver A Rust Y) (arm : model.TransitionHandler)
    (step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)) : Prop :=
  ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧ step x n a blank = ok (.Ok (), y, out)

/-- What the queue rows owe this arm, on the LPs that satisfy `good`: the
    port's control names its token, and the discipline's step is `finish`. -/
structure Supplied (hosts : Rust → List (Row H)) (disc : Discipline (Role H))
    (good : Kept → Prop) : Prop where
  chooses : ∀ {x : Rust} {ps choices node} {parent : event.Event} {c s q},
    Answer { x with packets := ps, spray := choices } node q c →
    x.switch_states.val[c.state_slot.val]? = some s → s.queues.val = [q] →
    let r := row x.switch_queue_bytes x.switch_pfc_orders x.image c.state_slot.val s
    good r.rest → c.next.map (·.val) = disc.token .switch r.rest parent r.queue
      (r.queue.map fun p => ((storage hosts).table x p).map Resident.seen)
  advances : ∀ {q q' : image.SwitchQueueState} {e : StoreSpec.Entry image.PacketDescriptor}
    {parent : event.Event} {rate : U64} {node : event.NodeId} {kept : Kept},
    kept.queues = [erase q] → good kept → node = parent.target →
    (∀ wfq, q.scheduler = .WeightedFairQueue wfq → rate = rateOf kept.net q.egress_link) →
    Advanced q e.descriptor parent.key.time_ns rate node q' →
    { kept with queues := [erase q'] } =
      disc.finish .switch kept [some (resident e).seen] parent
  remains : ∀ {kept : Kept} {seen : List Seen} {parent : event.Event},
    good kept → good (disc.finish .switch kept seen parent)

variable {image : SimulationImage (family (Role H))}

section Completion

variable {R : NodeKind → Type} {image : SimulationImage (family R)} {disc : Model.Discipline R}
  {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer} {s : MachineState (family R)}
  {r : TransitionResult (family R) n.kind}

/-- A completion keeps the queue, frees the wire of its own packet, and emits
    at most one wake. -/
theorem _root_.DispatchProof.Model.Completes.shape
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    a.kind = .TxComplete ∧ r.nextState.serviceQueue = (s.localState n).serviceQueue ∧
      (s.localState n).serviceQueue.Nodup ∧ r.nextState.committedService = [] ∧
      (s.localState n).committedService = [a.payload.val] ∧
      ∀ c ∈ r.children, c.kind = .txReady ∧ c.key.phase = 2 := by
  obtain ⟨p, q, marks, next, reserve, _, _, done, _, _, _, shape, _, holds, _, _, _, _, rfl⟩ := call
  refine ⟨done, by rw [shape]; rfl, holds.unique, rfl, by rw [shape], ?_⟩
  intro c mem
  simp only [Egress.finishFrame] at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl⟩
  · contradiction

/-- **A completion keeps `Sound`.** It sends nothing, starts no service and
    releases only its own packet. -/
theorem _root_.DispatchProof.Model.Completes.keeps
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Keeps image s n (wire a mark) r := by
  obtain ⟨done, queue, unique, free, held, child⟩ := call.shape
  have copies : r.nextState.wireCopies = (s.localState n).serviceQueue := by
    rw [RoleState.wireCopies, queue, free, List.append_nil]
  refine ⟨copies ▸ unique, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i mem other
    rw [held, List.mem_singleton] at mem
    exact absurd ⟨congrArg kind done, mem.symm⟩ other
  · intro i mem
    rw [copies] at mem
    exact .inl (List.mem_append_left _ mem)
  · intro c mem; rw [(child c mem).1, (child c mem).2]; rfl
  · intro c mem kind; rw [(child c mem).1] at kind; cases kind
  · intro c mem came
    rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind
  · rintro c mem _ _ (⟨kind, _⟩ | ⟨kind | kind, _⟩) <;> rw [(child c mem).1] at kind <;> cases kind

/-- **A completion keeps `OnCourse`.** -/
theorem _root_.DispatchProof.Model.Completes.travels (course : Course)
    (call : Completes image disc h n a mark (s.localState n) seq rows req r) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨_, queue, _, free, _, child⟩ := call.shape
  refine ⟨fun p mem => .inl (queue ▸ mem), fun p mem => ?_, fun c mem came => ?_, fun c mem _ _ came => ?_⟩
  · rw [free] at mem; cases mem
  all_goals rcases came with kind | kind <;> rw [(child c mem).1] at kind <;> cases kind

end Completion

/-- The switch LPs satisfy the configuration premise of the queue rows. -/
def Good (hosts : Rust → List (Row H)) (good : Kept → Prop) (x : Rust) : Prop :=
  ∀ r ∈ (storage hosts).rows x .switch, good r.rest

/-- **The one invariant of all nine arms**: the Rust state, its configuration
    and the machine. -/
def Inv (image : SimulationImage (family (Role H))) (hosts : Rust → List (Row H))
    (good : Kept → Prop) (course : Course) (x : Rust) (s : MachineState (family (Role H))) : Prop :=
  Real (storage hosts) x ∧ Good hosts good x ∧ Sound image s ∧ OnCourse image course s

theorem handles {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    {disc : Discipline (Role H)} {good : Kept → Prop} {marks : Mark}
    {course : Course}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (supplied : Supplied hosts disc good)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts good course)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts good course)) :
    HandlesAt buf image (Completes image disc) marks .SwitchTxComplete := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨_, range, real, fine, sound, on⟩ := sync.valid
  obtain ⟨c, x', decide, ⟨ps, choices, rfl⟩, s, s', q, q', e, E⟩ := effect (hosts := hosts) real ran
  have shape : handler .SwitchTxComplete = (.switch, .txComplete) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxComplete := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  generalize descriptor n = m at *
  obtain ⟨id, k, place⟩ := m
  simp only at kindN at' owner
  subst kindN at'
  obtain ⟨at'', s0, q0, sHere, qHere, rated, answer⟩ := decided (x := { x with packets := ps, spray := choices }) real.whole decide
  obtain rfl : s = s0 := Option.some.inj (E.read.symm.trans sHere)
  obtain rfl : q = q0 := by
    rw [E.lone] at qHere; cases h : c.queue_slot.val <;> simp [h] at qHere; exact qHere
  replace E : Effect x shown n a blank children n.state_slot.val s s' q q' c.next e c.rate_bps :=
    at'' ▸ E
  have chosen := supplied.chooses (x := x) (ps := ps) (choices := choices) (parent := a) answer (at'' ▸ E.read) E.lone
  simp only [at''] at chosen
  have suits : good (row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s).rest :=
    fine _ (List.mem_of_getElem? (E.old (hosts := hosts)))
  replace chosen := chosen suits
  have done : (project marks a).kind = .txComplete := congrArg kind kindA
  have phase : a.key.phase.val = 1 := by
    have := sound.phases _ live.1; rw [done] at this; exact this
  obtain ⟨inService, bit⟩ := sound.serving _ live.1 done _ mem owner
  have snapshot : (before.localState ⟨id, .switch, n.state_slot.val⟩).marked.contains a.payload.val =
      marks a := bit.symm
  have holds : Holds image (before.localState ⟨id, .switch, n.state_slot.val⟩) a.payload.val :=
    { unique := (List.nodup_append.mp (sound.copies _ mem)).1
      absent := fun waits => List.disjoint_of_nodup_append (sound.copies _ mem) waits inService
      marks := sound.marks _ mem }
  let R : Row Kept := row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s
  have input : before.localState ⟨id, .switch, n.state_slot.val⟩ =
      decode (R := Role H) (k := .switch) ((storage hosts).table x) R := by
    have at3 : (((storage hosts).rows x .switch).map
        (decode (R := Role H) (k := .switch) ((storage hosts).table x)))[slot.val]? =
        some (before.localState ⟨id, .switch, n.state_slot.val⟩) := read
    rw [slotted, List.getElem?_map, E.old (hosts := hosts)] at at3
    exact (Option.some.inj at3).symm
  obtain ⟨room, advanced, sent⟩ := emitted E.send
  have stored : R.wake = q'.tx_ready_pending := by
    rw [(advanced_keeps E.step).2.1]; simp [R, row, E.lone]
  have wakes : (if q'.tx_ready_pending then none else c.next).isSome =
      (!R.wake && c.next.isSome) := by
    rw [stored]; cases q'.tx_ready_pending <;> simp
  let N : Row Kept := row x.switch_queue_bytes x.switch_pfc_orders x.image n.state_slot.val s'
  let p := (decode (R := Role H) (k := .switch) ((storage hosts).table x) R).privateState
  let marked := (decode (R := Role H) (k := .switch) ((storage hosts).table x) R).marked
  let seq := s.next_origin_seq
  let reserve := !R.wake && c.next.isSome
  let mid : NodeDescriptor := ⟨id, .switch, n.state_slot.val⟩
  let final : Private (Role H .switch) :=
    { completed p (disc.finish .switch p.rest p.serving a) reserve with
      cursor := seq.val + (if reserve then 1 else 0) }
  let result := (Egress.finishFrame image mid p final R.queue marked a seq reserve (marks a)
    (c.next.getD a.payload)).result
  rw [input] at snapshot holds
  have busyR : R.busy = some a.payload.val := E.busy'
  have absent : a.payload.val ∉ R.queue := holds.absent
  have tableAt : ∀ i ∈ R.queue, (storage hosts).table shown i = (storage hosts).table x i := by
    intro i mem
    change (packets shown i).map resident = (packets x i).map resident
    rw [E.table]; simp [show i ≠ a.payload.val from fun eq => absent (eq ▸ mem)]
  have home : n.id = a.target := UScalar.eq_of_val_eq owner'
  have restN : N.rest = disc.finish .switch p.rest p.serving a := by
    have queues : R.rest.queues = [erase q] := by simp [R, row, E.lone]
    have step := supplied.advances queues suits home rated E.step
    have sending : p.serving = [some (resident e).seen] := by
      have entry : (storage hosts).table x a.payload.val = some (resident e) :=
        congrArg (Option.map resident) E.stored
      change (R.busy.toList.map fun i => ((storage hosts).table x i).map Resident.seen) = _
      rw [busyR]; simp [entry]
    rw [sending]
    refine Eq.trans ?_ step
    simp only [N, R, row, E.physical, E.arrived, E.dropped, E.queues, List.map_cons, List.map_nil]
    rfl
  have written : decode (R := Role H) (k := .switch) ((storage hosts).table shown) N =
      result.nextState := by
    have queueN : N.queue = R.queue := E.queue
    have busyN : N.busy = none := E.free
    have waitingN : (R.queue.map fun i => ((storage hosts).table shown i).map Resident.seen) =
        R.queue.map fun i => ((storage hosts).table x i).map Resident.seen :=
      List.map_congr_left fun i mem => by rw [tableAt i mem]
    have marksN : (N.wire.filter fun i => ((storage hosts).table shown i).any Resident.marked) =
        marked.filter (· != a.payload.val) := by
      have old : marked = (R.queue ++ [a.payload.val]).filter
          fun i => ((storage hosts).table x i).any Resident.marked := by
        simp only [marked, decode, Row.wire, busyR, Option.toList_some]
      rw [old, List.filter_filter, List.filter_append]
      have tail : ([a.payload.val].filter fun i => (i != a.payload.val) &&
          ((storage hosts).table x i).any Resident.marked) = [] := by simp
      rw [tail, List.append_nil]
      simp only [Row.wire, busyN, queueN, Option.toList_none, List.append_nil]
      refine List.filter_congr fun i mem => ?_
      have ne : (i != a.payload.val) = true := bne_iff_ne.mpr fun eq => absent (eq ▸ mem)
      rw [tableAt i mem, ne, Bool.true_and]
    have wakeN : N.wake = (R.wake || reserve) := by
      have new : N.wake = (q'.tx_ready_pending || c.next.isSome) := by simp [N, row, E.queues, freed]
      rw [new, ← stored]; simp only [reserve]; cases R.wake <;> simp
    have departedN : N.departed = R.departed + 1 := E.departed
    have cursorN : N.cursor = seq.val + (if reserve then 1 else 0) := by
      change s'.next_origin_seq.val = _
      rw [advanced, wakes]
    have privateN : (decode (R := Role H) (k := .switch) ((storage hosts).table shown) N).privateState =
        final := by
      simp only [decode, queueN, waitingN, busyN, restN, wakeN, departedN, cursorN,
        Option.toList_none, List.map_nil]
      rfl
    refine Eq.trans (b := ⟨final, R.queue, [], marked.filter (· != a.payload.val)⟩) ?_ rfl
    rw [← privateN, ← marksN]
    simp only [decode, queueN, busyN, Option.toList_none]
    rfl
  have body : Completes image disc .SwitchTxComplete mid a (marks a) (before.localState mid) seq
      (if reserve then [Host.wake { a with payload := c.next.getD a.payload } seq] else []) none
      result := by
    refine ⟨p, R.queue, marked, c.next, reserve, mem, owner, kindA, rfl, phase, ?_, ?_, snapshot, ?_,
      chosen, rfl, rfl, rfl, rfl⟩
    · intro on; exact room (by rw [wakes]; exact on)
    · rw [input]; simp only [decode, busyR, p, marked, Option.toList_some]
    · rw [input]; exact holds
  have rows' := E.rows (hosts := hosts)
  have stateN : Wrote (storage hosts) x shown mid N :=
    { own := rows'
      kinds := by
        intro k ne
        cases k with
        | host => exact agree _ _ E.hosts E.segments
        | switch => exact absurd rfl ne
      others := fun k i r at' other i' mem => E.others real k i r at' other i' mem }
  have next : N.cursor = seq.val + (if reserve then 1 else 0) := by
    change s'.next_origin_seq.val = _
    rw [advanced, wakes]
  have real' := E.real real (agree _ _ E.hosts E.segments)
  have declared := cursorAt_declared (S := storage hosts) ids range mem
  have size : (if reserve then [Host.wake { a with payload := c.next.getD a.payload } seq]
      else []).length = if reserve then 1 else 0 := by cases reserve <;> rfl
  refine ⟨seq, _, none, result, ⟨body, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change s.next_origin_seq.val = cursorAt (storage hosts) image x id
    refine Eq.trans ?_ declared.symm
    have at3 := E.old (hosts := hosts)
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]
    rfl
  · rw [sent, empty, wakes]
    simp only [List.nil_append, reserve, seq, stored]
    cases q'.tx_ready_pending <;> cases c.next <;> simp
  · intro row' inside
    cases on : reserve <;> simp only [on, ite_true, Bool.false_eq_true, ite_false, List.mem_singleton,
      List.not_mem_nil] at inside
    subst inside; exact quiet _ rfl
  · rw [held]
    change shown.superseded_timers.val = x.superseded_timers.val ++ []
    rw [E.timers, List.append_nil]
  · change Model.arena (storage hosts) shown = _
    rw [stateN.arena, written]; rfl
  · rw [size]
    exact stateN.cursor owned ids range mem next
  · rw [rest']
    refine ⟨stateN.range range, real', ?_, ?_, ?_⟩
    · intro r inside
      rw [rows'] at inside
      rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact fine r old
      · change good N.rest
        rw [restN]; exact supplied.remains suits
    · exact sound.step wf.1 ids mem live.1 owner
        (Completes.effects oracle body before).wire body.keeps
    · exact on.step distinct wf.1 ids mem live.1 owner (body.travels course)

/-! ## Queues without PFC or credit -/

/-- No queue of the LP has a PFC or credit control. Any discipline may serve it. -/
def Open (kept : Kept) : Prop := ∀ q ∈ kept.queues, q.pfc = none

/-- The discipline's completion step: the shipped WFQ step at a WFQ queue,
    and nothing at the others. `wfq_clock` relates it to the specification. -/
def stepped (kept : Kept) (seen : List Seen) (parent : event.Event) : Kept :=
  match kept.queues, seen with
  | [q], [some (_, packet)] =>
    match q.scheduler with
    | .WeightedFairQueue wfq =>
      match (scalar.wfq.complete Rational.arithmetic Library.tagOps wfq packet parent.key.time_ns
          (rateOf kept.net q.egress_link) parent.target).match with
      | .ok (.Ok _, after) => { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] }
      | _ => kept
    | _ => kept
  | _, _ => kept

/-- A switch port without control wakes for its head. `host` is the host's part. -/
def uncontrolled (host : Discipline (Role H)) : Discipline (Role H) where
  token k := match k with
    | .host => host.token .host
    | .switch => fun _ _ queue _ => queue.head?
  finish k := match k with
    | .host => host.finish .host
    | .switch => stepped

theorem uncontrolled_supplied (hosts : Rust → List (Row H)) (host : Discipline (Role H)) :
    Supplied hosts (uncontrolled host) Open where
  chooses := by
    intro x ps choices node parent c s q answer _ lone r good
    have free := answer.open_ (by simpa [erase] using good (erase q) (by simp [r, row, lone]))
    change c.next.map (·.val) = r.queue.head?
    rw [free]; simp [r, row, lone, List.head?_map]
  advances := by
    intro q q' e parent rate node kept queues good home rated step
    subst home
    change _ = stepped kept [some (resident e).seen] parent
    unfold Advanced at step
    split at step
    · rename_i wfq kind
      obtain ⟨after, run, rfl⟩ := step
      rw [rated wfq kind] at run
      have run' : scalar.wfq.complete Rational.arithmetic Library.tagOps wfq (resident e).packet
          parent.key.time_ns (rateOf kept.net (erase q).egress_link) parent.target =
          ok (.Ok (), after) := run
      have kind' : (erase q).scheduler = .WeightedFairQueue wfq := kind
      simp only [stepped, queues, Resident.seen, kind', run', Result.match.ok]
      rfl
    · have step : q' = q := step
      rw [step]
      have same' : (erase q).scheduler = q.scheduler := rfl
      simp only [stepped, queues, Resident.seen, same']
      rw [← queues]
  remains := by
    intro kept seen parent good
    change Open (stepped kept seen parent)
    unfold stepped
    split
    · rename_i q _ packet queues
      split
      · split
        · intro q' mem
          obtain rfl := List.mem_singleton.mp mem
          exact good q (by simp [queues])
        · exact good
      · exact good
    · exact good

/-- **The shipped WFQ step is the specification's.** The arithmetic and the
    tag table are the proved ones, so nothing is assumed about them. -/
theorem wfq_clock {kept : Kept} {q : RustTime.image.SwitchQueueState} {stamp : Option Nat}
    {packet : RustTime.image.PacketDescriptor} {parent : event.Event} {wfq : WfqProof.State Library.Finish}
    (queues : kept.queues = [q]) (kind : q.scheduler = .WeightedFairQueue wfq)
    (valid : WfqProof.Valid wfq) (monotone : wfq.last_updated_ns.val ≤ parent.key.time_ns.val)
    (positive : 0 < WfqProof.count wfq packet)
    (present : WfqProof.Bound Library.tag wfq.packet_finish_times packet.id.val)
    (waiting : List event.PayloadId) :
    ∃ after, stepped kept [some (stamp, packet)] parent =
        { kept with queues := [{ q with scheduler := .WeightedFairQueue after }] } ∧
      WfqProof.Valid after ∧
      WfqSpec.complete (WfqProof.port Library.tag wfq waiting (some packet.id))
          (rateOf kept.net q.egress_link).val parent.key.time_ns.val (WfqProof.packet packet) =
        .ok (WfqProof.port Library.tag after waiting none) := by
  obtain ⟨after, run, good, spec, _⟩ := WfqProof.complete_refines Rational.exact Library.table valid
    parent.key.time_ns (rateOf kept.net q.egress_link) parent.target waiting monotone positive present
  exact ⟨after, by simp only [stepped, queues, kind, run, Result.match.ok], good, spec⟩

/-- **The arm `switch_tx_complete`** on queues of every discipline, without PFC or credit. -/
theorem uncontrolled_arm {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {hosts : Rust → List (Row H)}
    (host : Discipline (Role H)) {marks : Mark} {course : Course}
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete SPRAY))
    (quiet : ∀ e : Raw, e.kind = .TxReady → marks e = false)
    (buf : TimerBuffer d (view (storage hosts) image (Inv image hosts Open course)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) image (Inv image hosts Open course)) :
    Arm buf image (Completes image (uncontrolled host)) marks .SwitchTxComplete :=
  ⟨Completes.protocol ids oracle,
    handles agree owned ids oracle distinct routes quiet (uncontrolled_supplied hosts host) buf held rest'⟩

end DispatchProof.SwitchArm
