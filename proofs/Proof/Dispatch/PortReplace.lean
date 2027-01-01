import Proof.Dispatch.SwitchTook

/-! # Read and write a port without touching any other discipline

Both an admission and a launch may update the byte vector. The
one-port case keeps the original vector, including its representation.
With multiple ports the local counter is a single-element vector. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion

variable {bits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)}
  {orders orders' : Option scalar.PfcClassOrders} {net : image.SimulationImage}
  {slot i : Nat} {s u : image.SwitchState} {q q' : image.SwitchQueueState}
  {v v' : alloc.vec.Vec U64} {b b' : U64}

def counter (s : image.SwitchState) (i : Nat) (bs : Option (alloc.vec.Vec U64)) :=
  if s.queues.val.length = 1 then bs else Kept.byteAt bs i

theorem counter_at (s : image.SwitchState) (found : s.queues.val[i]? = some q)
    (at' : v.val[i]? = some b) : ∃ w, counter s i (some v) = some w ∧ w.val[0]? = some b := by
  unfold counter
  split
  · rename_i one
    obtain ⟨rfl, _⟩ := lone one found
    exact ⟨v, rfl, at'⟩
  · exact ⟨Kept.oneByte b, by simp [Kept.byteAt, at'], rfl⟩

theorem counter_update (found : s.queues.val[i]? = some q)
    (size : u.queues.val.length = s.queues.val.length) (at' : v.val[i]? = some b)
    (write : v'.val = v.val.set i b') {w : alloc.vec.Vec U64} (old : counter s i (some v) = some w) :
    counter u i (some v') = some (w.set 0#usize b') := by
  simp only [counter, size] at old ⊢
  split at old
  · rename_i one
    obtain ⟨rfl, _⟩ := lone one found
    cases old
    rw [ite_eq_left one]
    exact congrArg some (alloc.vec.Vec.ext _ _ (by simpa using write))
  · rename_i many
    simp only [Kept.byteAt, Option.bind_some, at', Option.map_some, Option.some.injEq] at old
    subst w
    simp [many, Kept.byteAt, write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1,
      Kept.oneByte]
    exact alloc.vec.Vec.ext _ _ (by simp)

theorem atPort_eq (found : s.queues.val[i]? = some q) :
    atPort (row bits bytes orders net slot s) i =
      ⟨s.physical_switch, [erase q], s.arrived_packets, s.dropped_packets, counter s i bytes.val[slot]?,
        orderAt orders slot i, net, shown ((waitingPackets q).map (·.val)) (recordsOf q.pfc),
        visible ((waitingPackets q).map (·.val)) (replies s), []⟩ := by
  by_cases one : s.queues.val.length = 1
  · obtain ⟨rfl, shape⟩ := lone one found
    simp [atPort, Row.layout, row, counter, shape, replies]
  have many : (row bits bytes orders net slot s).layout ≠ none := by simpa [Row.layout_length, row] using one
  simp only [atPort, Row.layout_some many, Kept.focus, info_at found]
  simp [row, found, portInfo, counter, one]

theorem next_port (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q') :
    u.queues.val[i]? = some q' := by
  rw [update, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]

theorem same_links (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (link : q'.egress_link = q.egress_link) : Routing.links u = Routing.links s := by
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.mp found
  have look : (Routing.links s)[i]? = some q'.egress_link := by
    rw [Routing.links, List.getElem?_map, List.getElem?_eq_getElem lt, at', link]; rfl
  obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp look
  rw [Routing.links, update, List.map_set]
  exact (congrArg _ eq.symm).trans (List.set_getElem_self len)

/-- The selected port can replace its class order even when no byte
    counter changes, as happens on receipt of a PAUSE frame. -/
theorem row_replace_at (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (phys : u.physical_switch = s.physical_switch) (same : replies u = replies s)
    (other : ∀ j, i ≠ j → orderAt orders' slot j = orderAt orders slot j)
    (counters : bytes'.val[slot]? = bytes.val[slot]? ∨
      ∃ v v' b b', bytes.val[slot]? = some v ∧ bytes'.val[slot]? = some v' ∧
        v.val[i]? = some b ∧ v'.val = v.val.set i b')
    {k : Kept} (visible' : atPort (row bits bytes' orders' net slot u) i = k) :
    (row bits bytes' orders' net slot u).rest = putPort (row bits bytes orders net slot s) i k := by
  subst k
  have size : u.queues.val.length = s.queues.val.length := by simp [update]
  by_cases multi : (row bits bytes orders net slot s).layout = none
  · have next : (row bits bytes' orders' net slot u).layout = none := by
      simpa only [Row.layout_length, row, List.length_map, size] using multi
    rw [putPort_one multi, atPort_one next]
  have many : s.queues.val.length ≠ 1 := by simpa [Row.layout_length, row] using multi
  have after := next_port found update
  rw [atPort_eq after]
  refine row_install found after multi phys (by rw [update, List.map_set]) rfl rfl ?_ rfl rfl ?_
  · rcases counters with untouched | ⟨v, v', b, b', old, current, at', write⟩
    · simp only [counter, size, many, ↓reduceIte, untouched, Kept.writeByte_same]
    simp only [counter, size, many, ↓reduceIte, old, current, Kept.byteAt, Option.bind_some,
      write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, Option.map_some]
    exact (Kept.writeByte_set write).symm
  · intro j ne p t before later
    rw [update, List.getElem?_set_ne ne, before] at later
    cases later
    simp only [same, portInfo, other j ne]

theorem row_replace (found : s.queues.val[i]? = some q) (update : u.queues.val = s.queues.val.set i q')
    (phys : u.physical_switch = s.physical_switch) (same : replies u = replies s)
    (old : bytes.val[slot]? = some v) (current : bytes'.val[slot]? = some v')
    (at' : v.val[i]? = some b) (write : v'.val = v.val.set i b')
    {k : Kept} (visible' : atPort (row bits bytes' orders net slot u) i = k) :
    (row bits bytes' orders net slot u).rest = putPort (row bits bytes orders net slot s) i k :=
  row_replace_at found update phys same (fun _ _ => rfl)
    (.inr ⟨_, _, _, _, old, current, at', write⟩) visible'

end DispatchProof.SwitchArm

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion SwitchArm
open scoped HostArm

theorem moved_ports_at {bits : SentBits} {x y : Rust} {slot : Nat} {s u : image.SwitchState}
    (read : x.switch_states.val[slot]? = some s)
    (states : y.switch_states.val = x.switch_states.val.set slot u)
    (bytes : ∀ i, i ≠ slot → y.switch_queue_bytes.val[i]? = x.switch_queue_bytes.val[i]?)
    (orders : ∀ i, i ≠ slot → ∀ j, orderAt y.switch_pfc_orders i j = orderAt x.switch_pfc_orders i j)
    (links : Routing.links u = Routing.links s)
    (single : Routing.Inventory x.image x.switch_states.val)
    (hosts' : y.hosts = x.hosts) (timers : y.superseded_timers = x.superseded_timers)
    (whole : y.local_node = x.local_node) (net : y.image = x.image) (paths : KeepsPaths x y)
    (calm : HostArm.Calm x y) :
    Moved bits x y slot (row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s)
      (row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u) where
  old := row_at read
  new := by
    change y.switch_states.val.mapIdx (row bits y.switch_queue_bytes y.switch_pfc_orders y.image) =
      (x.switch_states.val.mapIdx (row bits x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot _
    rw [states, net, mapped_set]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases here : slot = i
    · simp [here]
    · have tables : portInfo y.switch_pfc_orders i = portInfo x.switch_pfc_orders i := by
        funext table j q
        simp only [portInfo, orders i (Ne.symm here)]
      cases x.switch_states.val[i]? <;> simp only [here, ite_false, Option.map_some, Option.map_none, row,
        bytes i (Ne.symm here), tables, orders i (Ne.symm here)]
  single := by rw [net, states]; exact Routing.Inventory.replace single read links
  hosts := HostArm.hosts_agree _ _ hosts' calm.ledger net
  timers := timers
  whole := whole
  net := net
  paths := paths
  calm := calm

theorem moved_ports {bits : SentBits} {x y : Rust} {slot : Nat} {s u : image.SwitchState}
    (read : x.switch_states.val[slot]? = some s)
    (states : y.switch_states.val = x.switch_states.val.set slot u)
    (bytes : ∀ i, i ≠ slot → y.switch_queue_bytes.val[i]? = x.switch_queue_bytes.val[i]?)
    (orders : y.switch_pfc_orders = x.switch_pfc_orders)
    (links : Routing.links u = Routing.links s)
    (single : Routing.Inventory x.image x.switch_states.val)
    (hosts' : y.hosts = x.hosts) (timers : y.superseded_timers = x.superseded_timers)
    (whole : y.local_node = x.local_node) (net : y.image = x.image) (paths : KeepsPaths x y)
    (calm : HostArm.Calm x y) :
    Moved bits x y slot (row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s)
      (row bits y.switch_queue_bytes x.switch_pfc_orders x.image slot u) := by
  have move := moved_ports_at (bits := bits) read states bytes
    (fun _ _ _ => by rw [orders]) links single hosts' timers whole net paths calm
  rw [orders] at move
  exact move

end DispatchProof.SwitchReady
