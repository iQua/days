import Proof.Round.Seats

/-! # The workers together are the serial engine at the start

The loader gives each LP some packets of the image (`resident`), and keeps some of them pinned (`pin`). `Handed` says which. If it holds, then the states that `new_local` returns for all LPs are
together the state that `new` returns: `whole_start` proves `Whole` for them, with all events of the image pending and no message on its way. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Start hiding State Packet Table packets
open DispatchProof.SwitchArm (packets saved)

variable {im : image.SimulationImage} {mode : scalar.ObservationMode} {left : Nat → Prop} {n : Node} {x y : State}

/-! ## Where the image has its packets -/

/-- The packets that wait at LP `n` in the image. -/
def waitsAt (im : image.SimulationImage) (n : Node) : List Nat := match n.kind with
  | .Host => (im.host_states.val[(home n).val]?).elim [] (·.queue.contents.map (·.val))
  | .Switch => (im.switch_states.val[(home n).val]?).elim [] lined

/-- The packets that LP `n` transmits in the image. -/
def sendsAt (im : image.SimulationImage) (n : Node) : List event.PayloadId := match n.kind with
  | .Host => (im.host_states.val[(home n).val]?).elim [] fun h => hostSends [h]
  | .Switch => (im.switch_states.val[(home n).val]?).elim [] fun s => switchSends [s]

/-- **A packet that the image has in transmission has its arrival among the events.** `arrives` ([Opens.lean](Opens.lean)) proves it for each image that the validator accepts. -/
def Arriving (im : image.SimulationImage) : Prop :=
  ∀ n ∈ im.nodes.val, ∀ p ∈ sendsAt im n, ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = p

/-- **What the loader gives to the worker of each LP.** -/
structure Handed (im : image.SimulationImage) (left : Nat → Prop) (resident : Node → List Packet) (pin : Node → Nat → Prop) (segments : Node → Slice Packet) : Prop where
  /-- Each packet is one that the serial engine keeps. -/
  known : ∀ n ∈ im.nodes.val, ∀ p ∈ resident n, p ∈ imported im
  /-- An LP gets each packet that waits there. -/
  waits : ∀ n ∈ im.nodes.val, ∀ q ∈ waitsAt im n, ∃ p ∈ resident n, p.id.val = q
  /-- It gets a packet for a reason: the packet waits there, or it is in transmission there, or an event brings it, or it is pinned. -/
  reason : ∀ n ∈ im.nodes.val, ∀ p ∈ resident n, p.id.val ∈ waitsAt im n ∨ p.id ∈ sendsAt im n ∨
    (∃ e ∈ im.initial_events.val, e.target = n.id ∧ (e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer ∧ ¬left p.id.val) ∧ e.payload = p.id) ∨ pin n p.id.val
  /-- An LP gets each packet that an event brings there. -/
  brings : ∀ n ∈ im.nodes.val, ∀ e ∈ im.initial_events.val, e.target = n.id → e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer → ∃ p ∈ resident n, p.id = e.payload
  /-- A pinned packet is there, and it is one that goes nowhere. -/
  pins : ∀ n ∈ im.nodes.val, ∀ q, pin n q → left q ∧ ∃ p ∈ resident n, p.id.val = q
  /-- The worker of a host pins the timer packets of its queue pairs: RoCE, Swift or HPCC. -/
  tokens : ∀ n ∈ im.nodes.val, n.kind = .Host → ∀ h, im.host_states.val[n.state_slot.val]? = some h → ∀ v ∈ h.generators.val, ∀ p ∈ im.initial_packets.val,
    Paces p.kind → p.flow = v.flow → pin n p.id.val
  /-- In a run with spraying only hosts pin packets. -/
  hosts : im.spray.isSome = true → ∀ n ∈ im.nodes.val, ∀ q, pin n q → n.kind = .Host
  /-- The worker of a host gets the TCP segments of the flows that start there. -/
  segments : ∀ n ∈ im.nodes.val, n.kind = .Host → (segments n).val = seeds im n

/-- **What the validator says of the image**, for the start of the workers. `x` is the serial state. -/
structure Checked (im : image.SimulationImage) (resident : Node → List Packet) (pin : Node → Nat → Prop) (x : State) : Prop where
  /-- The number of a flow is its place. -/
  dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i
  rooted : ∀ n ∈ im.nodes.val, n.kind = .Host → Rooted im n
  /-- There is no path choice for a packet that the serial engine does not keep, and none for a pinned packet. -/
  noted : ∀ p, packets x p = none → picked x.spray p = none
  quiet : ∀ n ∈ im.nodes.val, ∀ q, pin n q → picked x.spray q = none
  /-- Each packet at a switch has the path choice that it needs. -/
  routed : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ p ∈ resident n, Decided im x.spray p.id.val p

/-! ## The packets -/

theorem loaded_local {resident : List Packet} (Z : StartsLocal im n resident mode y) : Loaded im mode resident (sendsAt im n) y := by
  have role := Z.role
  have home' : (home n).val = n.state_slot.val := StoreProof.cast_u32 n.state_slot
  unfold sendsAt
  cases kind : n.kind with
  | Host => rw [kind] at role; obtain ⟨h, at', _, _, loaded⟩ := role; simp only [home', at', Option.elim_some]; exact loaded
  | Switch => rw [kind] at role; obtain ⟨s, at', _, _, loaded⟩ := role; simp only [home', at', Option.elim_some]; exact loaded

/-- An entry of the table at the start. -/
theorem initial_some {ps : List Packet} {sends : List event.PayloadId} {q : Nat} {e : Entry} (is : initial ps sends q = some e) :
    e.descriptor ∈ ps ∧ e.descriptor.id.val = q ∧ e.sourceTime = none ∧ e.resident.transmitters = (sends.map (·.val)).count q ∧ e.resident.terminal = false := by
  unfold initial at is
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp is
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl, rfl, rfl⟩

theorem initial_mem {ps : List Packet} {sends : List event.PayloadId} (one : (ps.map (·.id.val)).Nodup) {p : Packet} (mem : p ∈ ps) :
    ∃ e, initial ps sends p.id.val = some e ∧ e.descriptor = p := by
  cases is : initial ps sends p.id.val with
  | none =>
    unfold initial at is
    have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp is) p mem
    simp at this
  | some e =>
    obtain ⟨mem', id, _⟩ := initial_some is
    exact ⟨e, rfl, List.inj_on_of_nodup_map one mem' mem id⟩

/-- The count of an entry is the number of transmissions of the LP. -/
theorem initial_sent {ps : List Packet} {sends : List event.PayloadId} (there : ∀ p ∈ sends, p ∈ ps.map (·.id)) (q : Nat) :
    sent (initial ps sends q) = (sends.map (·.val)).count q := by
  cases is : initial ps sends q with
  | some e => exact (initial_some is).2.2.2.1
  | none =>
    refine (List.count_eq_zero.mpr fun mem => ?_).symm
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, mem, id⟩ := List.mem_map.mp (there p inside)
    unfold initial at is
    have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp is) d mem
    simp [id] at this

theorem high_copied (c : Option image.SwitchLinkControl) : Completion.high (c.map Cloned.copiedControl) = Completion.high c := by
  rcases c with _ | c
  · rfl
  · cases c <;> simp [Cloned.copiedControl, Completion.high, Cloned.copiedTrim]
    rename_i a; cases a.trim <;> rfl

theorem busy_copies {a b : List image.SwitchQueueState} (all : List.Forall₂ QueueCopy a b) : b.map (·.in_service) = a.map (·.in_service) ∧
    b.map Completion.waitingPackets = a.map Completion.waitingPackets := by
  induction all with
  | nil => exact ⟨rfl, rfl⟩
  | @cons a b _ _ one _ ih =>
    have here : Completion.waitingPackets b = Completion.waitingPackets a := by
      rw [Completion.waitingPackets, Completion.waitingPackets, one.2, one.1]
      exact congrArg (· ++ _) (high_copied a.pfc)
    exact ⟨by rw [List.map_cons, List.map_cons, ih.1, one.1], by rw [List.map_cons, List.map_cons, ih.2, here]⟩

theorem lined_contents (s : image.SwitchState) : lined s = (s.queues.val.map Completion.waitingPackets).flatMap fun l => l.map (·.val) := by
  simp [lined, List.flatMap_map]

/-- A copy of a switch has the same packets waiting, and the same in transmission. -/
theorem switch_same {s c : image.SwitchState} (copy : SwitchCopy s c) : lined c = lined s ∧ switchSends [c] = switchSends [s] := by
  refine ⟨by rw [lined_contents, lined_contents, (busy_copies copy.2).2], ?_⟩
  have := congrArg (List.filterMap id) (busy_copies copy.2).1
  simpa [switchSends, List.filterMap_map] using this

/-! ## The serial state at an LP -/

theorem home_slot (n : Node) : (home n).val = n.state_slot.val := StoreProof.cast_u32 n.state_slot

/-- What the serial engine has at LP `n` is what the image has there. -/
theorem at_node (start : Starts im mode x) {resident : List Packet} (Z : StartsLocal im n resident mode y) :
    lines x n = waitsAt im n ∧ ∀ q, serves x n q = ((sendsAt im n).map (·.val)).count q := by
  have role := Z.role
  unfold lines waitsAt serves sendsAt
  cases kind : n.kind with
  | Host =>
    rw [kind] at role
    obtain ⟨h, at', _⟩ := role
    rw [← home_slot] at at'
    obtain ⟨c, there, copy⟩ : ∃ c, (HostArm.states x.hosts)[(home n).val]? = some c ∧ HostCopy h c := by
      have low := (List.getElem?_eq_some_iff.mp at').1
      have low' := start.hosts.length_eq ▸ low
      have := (List.forall₂_iff_get.mp start.hosts).2 _ low low'
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at').2] at this
      exact ⟨_, List.getElem?_eq_getElem low', this⟩
    simp only [at', there, Option.elim_some, copy.2, true_and]
    intro q
    rw [copy.1]
    cases busy : h.in_service <;> simp [hostSends, busy, List.count_cons]
  | Switch =>
    rw [kind] at role
    obtain ⟨s, at', _⟩ := role
    rw [← home_slot] at at'
    obtain ⟨c, there, copy⟩ : ∃ c, x.switch_states.val[(home n).val]? = some c ∧ SwitchCopy s c := by
      have low := (List.getElem?_eq_some_iff.mp at').1
      have low' := start.switches.length_eq ▸ low
      have := (List.forall₂_iff_get.mp start.switches).2 _ low low'
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at').2] at this
      exact ⟨_, List.getElem?_eq_getElem low', this⟩
    simp only [vec, at', there, Option.elim_some]
    refine ⟨(switch_same copy).1, fun q => ?_⟩
    rw [← (switch_same copy).2, ← busy_count]
    simp [switchSends]

/-- One LP does not transmit a packet more often than the image does. -/
theorem fewer_sends (q : Nat) : ((sendsAt im n).map (·.val)).count q ≤ ((hostSends im.host_states.val ++ switchSends im.switch_states.val).map (·.val)).count q := by
  rw [List.map_append, List.count_append]
  unfold sendsAt
  cases kind : n.kind with
  | Host =>
    cases at' : im.host_states.val[(home n).val]? with
    | none => simp
    | some h =>
      have : (hostSends [h]).Sublist (hostSends im.host_states.val) := (List.singleton_sublist.mpr (List.mem_of_getElem? at')).filterMap _
      exact Nat.le_add_right_of_le ((this.map _).count_le q)
  | Switch =>
    cases at' : im.switch_states.val[(home n).val]? with
    | none => simp
    | some s =>
      obtain ⟨a, b, eq⟩ := List.append_of_mem (List.mem_of_getElem? at')
      have : (switchSends [s]).Sublist (switchSends im.switch_states.val) := by
        rw [eq]; simp only [switchSends, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      exact Nat.le_add_left_of_le ((this.map _).count_le q)

/-! ## The workers -/

/-- What the loader's packets give for LP `n`: the entries of the two tables. -/
structure Alike (n : Node) (left : Nat → Prop) (x y : State) (resident : List Packet) : Prop where
  copy : ∀ q b, packets y q = some b → b.descriptor ∈ resident ∧ b.descriptor.id.val = q ∧ b.sourceTime = none ∧ ∃ a, packets x q = some a ∧ a.descriptor = b.descriptor ∧
    a.sourceTime = none ∧ a.resident.terminal = false ∧ b.resident.transmitters ≤ a.resident.transmitters
  there : ∀ p ∈ resident, ∃ b, packets y p.id.val = some b ∧ b.descriptor = p
  counts : ∀ q, sent (packets y q) = serves x n q

theorem alike (start : Starts im mode x) {resident : Node → List Packet} {pin : Node → Nat → Prop} {segments : Node → Slice Packet} (H : Handed im left resident pin segments)
    (mem : n ∈ im.nodes.val) (Z : StartsLocal im n (resident n) mode y) : Alike n left x y (resident n) := by
  have loaded := loaded_local Z
  have table : packets y = initial (resident n) (sendsAt im n) := loaded.table
  have serial : packets x = initial (imported im) (hostSends im.host_states.val ++ switchSends im.switch_states.val) := start.table
  refine ⟨fun q b is => ?_, fun p inside => ?_, fun q => ?_⟩
  · rw [table] at is
    obtain ⟨inside, id, time, count, _⟩ := initial_some is
    obtain ⟨a, is', same'⟩ := initial_mem (sends := hostSends im.host_states.val ++ switchSends im.switch_states.val) start.distinct (H.known n mem _ inside)
    rw [id, ← serial] at is'
    obtain ⟨_, _, time', count', live⟩ := initial_some (serial ▸ is')
    exact ⟨inside, id, time, a, is', same', time', live, by rw [count, count']; exact fewer_sends q⟩
  · obtain ⟨e, is, same'⟩ := initial_mem (sends := sendsAt im n) loaded.distinct inside
    exact ⟨e, table ▸ is, same'⟩
  · rw [table, initial_sent loaded.resident, (at_node start Z).2]

/-- **At the start the state of each worker is its part of the serial state.** -/
theorem part_start (start : Starts im mode x) (X : Loads im x) {resident : Node → List Packet} {pin : Node → Nat → Prop} {segments : Node → Slice Packet}
    (H : Handed im left resident pin segments) (C : Checked im resident pin x) (mem : n ∈ im.nodes.val) (Z : StartsLocal im n (resident n) mode y) (Y : LoadsLocal im n (segments n) y)
    (rests : ∀ q ∈ lines x n, serves x n q = 0) : Part n x y := by
  have loaded := loaded_local Z
  have A := alike start H mem Z
  obtain ⟨lined', _⟩ := at_node start Z
  -- a packet that waits there is there, and is not in transmission
  have waits : ∀ q ∈ waitsAt im n, ∃ a b, packets x q = some a ∧ packets y q = some b ∧ a.descriptor = b.descriptor ∧ b.resident.transmitters = 0 ∧ a.sourceTime = b.sourceTime := fun q inside => by
    obtain ⟨p, given, rfl⟩ := H.waits n mem q inside
    obtain ⟨b, is, _⟩ := A.there p given
    obtain ⟨_, _, time, a, is', same', time', _, _⟩ := A.copy _ b is
    have := A.counts p.id.val
    rw [is, rests _ (lined' ▸ inside)] at this
    exact ⟨a, b, is', is, same', this, time'.trans time.symm⟩
  have copy : ∀ q b, packets y q = some b → ∃ a, packets x q = some a ∧ Copy (saved x.packets q) a b := fun q b is => by
    obtain ⟨_, _, _, a, is', same', _, live, few⟩ := A.copy q b is
    exact ⟨a, is', ⟨fun _ => by rw [start.clean, uncut_zero, same']; exact .refl _, few, fun _ => ⟨same', live⟩⟩⟩
  have sprays := sprays_agree X Y loaded.store C.dense C.noted
  have image : y.image = x.image := loaded.image.trans start.image.symm
  have role := Z.role
  cases kind : n.kind with
  | Host =>
    rw [kind] at role
    obtain ⟨h, at', ⟨c, states, copied⟩, noSwitch, _⟩ := role
    have K := hosting X start Y kind (H.segments n mem kind) (C.rooted n mem kind)
    obtain ⟨h', c', i, here, copied', seat, seat'⟩ := K.seat
    rw [← home_slot] at at'
    cases at'.symm.trans here
    have line : waiting y = waitsAt im n := by
      unfold waiting waitsAt
      rw [seat, kind]; simp only [Option.elim_some, here, copied'.2]
    have none' : vec y.switch_states 0 = none := by simp [vec, noSwitch]
    exact
      { whole := start.whole, mine := Z.owner, net := image, mode := loaded.mode.trans start.mode.symm
        sprays := start.image ▸ sprays
        role := by unfold Role; rw [kind]; exact ⟨none', by simp [slice, List.length_eq_zero_iff.mp (Y.queues.long.trans (by rw [noSwitch]; rfl))]⟩
        selective := by rw [start.image]; exact K.selective
        hosts := fun a is => by rw [seat] at is; cases is; exact seat'
        switches := fun a is => by rw [none'] at is; cases is
        bytes := fun a is => by simp [slice, List.length_eq_zero_iff.mp (Y.queues.long.trans (by rw [noSwitch]; rfl))] at is
        orders := fun no => by rw [kind] at no; cases no
        store := start.store, lstore := loaded.store, bare := loaded.clean
        held := fun q => ⟨copy q, fun inside => by
          obtain ⟨a, b, is, is', _, zero, time⟩ := waits q (line ▸ inside)
          exact ⟨a, b, is, is', zero, time⟩⟩
        segments := by rw [start.image]; exact K.segments
        sorted := K.sorted
        finds := by rw [start.image]; exact K.finds
        level := K.level
        scales := fun _ => K.scales
        rests := fun q inside => by simp [queued, none'] at inside }
  | Switch =>
    rw [kind] at role
    obtain ⟨s, at', noHost, ⟨c, states, copied⟩, _⟩ := role
    rw [← home_slot] at at'
    have role' := Y.role
    rw [kind] at role'
    obtain ⟨s', c', here, clone, states', flag, empty⟩ := role'
    cases at'.symm.trans here
    cases (List.cons.inj (states.symm.trans states')).1
    have mine : vec y.switch_states 0 = some c := by simp [vec, states]
    have serial : vec x.switch_states (home n).val = some c := by
      have low := (List.getElem?_eq_some_iff.mp here).1
      have low' := X.switches.length_eq ▸ low
      have := (List.forall₂_iff_get.mp X.switches).2 _ low low'
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp here).2] at this
      unfold vec
      rw [List.getElem?_eq_getElem low']
      exact congrArg some (same (this.symm.trans clone))
    have line : lined c = waitsAt im n := by
      unfold waitsAt
      rw [kind]; simp only [Option.elim_some, here, (switch_same copied).1]
    have none' : seats y.hosts 0 = none := by rw [noHost]; rfl
    obtain ⟨⟨row, bytes, bytes'⟩, orders⟩ := X.queues.agrees Y.queues start.store loaded.store image serial mine fun q inside => by
      obtain ⟨a, b, is, is', same', _⟩ := waits q (line ▸ inside)
      show (packets x q).map _ = (packets y q).map _
      rw [is, is', Option.map_some, Option.map_some, same']
    have other : ∀ f, owns im n f = false := fun f => by simp [owns, hosts, kind]
    exact
      { whole := start.whole, mine := Z.owner, net := image, mode := loaded.mode.trans start.mode.symm
        sprays := start.image ▸ sprays
        role := by unfold Role; rw [kind]; exact none'
        selective := by rw [flag]; simp [selects, hosts, kind]
        hosts := fun a is => by rw [none'] at is; cases is
        switches := fun a is => by rw [mine] at is; cases is; exact serial
        bytes := fun a is => by rw [show slice y.switch_queue_bytes 0 = some row from bytes'] at is; cases is; exact bytes
        orders := fun _ => orders
        store := start.store, lstore := loaded.store, bare := loaded.clean
        held := fun q => ⟨copy q, fun inside => by simp [waiting, none'] at inside⟩
        segments := by
          rw [start.image]
          have : (TcpLedger.slice (owns im n) x.tcp_sent_segments).entries = [] := List.filter_eq_nil_iff.mpr fun e _ => by simp [other]
          cases h : y.tcp_sent_segments; cases h' : TcpLedger.slice (owns im n) x.tcp_sent_segments
          rw [h] at empty; rw [h'] at this; simp only at empty this; rw [empty, this]
        sorted := start.sorted
        finds := fun s i is => by rw [none'] at is; cases is
        level := by rw [noHost]; rfl
        scales := fun no => by rw [kind] at no; cases no
        rests := fun q inside => by
          obtain ⟨_, b, _, is, _, zero, _⟩ := waits q (line ▸ by simpa [queued, mine] using inside)
          exact ⟨b, is, zero⟩ }

/-- The seats of the workers at the start: each LP has its events of the image. -/
noncomputable def seated (m : Mark) (pending : List Event) (y : Node → State) (n : Node) : Seat := ⟨y n, here m pending [] n⟩

/-- **The workers together are the serial engine at the start.** `left` are the packets that go nowhere, and `pending` the events of the image. -/
theorem whole_start {m : Mark} (start : Starts im mode x) (X : Loads im x) {y : Node → State} {resident : Node → List Packet} {pin : Node → Nat → Prop} {segments : Node → Slice Packet}
    (H : Handed im left resident pin segments) (C : Checked im resident pin x) (Z : ∀ n ∈ im.nodes.val, StartsLocal im n (resident n) mode (y n))
    (Y : ∀ n ∈ im.nodes.val, LoadsLocal im n (segments n) (y n)) {pending : List Event} (S : Settled left x pending) (events : ∀ e, e ∈ pending ↔ ∃ a ∈ im.initial_events.val, project m a = e) :
    Whole m left pin (x, y) x pending [] (seated m pending y) := by
  have same' : ∀ n, n ∈ x.image.nodes.val → n ∈ im.nodes.val := fun n mem => start.image ▸ mem
  refine ⟨fun n mem => ?_, fun n mem kind => ?_, fun n mem => ?_, fun n mem => rfl, fun n mem q => ?_, fun n mem q idle => ?_, fun n mem e there brings => ?_, fun n mem q pinned => ?_, ⟨by simp, fun f no => (nomatch no)⟩, ?_, fun n mem q old => ?_, fun i _ => ?_⟩
  · exact part_start start X H C (same' n mem) (Z n (same' n mem)) (Y n (same' n mem)) (S.rests n mem)
  · obtain ⟨_, _, _, _, _, seat, _⟩ := (hosting X start (Y n (same' n mem)) kind (H.segments n (same' n mem) kind) (C.rooted n (same' n mem) kind)).seat
    rw [show (seated m pending y n).state = y n from rfl, seat]; simp
  · exact (loaded_local (Z n (same' n mem))).unused.timers
  · exact (alike start H (same' n mem) (Z n (same' n mem))).counts q
  · obtain ⟨b, is, zero⟩ := idle
    have A := alike start H (same' n mem) (Z n (same' n mem))
    obtain ⟨given, rfl, _⟩ := A.copy q b is
    obtain ⟨lined', served⟩ := at_node start (Z n (same' n mem))
    rcases H.reason n (same' n mem) _ given with inside | busy | ⟨e, listed, target, kind, eq⟩ | pinned
    · exact ⟨.line n.id.val, ⟨n, mem, rfl, lined' ▸ inside⟩, rfl⟩
    · have count := A.counts b.descriptor.id.val
      rw [show packets (y n) b.descriptor.id.val = some b from is, served] at count
      have : 0 < ((sendsAt im n).map (·.val)).count b.descriptor.id.val := List.count_pos_iff.mpr (List.mem_map_of_mem busy)
      rw [← count] at this
      exact absurd zero (Nat.pos_iff_ne_zero.mp this)
    · refine ⟨.way (project m e), ⟨(events _).mpr ⟨e, listed, rfl⟩, ?_, by rw [show (project m e).payload = e.payload.val from rfl, eq]⟩, by rw [show (project m e).target = e.target.val from rfl, target], by simp⟩
      rcases kind with kind | kind | ⟨kind, no⟩
      · exact .inl (congrArg EventProof.kind kind)
      · exact .inr (.inl (congrArg EventProof.kind kind))
      · exact .inr (.inr ⟨congrArg EventProof.kind kind, by rw [show (project m e).payload = e.payload.val from rfl, eq]; exact no⟩)
    · exact ⟨.left, (H.pins n (same' n mem) _ pinned).1, pinned⟩
  · obtain ⟨inside, home⟩ := List.mem_filter.mp there
    obtain ⟨a, listed, rfl⟩ := (events e).mp inside
    have target : a.target = n.id := UScalar.eq_of_val_eq (of_decide_eq_true home).1
    obtain ⟨p, given, id⟩ := H.brings n (same' n mem) a listed target (by
      rcases brings with kind | kind | ⟨kind, _⟩
      · exact .inl (kind_injective kind)
      · exact .inr (.inl (kind_injective kind))
      · exact .inr (.inr (kind_injective kind)))
    obtain ⟨b, is, _⟩ := (alike start H (same' n mem) (Z n (same' n mem))).there p given
    rw [id] at is
    exact fun no => nomatch is.symm.trans no
  · obtain ⟨gone, p, given, rfl⟩ := H.pins n (same' n mem) q pinned
    have A := alike start H (same' n mem) (Z n (same' n mem))
    obtain ⟨b, is, _⟩ := A.there p given
    obtain ⟨_, _, _, a, is', eq, _⟩ := A.copy _ b is
    exact ⟨gone, C.quiet n (same' n mem) _ pinned, b, is, fun z there => by cases is'.symm.trans there; exact eq.symm⟩
  · exact ⟨[], [], .nil _, .nil, fun c no => (nomatch no), fun n mem => .nil _⟩
  · exact ((sprays_exact X (Y n (same' n mem)) (loaded_local (Z n (same' n mem))).store C.dense C.noted).2 q old).elim
  · rw [start.image]
    have loaded := X.sprays
    cases has : im.spray with
    | none => rw [has] at loaded; rw [loaded]; rfl
    | some plan =>
      rw [has] at loaded
      obtain ⟨rt, is, made⟩ := loaded
      simp only [memoryAt, is, Option.bind_some, AdaptiveProof.Initial.load_rows.1 made]

/-- What the stores of the workers show at the start. `bare`: in a run without Swift no host has a sender or a receiver of Swift. -/
theorem formed_start (start : Starts im mode x) (X : Loads im x) {resident : Node → List Packet} {pin : Node → Nat → Prop} {segments : Node → Slice Packet}
    (H : Handed im left resident pin segments) (C : Checked im resident pin x) (mem : n ∈ im.nodes.val) (Z : StartsLocal im n (resident n) mode y) (Y : LoadsLocal im n (segments n) y)
    (rests : ∀ q ∈ lines x n, serves x n q = 0) {F : Bool} (bare : F = false → ∀ h ∈ im.host_states.val, Bare h) : Formed F n y := by
  refine ⟨fun off => ?_, fun _ kind none' h here => ?_, fun kind p b is => ?_⟩
  · cases kind : n.kind with
    | Host =>
      have K := hosting X start Y kind (H.segments n mem kind) (C.rooted n mem kind)
      obtain ⟨h, _, _, here, _⟩ := K.seat
      exact (K.plain h here).mpr (bare off h (List.mem_of_getElem? here))
    | Switch =>
      have role := Z.role
      rw [kind] at role
      obtain ⟨_, _, noHost, _⟩ := role
      rw [swifted, noHost]
  · have K := hosting X start Y kind (H.segments n mem kind) (C.rooted n mem kind)
    rw [(part_start start X H C mem Z Y rests).net, start.image] at here
    exact (K.plain h here).mp none'
  · have P := part_start start X H C mem Z Y rests
    obtain ⟨given, rfl, _⟩ := (alike start H mem Z).copy p b is
    refine (Decided.part P (by rw [is]; simp)).mpr ?_
    rw [start.image]; exact C.routed n mem kind _ given

end RoundProof.Opening
