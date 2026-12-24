import Proof.Round.Start
import Proof.Round.Standing
import Proof.Accept.Run

/-! # What the validator says for the start of the workers

`Checked` lists what `whole_start` needs of the image beside what the loader does (`Handed`). Here it follows from the acceptance of the image and from the run of the serial engine:
the numbers of the flows, the hosts of the senders, and the path choices, which the validator allows only for packets that wait, are in transmission, or are on a link. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Start hiding State Packet Table packets
open DispatchProof.SwitchArm (packets)
open DispatchProof.Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {im : image.SimulationImage} {mode : scalar.ObservationMode} {n : Node} {x : State}

/-- **Each sender of the image is at the source of its flow.** -/
theorem rooted_of (E : Shipped r t SWIFT) (dense : ∀ (i : Nat) w, r.net.flows.val[i]? = some w → w.id.val = i)
    (slots : Slots.Exact .Host r.net.nodes.val r.net.host_states.val.length) (mem : n ∈ r.net.nodes.val) (kind : n.kind = .Host) : Rooted r.net n := by
  intro i h at' v inside
  obtain ⟨m, member, own⟩ := List.mem_filterMap.mp ((slots.2 i).mpr (List.getElem?_eq_some_iff.mp at').1)
  have ⟨host, slot⟩ : m.kind = .Host ∧ m.state_slot.val = i := by
    split at own
    · next is => exact ⟨(by cases kind' : m.kind with | Host => rfl | Switch => rw [kind'] at is; cases is), Option.some.inj own⟩
    · cases own
  obtain ⟨f, listed, flow, source⟩ := E.shared.mapped.placed (descriptor m) (E.shared.declared m member) (congrArg role host) h
    (by rw [show (descriptor m).stateSlot = m.state_slot.val from rfl, slot]; exact at') v inside
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp listed
  have there' : r.net.flows.val[j]? = some f := by rw [← slice_val]; exact there
  have number := dense j f there'
  have less : j < r.net.flows.val.length := (List.getElem?_eq_some_iff.mp there').1
  have cast : (UScalar.cast .Usize v.flow : Usize).val = j := by
    rw [← flow, UScalar.cast_val_eq, number]
    exact Nat.mod_eq_of_lt (less.trans_le (by have := r.net.flows.property; scalar_tac))
  have fits' : LocalProof.fits v.flow = true := by rw [LocalProof.fits, cast, ← flow, number]; simp
  have : owns r.net n v.flow = decide (m.id = n.id) := by
    simp only [owns, LocalProof.hosts, kind, fits', cast, there, Bool.true_and, Option.any_some]
    exact decide_eq_decide.mpr ⟨fun eq => UScalar.eq_of_val_eq (source.symm.trans (congrArg UScalar.val eq)), fun eq => UScalar.eq_of_val_eq (source.trans (congrArg UScalar.val eq))⟩
  rw [this]
  refine decide_eq_decide.mpr ⟨fun eq => ?_, fun eq => ?_⟩
  · have : descriptor m = descriptor n := List.inj_on_of_nodup_map E.machine.ids (E.shared.declared m member) (E.shared.declared n mem) (congrArg UScalar.val eq)
    rw [home_slot, ← slot]; exact congrArg (·.stateSlot) this
  · have : descriptor m = descriptor n := HostArm.sole E.machine.owned (E.shared.declared m member) (E.shared.declared n mem)
      ⟨by rw [show (descriptor m).kind = role m.kind from rfl, host, ← kind]; rfl, by rw [home_slot] at eq; exact slot.trans eq⟩
    exact UScalar.eq_of_val_eq (congrArg (·.id) this)

/-! ## The path choices -/

/-- A packet at an LP waits there or is in transmission there. -/
theorem held_at {d : Node} {q : Nat} {w : Bool} : (q, w) ∈ heldAt im d ↔ (w = true ∧ q ∈ waitsAt im d) ∨ (w = false ∧ q ∈ (sendsAt im d).map (·.val)) := by
  have one : ∀ (l : List event.PayloadId) (o : Option event.PayloadId), (q, w) ∈ Owners.held l o ↔ (w = true ∧ q ∈ l.map (·.val)) ∨ (w = false ∧ q ∈ o.toList.map (·.val)) := by
    intro l o; cases w <;> simp [Owners.held]
  unfold heldAt Owners.nodeHeld waitsAt sendsAt
  rw [home_slot]
  cases d.kind with
  | Host =>
    dsimp only
    cases im.host_states.val[d.state_slot.val]? with
    | none => simp
    | some h =>
      simp only [Option.elim_some, Owners.hostHeld, one, hostSends]
      cases busy : h.in_service <;> simp [busy, eq_comm]
  | Switch =>
    dsimp only
    cases im.switch_states.val[d.state_slot.val]? with
    | none => simp
    | some s =>
      simp only [Option.elim_some, Owners.switchHeld, List.mem_flatMap, one, lined, switchSends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_filterMap, List.mem_filterMap]
      constructor
      · rintro ⟨u, inside, ⟨is, mem⟩ | ⟨is, mem⟩⟩
        · exact .inl ⟨is, u, inside, mem⟩
        · refine .inr ⟨is, u, inside, ?_⟩
          cases busy : u.in_service <;> rw [busy] at mem <;> simp_all
      · rintro (⟨is, u, inside, mem⟩ | ⟨is, u, inside, mem⟩)
        · exact ⟨u, inside, .inl ⟨is, mem⟩⟩
        · refine ⟨u, inside, .inr ⟨is, ?_⟩⟩
          cases busy : u.in_service <;> rw [busy] at mem <;> simp_all

/-- **The image has the arrival of each packet in transmission.** The validator asks for it (`Accepted.arriving`). -/
theorem arrives {HPCC SPRAY : Bool} {last : DispatchProof.Accept.Notes} (a : DispatchProof.Accept.Accepted HPCC SPRAY SWIFT im last) : Arriving im := by
  obtain ⟨_, V⟩ : ∃ via, Start.Passed im via := by
    have p := a.premises.1
    cases SWIFT with
    | false => exact ⟨_, p.toPassed⟩
    | true => obtain ⟨rfl, rfl, p⟩ := p; exact ⟨_, p.toPassed⟩
  intro n mem p sends
  obtain ⟨e, listed, kind, _, id⟩ := (Start.completions_match V.services V.nodes V.targets V.one).2 n mem p.val (held_at.mpr (.inr ⟨rfl, List.mem_map_of_mem sends⟩))
  obtain ⟨f, arrival, comes, same⟩ := a.arriving e listed kind
  exact ⟨f, arrival, comes, same.trans (UScalar.eq_of_val_eq id)⟩

variable {left : Nat → Prop} {pin : Node → Nat → Prop} {resident : Node → List Packet} {segments : Node → Slice Packet}

/-- The serial engine starts with the choices of the image. -/
theorem picked_start (start : Starts im mode x) (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (q : Nat) :
    picked x.spray q = im.spray.bind fun plan => choices plan.packet_choices.val q := by
  have sprayed := start.sprayed few
  unfold Start.Sprayed at sprayed
  cases is : im.spray with
  | none => rw [is] at sprayed; simp only at sprayed; rw [sprayed]; rfl
  | some plan =>
    rw [is] at sprayed
    obtain ⟨runtime, eq, _, table, _⟩ := sprayed
    rw [eq]; exact congrFun table q

/-- **A packet with a path choice** waits at an LP, is in transmission, or is on a link. -/
theorem chosen_place (start : Starts im mode x) (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (lively : Lively im) {q : Nat}
    (some' : picked x.spray q ≠ none) : im.spray.isSome = true ∧ ((∃ d ∈ im.nodes.val, q ∈ waitsAt im d) ∨ (∃ d ∈ im.nodes.val, q ∈ (sendsAt im d).map (·.val)) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload.val = q) := by
  rw [picked_start start few] at some'
  cases is : im.spray with
  | none => rw [is] at some'; exact absurd rfl some'
  | some plan =>
    rw [is] at some'
    obtain ⟨c, inside, rfl⟩ := choices_listed _ some'
    obtain ⟨p, _, id, place⟩ := lively.listed plan is c inside
    refine ⟨rfl, ?_⟩
    rcases place with ⟨d, declared, w, held⟩ | ⟨e, listed, kind, eq⟩
    · rw [id] at held
      exact (held_at.mp held).elim (fun h => .inl ⟨d, declared, h.2⟩) fun h => .inr (.inl ⟨d, declared, h.2⟩)
    · exact .inr (.inr ⟨e, listed, kind, by rw [eq, id]⟩)

/-- **What the start of the workers needs of the image.** `S` says that the serial run is settled at its start, and `sources` that no switch is the target of the first packet of a source or of a timer. -/
theorem checked_of {m : Mark} {pending : List Event} (start : Starts im mode x) (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (lively : Lively im)
    (dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i) (rooted : ∀ n ∈ im.nodes.val, n.kind = .Host → Rooted im n)
    (S : Settled left x pending) (events : ∀ e ∈ im.initial_events.val, project m e ∈ pending)
    (at' : ∀ n ∈ im.nodes.val, lines x n = waitsAt im n)
    (sources : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival ∨ e.kind = .PacingTimer → ∀ n ∈ im.nodes.val, e.target = n.id → n.kind = .Host)
    (arriving : im.spray.isSome = true → Arriving im) (H : Handed im left resident pin segments) : Checked im resident pin x := by
  have declared : ∀ n, n ∈ im.nodes.val ↔ n ∈ x.image.nodes.val := fun n => by rw [start.image]
  refine ⟨dense, rooted, fun q none' => ?_, fun n mem q pinned => ?_, fun n mem switch p given need => ?_⟩
  · by_contra some'
    obtain ⟨_, place⟩ := chosen_place start few lively some'
    have stored : ∀ {s}, At left x pending q s → False := fun here => by obtain ⟨_, is, _⟩ := S.stored q _ here; rw [none'] at is; cases is
    rcases place with ⟨d, own, inside⟩ | ⟨d, own, inside⟩ | ⟨e, listed, kind, eq⟩
    · exact stored (s := .line d.id.val) ⟨d, (declared d).mp own, rfl, at' d own ▸ inside⟩
    · have : 0 < ((hostSends im.host_states.val ++ switchSends im.switch_states.val).map (·.val)).count q := (List.count_pos_iff.mpr inside).trans_le (fewer_sends q)
      obtain ⟨p, sends, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp this)
      obtain ⟨u, imports, id⟩ := List.mem_map.mp (start.resident p sends)
      obtain ⟨a, is, _⟩ := initial_mem (sends := hostSends im.host_states.val ++ switchSends im.switch_states.val) start.distinct imports
      rw [id] at is
      rw [show packets x p.val = some a from (congrFun start.table _).trans is] at none'; cases none'
    · exact stored (s := .way (project m e)) ⟨events e listed, .inl (congrArg EventProof.kind kind), eq⟩
  · by_contra some'
    obtain ⟨on, place⟩ := chosen_place start few lively some'
    obtain ⟨gone, _⟩ := H.pins n mem q pinned
    have alone : ∀ {s}, At left x pending q s → s = .left := fun here => S.one q _ _ here gone
    rcases place with ⟨d, own, inside⟩ | ⟨d, own, inside⟩ | ⟨e, listed, kind, eq⟩
    · cases alone (s := .line d.id.val) ⟨d, (declared d).mp own, rfl, at' d own ▸ inside⟩
    · obtain ⟨p, sends, eq⟩ := List.mem_map.mp inside
      obtain ⟨e, listed, kind, is⟩ := arriving on d own p sends
      cases alone (s := .way (project m e)) ⟨events e listed, .inl (congrArg EventProof.kind kind), (congrArg UScalar.val is).trans eq⟩
    · cases alone (s := .way (project m e)) ⟨events e listed, .inl (congrArg EventProof.kind kind), eq⟩
  · have initial : p ∈ im.initial_packets.val := (List.mem_filter.mp (H.known n mem p given)).1
    have on : im.spray.isSome = true := by
      unfold HostArm.sprays at need
      cases is : im.spray with
      | none => simp [is] at need
      | some => rfl
    have path := lively.paths p initial (by
      rcases H.reason n mem p given with waits | sends | ⟨e, listed, target, kind, eq⟩ | pinned
      · exact .inl ⟨n, mem, true, held_at.mpr (.inl ⟨rfl, waits⟩)⟩
      · exact .inl ⟨n, mem, false, held_at.mpr (.inr ⟨rfl, List.mem_map_of_mem sends⟩)⟩
      · rcases kind with kind | kind | ⟨kind, _⟩
        · exact .inr ⟨e, listed, kind, eq⟩
        · rw [sources e listed (.inl kind) n mem target] at switch; cases switch
        · rw [sources e listed (.inr kind) n mem target] at switch; cases switch
      · rw [H.hosts on n mem _ pinned] at switch; cases switch) need
    intro none'
    rw [picked_start start few] at none'
    refine path ?_
    unfold imagePath
    cases is : im.spray with
    | none => rfl
    | some plan =>
      rw [is] at none'
      change choices plan.packet_choices.val p.id.val = none at none'
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases im.initial_packets.val.find? fun q => decide (q.id = p.id) with
      | none => rfl
      | some q =>
        simp only [Option.bind_some, none', Option.bind_none]
        split <;> [skip; rfl]
        cases entryOf plan q.flow with
        | none => rfl
        | some f => simp

/-! ## Swift -/

private theorem hosts_loop {hs : Slice image.HostState} (n : Nat) : ∀ {i : Usize}, hs.val.length - i.val = n → scalar.swift.hosts_have_swift_loop hs i = ok false →
    ∀ (j : Nat) h, i.val ≤ j → hs.val[j]? = some h → Bare h := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run j h le at'
    have inside : j < hs.val.length := (List.getElem?_eq_some_iff.mp at').1
    rw [scalar.swift.hosts_have_swift_loop] at run
    split at run
    swap
    · rename_i done
      have : ¬i.val < hs.val.length := by simpa using done
      omega
    obtain ⟨h', read, run⟩ := Start.bound run
    obtain ⟨b, test, run⟩ := Start.bound run
    cases b with
    | true => simp only [ite_true] at run; cases Start.same run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨k, step, run⟩ := Start.bound run
      have step := Start.next step
      rcases Nat.eq_or_lt_of_le le with eq | past
      · subst eq
        cases (slice_at read).symm.trans at'
        exact (swift_test test).mp rfl
      · exact ih _ (by omega) rfl run j h (by omega) at'

/-- In an image without Swift no host has a receiver or a sender of Swift. -/
theorem bare_of (run : scalar.image_has_swift im = ok false) : ∀ h ∈ im.host_states.val, Bare h := by
  intro h mem
  unfold scalar.image_has_swift scalar.swift.image_has_swift at run
  obtain ⟨b, test, run⟩ := Start.bound run
  cases b with
  | true => simp only [ite_true] at run; cases Start.same run
  | false =>
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
    exact hosts_loop _ rfl test j h (Nat.zero_le _) (by rw [slice_val]; exact at')

/-! ## The first point of the rounds -/

section
variable [Ord M] {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {log : List (Visit HeapT M State)} {last' : DispatchProof.Accept.Notes}
  {last : Queue HeapT M} {final : State} {before : MachineState Rows} {y : Node → State}

omit [Ord M] in
/-- **The workers together are the serial engine at the start of a run.** `new` returned the state `x` of the serial engine, and for each LP `new_local` returned the state `y n` for the packets
    `resident n` and the segments `segments n`. If the loader gave each LP the packets that `Handed` names, then `Shipped.multicore` applies: `Whole`, `Formed` and `Pinned` hold for the states `y`, each
    with the events of its LP. -/
theorem opens (a : DispatchProof.Accept.Accepted HPCC SPRAY SWIFT im last') (packets : im.initial_packets.val.length ≤ 2 ^ 30) (wire : (placed im).length ≤ 2 ^ 30)
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {T : Type} {src : Node → TcpProof.Bank.Next T Packet} {it : Node → T}
    (locals : ∀ n ∈ im.nodes.val, TcpProof.Bank.Reads (src n) (it n) (resident n) ∧ (resident n).length ≤ 2 ^ 30 ∧
      scalar.TransitionState.new_local (src n) im n (it n) (segments n) mode = ok (.Ok (y n))) :
    let r := (Start.first HPCC SPRAY c d sides im x log).setting
    ∀ {t : Tables r.d r.image}, (im.spray.isSome = true → Arriving im) → Handed im (Left r) resident pin segments → Point r last final x before log → InitialMachine r.image before → Shipped r t SWIFT →
      Whole r.c.marks (Left r) pin (x, y) x before.pending [] (seated r.c.marks before.pending y) ∧ (∀ n ∈ x.image.nodes.val, Formed SWIFT n (seated r.c.marks before.pending y n).state) ∧ Pinned r pin := by
  intro r t arriving H P init E
  have start : Starts im mode x := new_starts packets wire new
  have X := new_loads new
  have Z : ∀ n ∈ im.nodes.val, StartsLocal im n (resident n) mode (y n) := fun n mem => new_local_starts (locals n mem).1 (locals n mem).2.1 (locals n mem).2.2
  have L : ∀ n ∈ im.nodes.val, LoadsLocal im n (segments n) (y n) := fun n mem => new_local_loads (locals n mem).2.2
  obtain ⟨⟨_, _, _, _, _, rep⟩, _, sync⟩ := id P
  have S := E.settled sync rep.machine
  have approved : Screened HPCC SPRAY im := by
    have p := a.premises.1
    cases SWIFT with
    | false => exact Approved.toScreened p
    | true => obtain ⟨rfl, rfl, p⟩ := p; exact p.toScreened
  have few := approved.few
  have pending : ∀ e, e ∈ before.pending ↔ ∃ a ∈ im.initial_events.val, project r.c.marks a = e := fun e => by
    rw [init.1, show canonicalizeEvents r.image.initialEvents = insertEvents r.image.initialEvents [] from rfl, mem_insertEvents_iff, E.machine.marks]
    simp only [List.not_mem_nil, or_false]
    refine List.mem_map.trans (exists_congr fun a => and_congr_right fun mem => ?_)
    exact Eq.congr_left (congrArg (EventProof.wire a) (start.bits mem).symm)
  have events : ∀ e ∈ im.initial_events.val, project r.c.marks e ∈ before.pending := fun e mem => (pending _).mpr ⟨e, mem, rfl⟩
  have dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i := fun i w at' => by
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
    simpa [slice_val, eq] using flow_ids_dense a.flowIds i (by simpa [slice_val] using inside)
  have C : Checked im resident pin x := by
    refine checked_of start few approved.spraying.lively dense (fun n mem kind => rooted_of (r := r) E dense (show Slots.Exact .Host im.nodes.val im.host_states.val.length by simpa [slice_val] using (Slots.state_slots a.slots).1) mem kind) S events
      (fun n mem => (at_node start (Z n mem)).1) (fun e listed kind n mem target => ?_) arriving H
    obtain ⟨m, member, own, supports⟩ := (rep.machine.2.2.2.1 _ (events e listed)).2
    have : m = descriptor n := List.inj_on_of_nodup_map E.machine.ids member (E.shared.declared n mem) (own.symm.trans (congrArg UScalar.val target))
    subst this
    cases at' : n.kind with
    | Host => rfl
    | Switch =>
      rw [show (descriptor n).kind = .switch from congrArg role at'] at supports
      rcases kind with kind | kind <;> · rw [show (project r.c.marks e).kind = EventProof.kind e.kind from rfl, kind] at supports; exact supports.elim
  have declared : ∀ n, n ∈ x.image.nodes.val → n ∈ im.nodes.val := fun n mem => start.image ▸ mem
  refine ⟨whole_start start X H C Z L S pending, fun n mem => ?_, ⟨fun n mem host h at' v inside q u stored kind flow => ?_, fun on n mem q pinned => ?_⟩⟩
  · exact formed_start start X H C (declared n mem) (Z n (declared n mem)) (L n (declared n mem)) (S.rests n mem) fun off => bare_of (off ▸ (DispatchProof.Accept.flags_of a.driven a.unmixed).2.2.2.2)
  · obtain ⟨e, is, eq⟩ : ∃ e, SwitchArm.packets x q = some e ∧ u.2 = e.descriptor := by
      unfold SwitchArm.content at stored
      obtain ⟨e, is, eq⟩ := Option.bind_eq_some_iff.mp stored
      split at eq
      · cases eq
      · exact ⟨e, is, (congrArg Prod.snd (Option.some.inj eq)).symm⟩
    obtain ⟨imports, id, _⟩ := initial_some ((congrFun start.table q).symm.trans is)
    rw [eq] at kind flow
    exact id ▸ H.tokens n mem host h at' v inside _ (List.mem_filter.mp imports).1 kind flow
  · exact H.hosts (approved.moded.symm.trans on) n mem q pinned

end

end RoundProof.Opening
