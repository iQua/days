import Proof.Round.Setup.Timers
import Proof.Round.Setup.Loader
import Proof.Round.Opens

/-! # The loader gives each worker what the theorem about the rounds asks for

`Handed` (`Round/Start.lean`) lists what the loader gives to the worker of each LP. Here it follows from what `share_all` collects (`Share`) and from the acceptance of the image. The validator lets a
packet be in one place only, so a packet that no event brings and that waits nowhere stays where it is for the whole run: the loader pins exactly these. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof RoundProof RoundProof.Opening
open DispatchProof.Start (bound same slice_at slice_val isTcpData seeding imported placed Loose)
open DispatchProof.HostArm (kindOf)
open LocalProof (home)

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {HPCC SPRAY SWIFT TRIM : Bool} {im : image.SimulationImage} {last : DispatchProof.Accept.Notes} {toks : Tokens} {p : Packet} {n : Node}
  {k : Nat} {q : PacketId}

private theorem mem_vals {l : List PacketId} : q.val ∈ l.map (·.val) ↔ q ∈ l :=
  ⟨fun h => by obtain ⟨x, mem, eq⟩ := List.mem_map.mp h; exact UScalar.eq_of_val_eq eq ▸ mem, List.mem_map_of_mem⟩

/-! ## The uses of a packet -/

theorem names_waits : nodeNames im n q .Waits ↔ q.val ∈ waitsAt im n := by
  unfold nodeNames waitsAt
  rw [home_slot]
  cases n.kind with
  | Host => cases im.host_states.val[n.state_slot.val]? <;> simp [portNames, mem_vals]
  | Switch =>
    cases im.switch_states.val[n.state_slot.val]? with
    | none => simp
    | some s => simp only [portsNames, portNames, LocalProof.lined, Option.elim_some, Option.some.injEq, exists_eq_left', List.mem_flatMap, mem_vals]; simp

theorem names_serves : nodeNames im n q .InService ↔ q ∈ sendsAt im n := by
  unfold nodeNames sendsAt
  rw [home_slot]
  cases n.kind with
  | Host => cases im.host_states.val[n.state_slot.val]? <;> simp [portNames, Start.hostSends]
  | Switch =>
    cases im.switch_states.val[n.state_slot.val]? <;> simp [portsNames, portNames, Start.switchSends]

theorem names_only {u : Use} (names : nodeNames im n q u) : u = .Waits ∨ u = .InService := by
  unfold nodeNames at names
  cases kind : n.kind <;> rw [kind] at names <;> simp only [portsNames, portNames] at names
  · obtain ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := names <;> simp [h]
  · obtain ⟨_, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := names <;> simp [h]

theorem targets_iff {e : Raw} (here : im.nodes.val[k]? = some n) : targets im k e = true ↔ e.target = n.id := by
  simp [targets, here, eq_comm]

/-- **How an LP uses a packet** of an accepted image: an event brings it, it waits at the LP, or the LP transmits it. A pending end of a transmission is one of a packet in transmission there. -/
theorem uses_cases (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (here : im.nodes.val[k]? = some n) {u : Use} (use : uses im k q u) :
    (∃ e ∈ im.initial_events.val, e.target = n.id ∧ (e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer) ∧ e.payload = q) ∨ q.val ∈ waitsAt im n ∨ q ∈ sendsAt im n := by
  obtain ⟨_, V⟩ := a.passed
  rcases use with ⟨e, listed, target, kept, id, rfl⟩ | ⟨_, m, at', names⟩
  · have target := (targets_iff here).mp target
    cases kind : e.kind with
    | RetransmissionTimeout => exact absurd kind kept
    | RemoteArrival => exact .inl ⟨e, listed, target, .inl kind, id⟩
    | PacketArrival => exact .inl ⟨e, listed, target, .inr (.inl kind), id⟩
    | PacingTimer => exact .inl ⟨e, listed, target, .inr (.inr kind), id⟩
    | TxReady =>
      obtain ⟨_, _, _, places, _⟩ := V.places
      exact absurd kind ((Placed.positions places).quiet e (by simpa [slice_val] using listed))
    | TxComplete =>
      have served := (Start.completions_match V.services V.owners V.exact.2 V.nodes V.targets V.one).1 e listed kind n (List.mem_of_getElem? here) (congrArg UScalar.val target).symm
      rcases held_at.mp served with ⟨no, _⟩ | ⟨_, sends⟩
      · cases no
      · exact .inr (.inr (id ▸ mem_vals.mp sends))
  · cases Option.some.inj (at'.symm.trans here)
    rcases names_only names with rfl | rfl
    · exact .inr (.inl (names_waits.mp names))
    · exact .inr (.inr (names_serves.mp names))

theorem uses_event {e : Raw} (listed : e ∈ im.initial_events.val) (here : im.nodes.val[k]? = some n) (target : e.target = n.id)
    (kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer) : uses im k e.payload .Waits :=
  .inl ⟨e, listed, (targets_iff here).mpr target, by rcases kind with h | h | h <;> simp [h], rfl, by rcases kind with h | h | h <;> simp [h, useOf]⟩

theorem uses_waiting (here : im.nodes.val[k]? = some n) (waits : q.val ∈ waitsAt im n) : uses im k q .Waits :=
  .inr ⟨Nat.zero_le _, n, here, names_waits.mpr waits⟩

theorem uses_sending (here : im.nodes.val[k]? = some n) (sends : q ∈ sendsAt im n) : uses im k q .InService :=
  .inr ⟨Nat.zero_le _, n, here, names_serves.mpr sends⟩

/-! ## The packets on a wire -/

/-- The placement scan skips the high FIFO. The validator excludes TCP data there. -/
theorem waits_placed (raised : Start.Raised im) (mem : p ∈ im.initial_packets.val) (tcp : isTcpData p = true)
    (waits : p.id.val ∈ waitsAt im n) : p.id ∈ placed im := by
  rcases Start.held_placed (q := p) (d := n) (held_at.mpr (.inl ⟨rfl, waits⟩)) with on | ⟨s, ms, u, mu, high⟩
  · exact on
  · cases tcp.symm.trans (raised s ms u mu p mem high)

theorem sends_placed (sends : q ∈ sendsAt im n) : q ∈ placed im := by
  unfold sendsAt at sends
  unfold placed
  simp only [List.mem_append, List.mem_flatMap]
  cases kind : n.kind <;> rw [kind] at sends <;> dsimp only at sends
  · cases at' : im.host_states.val[(home n).val]? <;> rw [at'] at sends
    · cases sends
    · refine .inl (.inr ⟨_, List.mem_of_getElem? at', List.mem_append_right _ ?_⟩)
      simpa [Start.hostSends] using sends
  · cases at' : im.switch_states.val[(home n).val]? <;> rw [at'] at sends
    · cases sends
    · simp only [Option.elim_some, Start.switchSends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filterMap] at sends
      obtain ⟨u, port, busy⟩ := sends
      exact .inr ⟨_, List.mem_of_getElem? at', List.mem_flatMap.mpr ⟨u, port, List.mem_append_right _ (by simp [busy])⟩⟩

/-- A TCP segment that an LP uses is on a wire. A pacing timer never names one (`senders::tick`). -/
theorem used_placed (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (here : im.nodes.val[k]? = some n) (mem : p ∈ im.initial_packets.val) (tcp : isTcpData p = true) {u : Use}
    (use : uses im k p.id u) : p.id ∈ placed im := by
  obtain ⟨_, V⟩ := a.passed
  rcases uses_cases a here use with ⟨e, listed, _, kind, id⟩ | waits | sends
  · have arrives : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival → p.id ∈ placed im := fun kind => by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨e, listed, ?_⟩))
      rcases kind with h | h <;> simp [h, id]
    rcases kind with h | h | h
    · exact arrives (.inl h)
    · exact arrives (.inr h)
    · obtain ⟨d, md, id', run⟩ := a.ticked e listed h
      cases List.inj_on_of_nodup_map V.packets md mem (congrArg UScalar.val (id'.trans id))
      unfold validate.senders.tick at run
      cases is : p.kind <;> simp [isTcpData, is, image.PacketKind.is_timer_token] at tcp run
  · exact waits_placed V.stands.raised mem tcp waits
  · exact sends_placed sends

/-! ## What the loader keeps for the whole run -/

/-- **A pinned packet goes nowhere**: it waits in no queue, and no event brings it. -/
theorem pins_loose (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (mem : p ∈ im.initial_packets.val) (pins : Pins im (uses im) toks p k) : Loose im p := by
  obtain ⟨_, V⟩ := a.passed
  cases pins with
  | timer is j named at' => exact V.token_loose mem (timer_kind.mp is)
  | rest no rests served =>
    refine ⟨fun n mn own => ?_, fun e listed kind eq => ?_⟩
    · obtain ⟨j, here⟩ := List.getElem?_of_mem mn
      rcases held_at.mp own with ⟨_, waits⟩ | ⟨no, _⟩
      · exact rests.waits j (uses_waiting here waits)
      · cases no
    · have low := V.targets e listed
      have here := List.getElem?_eq_getElem low
      refine rests.waits _ (UScalar.eq_of_val_eq eq ▸ uses_event listed here (UScalar.eq_of_val_eq (V.nodes _ _ here).symm) ?_)
      rcases kind with h | h | ⟨h, _⟩ <;> simp [h]

theorem pins_placed (tcp : isTcpData p = true) (pins : Pins im (uses im) toks p k) : p.id ∈ placed im := by
  cases pins with
  | timer is => unfold isTimer at is; unfold isTcpData at tcp; cases kind : p.kind <;> simp [kind] at is tcp
  | rest no rests served =>
    obtain ⟨j, use⟩ := served tcp
    rcases use with ⟨e, _, _, _, _, eq⟩ | ⟨_, m, _, names⟩
    · cases kind : e.kind <;> simp [kind, useOf] at eq
    · exact sends_placed (names_serves.mp names)

/-- **In a run with spraying only hosts pin packets.** A switch would pin a packet in transmission whose arrival is not among the events. -/
theorem pins_host (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (names : ∀ q (j : Usize), (q, j) ∈ toks.entries → TokenAt im j.val q)
    (here : im.nodes.val[k]? = some n) (pins : Pins im (uses im) toks p k) : n.kind = .Host := by
  obtain ⟨_, V⟩ := a.passed
  have sent : ∀ {j : Nat} {m : Node}, im.nodes.val[j]? = some m → p.id ∈ sendsAt im m → ∃ i, uses im i p.id .Waits := fun at' sends => by
    obtain ⟨e, listed, kind, id⟩ := arrives a _ (List.mem_of_getElem? at') _ sends
    have there := List.getElem?_eq_getElem (V.targets e listed)
    exact ⟨_, id ▸ uses_event listed there (UScalar.eq_of_val_eq (V.nodes _ _ there).symm) (.inl kind)⟩
  cases pins with
  | timer is j named at' =>
    have h : ∃ m, im.nodes.val[j.val]? = some m ∧ m.kind = .Host := by
      rcases names _ _ named with ⟨m, _, there, host, _⟩ | ⟨_, _, _, _, eq, called⟩ | ⟨_, _, called⟩
      · exact ⟨m, there, host⟩
      · obtain ⟨m, there, host, _⟩ := ack_read.mp called
        exact ⟨m, eq ▸ there, host⟩
      · obtain ⟨m, _, _, there, host, _⟩ := departs_at a called
        exact ⟨m, there, host⟩
    obtain ⟨m, there, host⟩ := h
    rw [at', here] at there
    exact Option.some.inj there ▸ host
  | rest no rests served =>
    rcases rests.place with ⟨u, use⟩ | ⟨_, source⟩
    · exfalso
      rcases uses_cases a here use with ⟨e, listed, target, kind, id⟩ | waits | sends
      · exact rests.waits k (id ▸ uses_event listed here target kind)
      · exact rests.waits k (uses_waiting here waits)
      · obtain ⟨i, use⟩ := sent here sends; exact rests.waits i use
    · unfold sourceAt at source
      cases at' : im.flows.val[(UScalar.cast .Usize p.flow : Usize).val]? with
      | none => rw [at'] at source; cases source
      | some w =>
      simp only [at', here, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at source
      obtain ⟨_, _, _, _, _, _, _, _, run⟩ := V.routed
      obtain ⟨m, mm, id, kind⟩ := Start.flows_start run w (by simpa [slice_val] using List.mem_of_getElem? at')
      cases List.inj_on_of_nodup_map V.ids mm (List.mem_of_getElem? here) (congrArg UScalar.val (id.trans source.2.symm))
      exact kind

/-- The segments of a share are those of the flows that start at the host and whose sender has no SACK row. -/
theorem seeds_of (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (here : im.nodes.val[k]? = some n) (host : n.kind = .Host) :
    (im.initial_packets.val.filter fun p => seeding im p && sourceAt im p.flow k) = seeds im n := by
  unfold seeds
  refine List.filter_congr fun p _ => ?_
  congr 1
  unfold sourceAt LocalProof.owns
  simp only [here, Option.any_some, LocalProof.hosts, host, Bool.true_and, slice_val]
  cases at' : im.flows.val[(UScalar.cast .Usize p.flow : Usize).val]? with
  | none => simp
  | some w =>
    have number := flows_dense a _ w at'
    simp only [Option.any_some, LocalProof.fits]
    have : w.id = p.flow ↔ (UScalar.cast .Usize p.flow : Usize).val = p.flow.val := ⟨fun own => by rw [← number, own], fun eq => UScalar.eq_of_val_eq (number.trans eq)⟩
    rw [decide_eq_decide.mpr this, decide_eq_decide.mpr (eq_comm : n.id = w.source ↔ _)]

/-! ## The theorem -/

/-- **The loader gives each worker what `Handed` lists.** `shares` are the shares of the LPs in the order of the image. `resident`, `pin` and `segments` read them for a node. `left` are the packets that
    go nowhere in the serial engine. -/
theorem handed_of (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {left : Nat → Prop}
    (stays : ∀ d ∈ imported im, (left d.id.val ↔ Loose im d)) (names : ∀ q (j : Usize), (q, j) ∈ toks.entries → TokenAt im j.val q) (all : ∀ k q, TokenAt im k q → ∃ j : Usize, (q, j) ∈ toks.entries)
    {resident : Node → List Packet} {pin : Node → Nat → Prop} {segments : Node → Slice Packet}
    (given : ∀ n ∈ im.nodes.val, ∃ (k : Nat) (s : cpu.start.Share H M), im.nodes.val[k]? = some n ∧ Share P F im toks k s ∧ resident n = s.packets.entries.map (·.2) ∧
      (∀ q, pin n q ↔ ∃ id ∈ s.pinned.entries, id.val = q) ∧ (segments n).val = s.tcp_segments.val) : Handed im left resident pin segments := by
  obtain ⟨_, V⟩ := a.passed
  have same_one : ∀ {d d' : Packet}, d ∈ im.initial_packets.val → d' ∈ im.initial_packets.val → d.id = d'.id → d = d' := fun md md' id => List.inj_on_of_nodup_map V.packets md md' (congrArg UScalar.val id)
  -- a share has the packet of each id that it has
  have got : ∀ {k : Nat} {s : cpu.start.Share H M} {q : PacketId}, Share P F im toks k s → Has s q → ∃ d ∈ s.packets.entries.map (·.2), d.id = q := fun {k s q} S has => by
    obtain ⟨e, mem, eq⟩ := List.mem_map.mp has
    exact ⟨e.2, List.mem_map_of_mem mem, (S.sound.real e mem).2.trans eq⟩
  have has : ∀ {k : Nat} {s : cpu.start.Share H M} {d : Packet}, Share P F im toks k s → d ∈ s.packets.entries.map (·.2) → d ∈ im.initial_packets.val ∧ Has s d.id := fun {k s d} S mem => by
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
    exact ⟨(S.sound.real e me).1, (S.sound.real e me).2 ▸ List.mem_map_of_mem me⟩
  have known : ∀ n ∈ im.nodes.val, ∀ d ∈ resident n, d ∈ imported im := fun n mn d mem => by
    obtain ⟨k, s, here, S, res, _, _⟩ := given n mn
    rw [res] at mem
    obtain ⟨md, there⟩ := has S mem
    refine List.mem_filter.mpr ⟨md, ?_⟩
    cases tcp : isTcpData d with
    | false => rfl
    | true =>
      refine decide_eq_true ?_
      rcases (S.has _).mp there with ⟨u, use⟩ | pinned
      · exact used_placed a here md tcp use
      · obtain ⟨d', md', id, pins⟩ := S.pins _ pinned
        cases same_one md' md id
        exact pins_placed tcp pins
  -- the timer packet of an event is pinned at the target
  have token : ∀ {k : Nat} {n : Node} {s : cpu.start.Share H M} {d : Packet} {f : image.FlowDescriptor}, im.nodes.val[k]? = some n → Share P F im toks k s → d ∈ im.initial_packets.val → isTimer d = true →
      f ∈ im.flows.val → f.id = d.flow → n.id = ownerOf d f → d.id ∈ s.pinned.entries := fun {k n s d f} here S md is mf flow own => by
    obtain ⟨j, at'⟩ := named a md is
    obtain ⟨j', listed⟩ := all _ _ at'
    have at' := names _ _ listed
    refine S.timers d md is j' listed ?_
    obtain ⟨m, g, there, mg, flow', own'⟩ := home_of a md at'
    obtain rfl := flow_once a mf mg (flow.trans flow'.symm)
    rw [← V.nodes _ _ there, ← V.nodes _ _ here, own, own']
  refine ⟨known, fun n mn q waits => ?_, fun n mn d mem => ?_, fun n mn e listed target kind => ?_, fun n mn q pinned => ?_, fun n mn host h slot v mv d md paces flow => ?_, fun on n mn q pinned => ?_, fun n mn host => ?_⟩
  · obtain ⟨k, s, here, S, res, _, _⟩ := given n mn
    obtain ⟨id, rfl⟩ : ∃ id : PacketId, id.val = q := by
      unfold waitsAt at waits
      cases kind : n.kind <;> rw [kind] at waits <;> dsimp only at waits
      · cases at' : im.host_states.val[(home n).val]? <;> rw [at'] at waits
        · cases waits
        · obtain ⟨id, _, eq⟩ := List.mem_map.mp waits; exact ⟨id, eq⟩
      · cases at' : im.switch_states.val[(home n).val]? <;> rw [at'] at waits
        · cases waits
        · obtain ⟨_, _, inside⟩ := List.mem_flatMap.mp waits
          obtain ⟨id, _, eq⟩ := List.mem_map.mp inside; exact ⟨id, eq⟩
    obtain ⟨d, mem, id'⟩ := got S ((S.has id).mpr (.inl ⟨_, uses_waiting here waits⟩))
    exact ⟨d, res ▸ mem, congrArg UScalar.val id'⟩
  · obtain ⟨k, s, here, S, res, pin', _⟩ := given n mn
    have imports := known n mn d mem
    rw [res] at mem
    obtain ⟨md, there⟩ := has S mem
    have stuck : d.id ∈ s.pinned.entries → pin n d.id.val := fun pinned => (pin' _).mpr ⟨_, pinned, rfl⟩
    rcases (S.has _).mp there with ⟨u, use⟩ | pinned
    · rcases uses_cases a here use with ⟨e, listed, target, kind, id⟩ | waits | sends
      · rcases kind with h | h | h
        · exact .inr (.inr (.inl ⟨e, listed, target, .inl h, id⟩))
        · exact .inr (.inr (.inl ⟨e, listed, target, .inr (.inl h), id⟩))
        · by_cases stay : left d.id.val
          · refine .inr (.inr (.inr (stuck ?_)))
            have loose := (stays d imports).mp stay
            obtain ⟨d', md', id', run⟩ := a.ticked e listed h
            cases same_one md' md (id'.trans id)
            have is : isTimer d = true := by
              have never : ¬Deferred (kindOf d.kind) := fun later => loose.2 e listed (.inr (.inr ⟨h, later⟩)) (congrArg UScalar.val id)
              unfold validate.senders.tick at run
              unfold isTimer
              cases kind : d.kind <;> simp [kind, kindOf, Deferred, image.PacketKind.is_timer_token] at never run ⊢
            obtain ⟨f, mf, flow, own⟩ : ∃ f ∈ im.flows.val, f.id = d.flow ∧ e.target = ownerOf d f := a.timer_owner e listed h d md id.symm
            exact token here S md is mf flow (target.symm.trans own)
          · exact .inr (.inr (.inl ⟨e, listed, target, .inr (.inr ⟨h, stay⟩), id⟩))
      · exact .inl waits
      · exact .inr (.inl sends)
    · exact .inr (.inr (.inr (stuck pinned)))
  · obtain ⟨k, s, here, S, res, _, _⟩ := given n mn
    obtain ⟨d, mem, id⟩ := got S ((S.has _).mpr (.inl ⟨_, uses_event listed here target kind⟩))
    exact ⟨d, res ▸ mem, id⟩
  · obtain ⟨k, s, here, S, res, pin', _⟩ := given n mn
    obtain ⟨id, kept, rfl⟩ := (pin' _).mp pinned
    obtain ⟨d, mem, id'⟩ := got S ((S.has id).mpr (.inr kept))
    have imports := known n mn d (res ▸ mem)
    obtain ⟨d', md', id'', pins⟩ := S.pins _ kept
    cases same_one md' (has S mem).1 (id''.trans id'.symm)
    exact ⟨id' ▸ (stays d imports).mpr (pins_loose a md' pins), d, res ▸ mem, congrArg UScalar.val id'⟩
  · obtain ⟨k, s, here, S, res, pin', _⟩ := given n mn
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mv
    obtain ⟨f, source, label, place, _⟩ := Senders.placed_at V.sends mn host slot at'
    refine (pin' _).mpr ⟨_, token here S md ?_ (List.mem_of_getElem? place) (label.trans flow.symm) ?_, rfl⟩
    · unfold isTimer; rcases paces with h | h | h | h <;> simp [h]
    · unfold ownerOf; rcases paces with h | h | h | h <;> simp [h, source]
  · obtain ⟨k, s, here, S, res, pin', _⟩ := given n mn
    obtain ⟨id, kept, rfl⟩ := (pin' _).mp pinned
    obtain ⟨d, _, _, pins⟩ := S.pins _ kept
    exact pins_host a names here pins
  · obtain ⟨k, s, here, S, _, _, segs⟩ := given n mn
    rw [segs, S.segments, seeds_of a here host]

end SetupProof
