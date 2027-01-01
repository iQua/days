import Proof.Round.Setup.Workers

/-! # No packet is lost

`Handed.pins` says that a pinned packet goes nowhere. Here is the other direction: some LP pins each packet that the serial engine keeps and that goes nowhere (`spare_pinned`). So the packets of all
LPs together are those of the serial engine, also at the end of a run. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof RoundProof RoundProof.Opening
open DispatchProof.Start (imported placed Loose heldAt isTcpData)
open DispatchProof.HostArm (kindOf)

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {HPCC SPRAY SWIFT TRIM : Bool} {im : image.SimulationImage} {last : DispatchProof.Accept.Notes} {d : Packet}

/-- Each switch state of the image belongs to an LP. -/
theorem switch_node (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {i : Nat} {s : image.SwitchState} (at' : im.switch_states.val[i]? = some s) :
    ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ n.state_slot.val = i := by
  obtain ⟨_, V⟩ := a.passed
  have inside := (V.exact.2.2 i).mpr (List.getElem?_eq_some_iff.mp at').1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at inside
  obtain ⟨d, declared, kind, slot⟩ := inside
  refine ⟨d, declared, ?_, Option.some.inj slot⟩
  cases k : d.kind with
  | Switch => rfl
  | Host => rw [k] at kind; exact nomatch kind

/-- **Why a packet is on a wire**: an arrival brings it, it waits at an LP, or an LP transmits it. -/
theorem placed_cases (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {q : PacketId} (on : q ∈ placed im) :
    (∃ e ∈ im.initial_events.val, (e.kind = .RemoteArrival ∨ e.kind = .PacketArrival) ∧ e.payload = q) ∨ ∃ n ∈ im.nodes.val, q.val ∈ waitsAt im n ∨ q ∈ sendsAt im n := by
  unfold placed at on
  simp only [List.mem_append, List.mem_flatMap] at on
  rcases on with (arrives | ⟨h, mem, wire⟩) | ⟨s, mem, wire⟩
  · obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp arrives
    refine .inl ⟨e, listed, ?_⟩
    cases kind : e.kind <;> simp [kind] at is ⊢ <;> exact is
  · obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
    obtain ⟨n, mn, kind, slot⟩ := host_node a at'
    refine .inr ⟨n, mn, ?_⟩
    unfold waitsAt sendsAt
    simp only [kind, home_slot, slot, at', Option.elim_some]
    rcases List.mem_append.mp wire with waits | sends
    · exact .inl (List.mem_map_of_mem waits)
    · exact .inr (by simpa [Start.hostSends] using sends)
  · obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
    obtain ⟨n, mn, kind, slot⟩ := switch_node a at'
    refine .inr ⟨n, mn, ?_⟩
    unfold waitsAt sendsAt
    simp only [kind, home_slot, slot, at', Option.elim_some]
    obtain ⟨u, port, wire⟩ := List.mem_flatMap.mp wire
    rcases List.mem_append.mp wire with waits | sends
    · exact .inl (List.mem_flatMap.mpr ⟨u, port, List.mem_map_of_mem (List.mem_append_right _ waits)⟩)
    · refine .inr ?_
      simp only [Start.switchSends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filterMap]
      exact ⟨u, port, by simpa using sends⟩

/-- **The loader pins each packet that goes nowhere.** `d` is a packet that the serial engine keeps for the whole run without using it. Then some LP pins it. -/
theorem spare_pinned (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {mode : scalar.ObservationMode} {toks : Tokens} {lps : List (cpu.CpuLp H M)} (L : Complete P F im mode toks lps)
    (mem : d ∈ imported im) (loose : Loose im d) : ∃ n ∈ im.nodes.val, pinOf lps n d.id.val := by
  obtain ⟨_, V⟩ := a.passed
  obtain ⟨_, names, listed⟩ := tokens_run L.tokens
  obtain ⟨md, stored⟩ := List.mem_filter.mp mem
  have enough : ∀ lp ∈ lps, d.id ∈ lp.pinned_packets.entries → ∃ n ∈ im.nodes.val, pinOf lps n d.id.val := fun lp inside pinned => by
    obtain ⟨_, _, B⟩ := L.each lp inside
    exact ⟨_, List.mem_of_getElem? B.node, _, inside, rfl, d.id, pinned, rfl⟩
  cases is : isTimer d with
  | true =>
    obtain ⟨k, at'⟩ := named a md is
    obtain ⟨j, inside⟩ := listed _ _ at'
    obtain ⟨n, _, here, _⟩ := home_of a md (names _ _ inside)
    obtain ⟨lp, mem', slot⟩ := L.at (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨s, S, B⟩ := L.each lp mem'
    exact enough lp mem' (B.pinned ▸ S.timers d md is j inside slot.symm)
  | false =>
    rcases L.kept d md with skips | ⟨lp, inside, pinned⟩
    swap
    · exact enough lp inside pinned
    exfalso
    -- nothing brings the packet, and it waits nowhere
    have calm : ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer → e.payload ≠ d.id := fun e listed kind id => by
      rcases kind with h | h | h
      · exact loose.2 e listed (.inl h) (congrArg (·.val) id)
      · exact loose.2 e listed (.inr (.inl h)) (congrArg (·.val) id)
      · obtain ⟨d', md', id', tick, _⟩ := a.ticked e listed h
        cases List.inj_on_of_nodup_map V.packets md' md (congrArg UScalar.val (id'.trans id))
        refine loose.2 e listed (.inr (.inr ⟨h, ?_⟩)) (congrArg (·.val) id)
        unfold validate.senders.tick at tick
        unfold isTimer at is
        cases kind : d.kind <;> simp [kind, kindOf, Deferred, image.PacketKind.is_timer_token] at is tick ⊢
    have still : ∀ n ∈ im.nodes.val, d.id.val ∉ waitsAt im n := fun n mn waits => loose.1 n mn (held_at.mpr (.inl ⟨rfl, waits⟩))
    have quiet : ∀ j, ¬uses im j d.id .Waits := fun j use => by
      rcases use with ⟨e, listed, _, _, id, eq⟩ | ⟨_, n, here, names⟩
      · exact calm e listed (by cases kind : e.kind <;> simp [kind, useOf] at eq ⊢) id
      · exact still n (List.mem_of_getElem? here) (names_waits.mp names)
    rcases skips with ⟨j, use⟩ | ⟨⟨j, use⟩, no⟩ | ⟨tcp, no⟩
    · exact quiet j use
    · -- the validator asks for the end of each transmission
      rcases use with ⟨e, _, _, _, _, eq⟩ | ⟨_, n, here, names⟩
      · cases kind : e.kind <;> simp [kind, useOf] at eq
      · have sends := List.mem_map_of_mem (f := (·.val)) (names_serves.mp names)
        obtain ⟨e, listed, kind, target, id⟩ := (Start.completions_match V.services V.owners V.exact.2 V.nodes V.targets V.one).2 n (List.mem_of_getElem? here) _ (held_at.mpr (.inr ⟨rfl, sends⟩))
        exact no ⟨j, .inl ⟨e, listed, (targets_iff here).mpr (UScalar.eq_of_val_eq target), by simp [kind], UScalar.eq_of_val_eq id, by simp [kind, useOf]⟩⟩
    · -- the serial engine keeps a TCP segment only if it is on a wire
      have on : d.id ∈ placed im := by simpa [tcp] using stored
      rcases placed_cases a on with ⟨e, listed, kind, id⟩ | ⟨n, mn, waits | sends⟩
      · exact calm e listed (kind.imp_right .inl) id
      · exact still n mn waits
      · obtain ⟨j, here⟩ := List.getElem?_of_mem mn
        exact no ⟨j, uses_sending here sends⟩

end SetupProof
