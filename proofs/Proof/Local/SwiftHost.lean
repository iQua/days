import Proof.Local.HostPacing

/-! # The handlers of Swift at a host

Data and feedback that arrive, the drain timer of a receiver, and a retransmission timer. The pacing timer of a Swift pair is that of any
queue pair (`pair_tick_agree`). -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-! ## The tables of Swift -/

theorem vec_index {T : Type} {v : alloc.vec.Vec T} {k : Usize} {x} (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok x) : v.val[k.val]? = some x := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize] at run
  split at run
  · simp at run
  · cases same run; assumption

/-- The delay table that a store returns. -/
theorem table_read {h : scalar.HostStore} {k q : Usize} {r} (run : scalar.HostStore.swift_table h k q = ok r) : r = swifts h k.val q.val := by
  have get : ∀ {v : alloc.vec.Vec (Option swift.SwiftScaleTable)} {r} {m : Option (Option swift.SwiftScaleTable) → Result (Option swift.SwiftScaleTable)},
      (∀ x, m x = ok x.join) → Std.bind (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option swift.SwiftScaleTable)) v.deref q) m = ok r → r = v.val[q.val]?.join := fun all run => by
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, all] at run
    simpa [alloc.vec.Vec.deref] using (same run).symm
  have joined : ∀ x : Option (Option swift.SwiftScaleTable), (match x with | none => ok none | some o1 => match o1 with | none => ok none | some _ => ok o1 : Result (Option swift.SwiftScaleTable)) = ok x.join := by
    rintro (_ | _ | _) <;> rfl
  unfold scalar.HostStore.swift_table at run
  cases h with
  | LocalSwift s =>
    dsimp only at run
    split at run
    · next zero => subst zero; exact get joined run
    · next other =>
      cases same run
      have : k.val ≠ 0 := fun e => other (UScalar.eq_of_val_eq e)
      simp [swifts, HostArm.swiftTables, this]
  | TableSwift s =>
    dsimp only at run
    split at run
    · obtain ⟨v, at', run⟩ := bound run
      exact (get joined run).trans (by simp [swifts, HostArm.swiftTables, vec_index at'])
    · next out =>
      cases same run
      have : s.swift_tables.val[k.val]? = none := List.getElem?_eq_none (by simpa using out)
      simp [swifts, HostArm.swiftTables, this]
  | _ => cases same run; rfl

@[agree] theorem table_agree {q} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree Eq (scalar.HostStore.swift_table g.hosts (home n) q) (scalar.HostStore.swift_table l.hosts 0#usize q) := fun _ _ one two => by
  rw [table_read one, table_read two, T.scales host]; rfl

/-- The table is read between a write of the host and the next loan, so the lemma gives the relation back. -/
@[agree] theorem scale_agree {position sender} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Both fun a b => a = b ∧ Twin n A o g l) (scalar.TransitionState.swift_scale_table g n position sender) (scalar.TransitionState.swift_scale_table l n position sender) := by
  unfold scalar.TransitionState.swift_scale_table
  walk

/-! ## The handlers -/

set_option maxHeartbeats 1000000 in
theorem swift_data_agree {header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l)
    (bare : picked s p.id.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_swift_data_arrival g n parent p header children) (scalar.host.TransitionState.host_swift_data_arrival l n parent p header children) := by
  unfold scalar.host.TransitionState.host_swift_data_arrival
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk; stays

theorem swift_feedback_agree {kind header s} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (out : p.id.val ∉ waiting l)
    (bare : picked s p.id.val = none) (now : g.spray = s) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_swift_feedback_arrival g n parent p kind header children) (scalar.host.TransitionState.host_swift_feedback_arrival l n parent p kind header children) := by
  unfold scalar.host.TransitionState.host_swift_feedback_arrival
  have := fun (g l : State) p s (T : Twin n A o g l) mine out => host_terminal_bare (p := p) (s := s) T mine out host
  walk <;> first | listed | assumption

@[agree] theorem swift_drain_agree {flow record} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2 = y.2) (scalar.host.TransitionState.swift_drain g n parent flow record children) (scalar.host.TransitionState.swift_drain l n parent flow record children) := by
  unfold scalar.host.TransitionState.swift_drain
  walk

theorem drain_timer_agree (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.TransitionState.host_swift_drain_timer g n parent p children) (scalar.host.TransitionState.host_swift_drain_timer l n parent p children) := by
  unfold scalar.host.TransitionState.host_swift_drain_timer
  walk

@[agree] theorem swift_expire_agree {record} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.timeout.TransitionState.swift_expire g n parent record children) (scalar.host.timeout.TransitionState.swift_expire l n parent record children) := by
  unfold scalar.host.timeout.TransitionState.swift_expire
  have := @token_agree n A o
  walk

theorem swift_timeout_agree (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y) (scalar.host.timeout.TransitionState.host_swift_timeout g n parent children) (scalar.host.timeout.TransitionState.host_swift_timeout l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_swift_timeout
  walk

end LocalProof
