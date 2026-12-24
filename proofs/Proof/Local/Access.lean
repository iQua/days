import Proof.Local.Walk
import Proof.Local.Ahead

/-! # Reads and writes with and without the telemetry records that are on their way

Each function here receives a host or a queue with its table of telemetry. It is called once with the whole table and once with
the table without the records in `F`. What it returns is the same, and what it stores is again the same without these records. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {F : Moving} {H : Bool}

/-! ## A host -/

section host
variable {e : Option image.HostLinkExtra} {l : image.HostPfcState}

@[agree] theorem credit_follow (f : Full F (records e)) : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinExtra F (b c)) ∧ ∀ c, Full F (records (b c)))
    (image.HostPfcState.credit_in_mut H e) (image.HostPfcState.credit_in_mut H (thinExtra F e)) := by
  rintro x one -
  rcases e with _ | _ | _ | _ <;> simp only [image.HostPfcState.credit_in_mut] at one ⊢ <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩)

@[agree] theorem credit_mut_follow (f : Full F (records l.extra)) : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinPfc F (b c)) ∧ ∀ c, Full F (records (b c).extra))
    (image.HostPfcState.credit_state_mut l) (image.HostPfcState.credit_state_mut (thinPfc F l)) := by
  rintro x one -
  rcases l with ⟨a, b, _ | _ | _ | _⟩ <;> simp only [image.HostPfcState.credit_state_mut] at one ⊢ <;> cases same one <;> exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩

@[agree] theorem credit_state_follow : Follow (Calls Eq) (image.HostPfcState.credit_state l) (image.HostPfcState.credit_state (thinPfc F l)) := by
  rintro x one -
  rcases l with ⟨a, b, _ | _ | _ | _⟩ <;> exact ⟨_, one, rfl⟩

@[agree] theorem paused_follow {p} : Follow (Calls Eq) (image.HostPfcState.paused_in H p e) (image.HostPfcState.paused_in H p (thinExtra F e)) := by
  rintro x one -
  rcases e with _ | _ | _ | _ <;> exact ⟨_, one, rfl⟩

@[agree] theorem is_pfc_follow : Follow (Calls Eq) (image.HostPfcState.is_pfc l) (image.HostPfcState.is_pfc (thinPfc F l)) := by
  rintro x one -
  rcases l with ⟨a, b, _ | _ | _ | _⟩ <;> exact ⟨_, one, rfl⟩

@[agree] theorem control_follow {l : Option image.HostPfcState} : Follow (Calls Eq) (image.HostPfcState.link_control_parts H l) (image.HostPfcState.link_control_parts H (thinLink F l)) := by
  rintro x one -
  rcases l with _ | ⟨a, b, _ | _ | _ | _⟩ <;> exact ⟨_, one, rfl⟩

@[agree] theorem tick_parts_follow (f : Full F (records l.extra)) : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinPfc F (b c)) ∧ ∀ c, Full F (records (b c).extra))
    (image.HostPfcState.link_tick_parts_mut H l) (image.HostPfcState.link_tick_parts_mut H (thinPfc F l)) := by
  rintro x one -
  rcases l with ⟨a, b, _ | _ | u | _⟩ <;> simp only [image.HostPfcState.link_tick_parts_mut] at one ⊢ <;> (try split at one) <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩)

/-- The link lends its telemetry. There is none, or it stands alone, or with credits. -/
inductive Purse (F : Moving) : image.HostPfcState → Option hpcc.HostHpccState × (Option hpcc.HostHpccState → image.HostPfcState) →
    Option hpcc.HostHpccState × (Option hpcc.HostHpccState → image.HostPfcState) → Prop
  | bare {l : image.HostPfcState} : Full F (records l.extra) → Purse F l (none, fun _ => l) (none, fun _ => thinPfc F l)
  | alone {a b} {u : hpcc.HostHpccState} : Full F u.live_int.val → Purse F ⟨a, b, some (.Hpcc u)⟩
      (some u, fun o => ⟨a, b, some (.Hpcc (match o with | some v => v | _ => u))⟩) (some (thinHpcc F u), fun o => ⟨a, b, some (.Hpcc (match o with | some v => v | _ => thinHpcc F u))⟩)
  | credit {a b c} {u : hpcc.HostHpccState} : Full F u.live_int.val → Purse F ⟨a, b, some (.CreditHpcc c u)⟩
      (some u, fun o => ⟨a, b, some (.CreditHpcc c (match o with | some v => v | _ => u))⟩) (some (thinHpcc F u), fun o => ⟨a, b, some (.CreditHpcc c (match o with | some v => v | _ => thinHpcc F u))⟩)

@[agree] theorem purse_follow (f : Full F (records l.extra)) : Follow (Calls (Purse F l)) (image.HostPfcState.hpcc_state_mut l) (image.HostPfcState.hpcc_state_mut (thinPfc F l)) := by
  rintro x one -
  rcases l with ⟨a, b, _ | _ | _ | _⟩ <;> simp only [image.HostPfcState.hpcc_state_mut] at one ⊢ <;> cases same one
  exacts [⟨_, rfl, .bare f⟩, ⟨_, rfl, .bare f⟩, ⟨_, rfl, .alone f⟩, ⟨_, rfl, .credit f⟩]

/-- The serial engine stores a new record, so none for this packet is on its way. -/
@[agree] theorem put_follow {l : Option image.HostPfcState} {flow r} (f : Full F (linkRecords l)) :
    Follow (Steps fun _ _ x y => y = thinLink F x ∧ Full F (linkRecords x)) (scalar.host.put_int l flow r) (scalar.host.put_int (thinLink F l) flow r) := by
  rintro ⟨_, l'⟩ one ⟨u, eq⟩
  cases eq
  cases l with
  | none => cases (Prod.mk.inj (same one)).1
  | some l =>
  unfold scalar.host.put_int at one ⊢
  obtain ⟨z, lend, one⟩ := bound one
  obtain ⟨y, lend', P⟩ := purse_follow (F := F) f z lend trivial
  dsimp only [thinLink] at one ⊢
  rw [lend']
  have store : ∀ {t t' : Telemetry}, Full F t.val → hpcc.live_int_insert t r = ok (true, t') → hpcc.live_int_insert (thin F t) r = ok (true, thin F t') ∧ Full F t'.val := fun {t t'} f one => by
    have run := insert_run f.sorted one
    simp only [ite_true] at run
    refine insert_thin f ?_ one
    cases h : F r.payload.val with
    | none => rfl
    | some e => obtain ⟨mem, eq⟩ := f.has _ _ h; exact absurd eq (run.1 _ mem)
  cases P with
  | bare => cases (Prod.mk.inj (same one)).1
  | alone full =>
    obtain ⟨⟨b, t⟩, put, one⟩ := bound one
    cases b with
    | false => cases (Prod.mk.inj (same one)).1
    | true =>
    cases same one
    obtain ⟨put', full⟩ := store full put
    refine ⟨(.Ok (), some ⟨_, _, some (.Hpcc ⟨_, _, thin F t⟩)⟩), ?_, (), (), rfl, rfl, rfl, full⟩
    simp only [bind_ok, uncurry, put']; rfl
  | credit full =>
    obtain ⟨⟨b, t⟩, put, one⟩ := bound one
    cases b with
    | false => cases (Prod.mk.inj (same one)).1
    | true =>
    cases same one
    obtain ⟨put', full⟩ := store full put
    refine ⟨(.Ok (), some ⟨_, _, some (.CreditHpcc _ ⟨_, _, thin F t⟩)⟩), ?_, (), (), rfl, rfl, rfl, full⟩
    simp only [bind_ok, uncurry, put']; rfl

end host

/-! ## A queue of a switch -/

section queue
variable {c : Option image.SwitchLinkControl} {q : image.SwitchQueueState}

@[agree] theorem port_credit_follow (f : Full F (portRecords c)) : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinControl F (b c)) ∧ ∀ c, Full F (portRecords (b c)))
    (image.SwitchLinkControl.credit_in_mut H c) (image.SwitchLinkControl.credit_in_mut H (thinControl F c)) := by
  rintro x one -
  rcases c with _ | _ | _ | _ | _ | _ <;> simp only [image.SwitchLinkControl.credit_in_mut] at one ⊢ <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩)

@[agree] theorem port_pfc_follow (f : Full F (portRecords c)) : Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinControl F (b c)) ∧ ∀ c, Full F (portRecords (b c)))
    (image.SwitchLinkControl.pfc_in_mut H c) (image.SwitchLinkControl.pfc_in_mut H (thinControl F c)) := by
  rintro x one -
  rcases c with _ | _ | _ | _ | _ | _ <;> simp only [image.SwitchLinkControl.pfc_in_mut] at one ⊢ <;> (try split at one) <;> cases same one
  all_goals first
    | exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩
    | (simp only [*, ite_true, ite_false, Bool.false_eq_true]; exact ⟨_, rfl, _, _, rfl, rfl, fun _ => f⟩)

@[agree] theorem credit_in_follow : Follow (Calls Eq) (image.SwitchLinkControl.credit_in H c) (image.SwitchLinkControl.credit_in H (thinControl F c)) := by
  rintro x one -
  rcases c with _ | _ | _ | _ | _ | _ <;> exact ⟨_, one, rfl⟩

@[agree] theorem pfc_in_follow : Follow (Calls Eq) (image.SwitchLinkControl.pfc_in H c) (image.SwitchLinkControl.pfc_in H (thinControl F c)) := by
  rintro x one -
  rcases c with _ | _ | _ | _ | _ | _ <;> exact ⟨_, one, rfl⟩

@[agree] theorem int_state_follow : Follow (Calls fun x y => y = x.map (thinInt F)) (image.SwitchQueueState.int_state q) (image.SwitchQueueState.int_state { q with pfc := thinControl F q.pfc }) := by
  rintro x one -
  rcases q with ⟨_, _, _, _, _ | _ | _ | _ | _ | _, _, _, _⟩ <;> cases same one <;> exact ⟨_, rfl, rfl⟩

abbrev IntLent := Option hpcc.SwitchIntState × (Option hpcc.SwitchIntState → image.SwitchQueueState)

/-- The queue lends its telemetry. There is none, or it stands alone, with the pause state, or with credits. -/
inductive Till (F : Moving) : image.SwitchQueueState → IntLent → IntLent → Prop
  | bare {q : image.SwitchQueueState} : Full F (portRecords q.pfc) → Till F q (none, fun _ => q) (none, fun _ => { q with pfc := thinControl F q.pfc })
  | alone {a b c d e f g} {u : hpcc.SwitchIntState} : Full F u.live_int.val → Till F ⟨a, b, c, d, some (.Int u), e, f, g⟩
      (some u, fun o => ⟨a, b, c, d, some (.Int (match o with | some v => v | _ => u)), e, f, g⟩)
      (some (thinInt F u), fun o => ⟨a, b, c, d, some (.Int (match o with | some v => v | _ => thinInt F u)), e, f, g⟩)
  | pause {a b c d e f g p} {u : hpcc.SwitchIntState} : Full F u.live_int.val → Till F ⟨a, b, c, d, some (.PfcInt ⟨p, u⟩), e, f, g⟩
      (some u, fun o => ⟨a, b, c, d, some (.PfcInt ⟨p, match o with | some v => v | _ => u⟩), e, f, g⟩)
      (some (thinInt F u), fun o => ⟨a, b, c, d, some (.PfcInt ⟨p, match o with | some v => v | _ => thinInt F u⟩), e, f, g⟩)
  | credit {a b c d e f g p} {u : hpcc.SwitchIntState} : Full F u.live_int.val → Till F ⟨a, b, c, d, some (.CreditInt ⟨p, u⟩), e, f, g⟩
      (some u, fun o => ⟨a, b, c, d, some (.CreditInt ⟨p, match o with | some v => v | _ => u⟩), e, f, g⟩)
      (some (thinInt F u), fun o => ⟨a, b, c, d, some (.CreditInt ⟨p, match o with | some v => v | _ => thinInt F u⟩), e, f, g⟩)

@[agree] theorem till_follow (f : Full F (portRecords q.pfc)) : Follow (Calls (Till F q)) (image.SwitchQueueState.int_state_mut q) (image.SwitchQueueState.int_state_mut { q with pfc := thinControl F q.pfc }) := by
  rintro x one -
  rcases q with ⟨_, _, _, _, _ | _ | _ | _ | _ | _, _, _, _⟩ <;> simp only [image.SwitchQueueState.int_state_mut] at one ⊢ <;> cases same one
  exacts [⟨_, rfl, .bare f⟩, ⟨_, rfl, .bare f⟩, ⟨_, rfl, .bare f⟩, ⟨_, rfl, .alone f⟩, ⟨_, rfl, .pause f⟩, ⟨_, rfl, .credit f⟩]

end queue

/-! ## Searches in the queues of a switch -/

section search
variable {F : PortSet} {v v' : alloc.vec.Vec image.SwitchQueueState}

theorem Queues.slice (Q : Queues F v v') : Slice.len (alloc.vec.Vec.deref v') = Slice.len (alloc.vec.Vec.deref v) := by
  have := congrArg List.length Q.rows
  exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using this)

theorem port_at (Q : Queues F v v') (i : Usize) : Follow (Calls fun q y => y = { q with pfc := thinControl (F i.val) q.pfc })
    (Slice.index_usize (alloc.vec.Vec.deref v) i) (Slice.index_usize (alloc.vec.Vec.deref v') i) := by
  rintro q x -
  have here := slice_get x
  obtain ⟨here', _⟩ := Q.at' (show v.val[i.val]? = some q by simpa [alloc.vec.Vec.deref, Slice.from_val] using here)
  refine ⟨_, ?_, rfl⟩
  have : (alloc.vec.Vec.deref v').val[i.val]? = some { q with pfc := thinControl (F i.val) q.pfc } := by simpa [alloc.vec.Vec.deref, Slice.from_val] using here'
  unfold Slice.index_usize
  generalize alloc.vec.Vec.deref v' = w at this ⊢
  have : w[i]? = _ := this
  rw [this]

@[agree] theorem egress_follow {link : event.LinkId} (Q : Queues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.egress_slot_loop (alloc.vec.Vec.deref v) link i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i) := by
  refine scalar.egress_slot_loop.fixpoint_induct (alloc.vec.Vec.deref v) link (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.egress_slot_loop, Q.slice]
  have step := port_at Q
  walk

@[agree] theorem port_follow (Q : Queues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.port_slot_loop (alloc.vec.Vec.deref v) i) (scalar.port_slot_loop (alloc.vec.Vec.deref v') i) := by
  refine scalar.port_slot_loop.fixpoint_induct (alloc.vec.Vec.deref v) (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.port_slot_loop (alloc.vec.Vec.deref v') i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.port_slot_loop, Q.slice]
  have step := port_at Q
  walk

@[agree] theorem serving_follow {p : event.PayloadId} (Q : Queues F v v') (i : Usize) :
    Follow (Calls Eq) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v) p i) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v') p i) := by
  refine scalar.switch.serving_queue_loop.fixpoint_induct (alloc.vec.Vec.deref v) p (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.switch.serving_queue_loop (alloc.vec.Vec.deref v') p i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.switch.serving_queue_loop, Q.slice]
  have step := port_at Q
  walk

end search

/-! ## The place of an LP -/

@[agree] theorem slot_follow {n : Node} {g k : State} (whole : g.local_node = none) (same' : k.local_node = none) : Follow (Tries fun a b => a = home n ∧ b = home n)
    (scalar.TransitionState.local_state_slot g n) (scalar.TransitionState.local_state_slot k n) := fun _ x _ => by
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at x
  cases same x
  refine ⟨.Ok (home n), ?_, _, _, rfl, rfl, rfl, rfl⟩
  simp only [scalar.TransitionState.local_state_slot, same', scalar.state_slot, lift, bind_ok]

/-- What both calls read of a host. -/
inductive Seen (F : Moving) : Option image.HostState → Option image.HostState → Prop
  | none : Seen F none none
  | bare {s : image.HostState} : Full F [] → Seen F (some { s with pfc := none }) (some { s with pfc := none })
  | link {s : image.HostState} {l : image.HostPfcState} : Full F (records l.extra) → Seen F (some { s with pfc := some l }) (some { s with pfc := some (thinPfc F l) })

theorem read_host (hs : scalar.HostStore) (i : Usize) : scalar.HostStore.state hs i = ok (HostArm.states hs)[i.val]? := by
  have one {a : image.HostState} : (if i = 0#usize then ok (some a) else ok none) = ok [a][i.val]? := by
    split
    · rename_i h; subst h; rfl
    · rw [List.getElem?_eq_none (by simp; scalar_tac)]
  cases hs with
  | Empty => rfl
  | Local => exact one
  | LocalSwift => exact one
  | Table t => simp [scalar.HostStore.state, core.slice.Slice.get, core.slice.index.Usize.get, HostArm.states, alloc.vec.Vec.deref]
  | TableSwift t => simp [scalar.HostStore.state, core.slice.Slice.get, core.slice.index.Usize.get, HostArm.states, alloc.vec.Vec.deref]

@[agree] theorem state_follow {F : Nat → Moving} {hs hs' : scalar.HostStore} {i : Usize} (H : HostRows F hs hs') :
    Follow (Calls (Seen (F i.val))) (scalar.HostStore.state hs i) (scalar.HostStore.state hs' i) := by
  rintro o one -
  refine ⟨_, read_host _ _, ?_⟩
  cases same ((read_host _ _).symm.trans one)
  rw [H.rows, List.getElem?_mapIdx]
  cases here : (HostArm.states hs)[i.val]? with
  | none => exact .none
  | some s =>
  have full := H.full _ _ here
  cases s with
  | mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 pfc f12 f13 f14 f15 f16 =>
  cases pfc with
  | none => exact .bare (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) full
  | some l => exact .link (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) (l := l) full

/-- What a call without telemetry leaves: the two states again, with the same records on their way. -/
@[reducible] def Beside (W : Way) (net : image.SimulationImage) (g k : State) : Prop := Ahead W g k ∧ g.local_node = none ∧ g.image = net

end LocalProof
