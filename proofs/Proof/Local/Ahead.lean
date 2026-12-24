import Proof.Local.Records
import Proof.Local.State
import Proof.Local.Spray

/-! # The serial state without the telemetry records that are on their way

`Ahead W g k`: `W` are the records that the serial engine has installed in this round, by the LP and the port where they are,
and `k` is the serial state `g` without them. No engine has the state `k`. Each worker has a part of it: `Part n k l`.

A handler that runs on `g` runs on `k` too, and does the same. `walk` shows it with the relation `Follow`; the lemmas here say
what the two calls read and write. The tables of hosts, switches and queues have a relation each, with one rule for a write. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

/-! ## The telemetry of a host and of a queue -/

@[reducible] def thinHpcc (F : Moving) (s : hpcc.HostHpccState) : hpcc.HostHpccState := { s with live_int := thin F s.live_int }
@[reducible] def thinExtra (F : Moving) (e : Option image.HostLinkExtra) : Option image.HostLinkExtra := match e with
  | none => none
  | some e => match e with
    | .Credit c => some (.Credit c)
    | .Hpcc s => some (.Hpcc (thinHpcc F s))
    | .CreditHpcc c s => some (.CreditHpcc c (thinHpcc F s))
@[reducible] def thinPfc (F : Moving) (l : image.HostPfcState) : image.HostPfcState := { l with extra := thinExtra F l.extra }
@[reducible] def thinLink (F : Moving) (l : Option image.HostPfcState) : Option image.HostPfcState := match l with
  | none => none
  | some l => some (thinPfc F l)

@[asks] theorem linked {F : Moving} {l : Option image.HostPfcState} : core.option.Option.is_some (thinLink F l) = core.option.Option.is_some l := by cases l <;> rfl
@[asks] theorem linked' {F : Moving} {l : image.HostPfcState} : core.option.Option.is_some (some (thinPfc F l)) = core.option.Option.is_some (some l) := rfl

/-- The telemetry records of a host. -/
@[reducible] def records (e : Option image.HostLinkExtra) : List hpcc.HpccPacketInt := match e with
  | none => []
  | some e => match e with
    | .Credit _ => []
    | .Hpcc s => s.live_int.val
    | .CreditHpcc _ s => s.live_int.val
@[reducible] def linkRecords (l : Option image.HostPfcState) : List hpcc.HpccPacketInt := match l with
  | none => []
  | some l => records l.extra

@[reducible] def thinInt (F : Moving) (s : hpcc.SwitchIntState) : hpcc.SwitchIntState := { s with live_int := thin F s.live_int }
@[reducible] def thinControl (F : Moving) (c : Option image.SwitchLinkControl) : Option image.SwitchLinkControl := match c with
  | none => none
  | some c => match c with
    | .Pfc p => some (.Pfc p)
    | .Credit c => some (.Credit c)
    | .Int s => some (.Int (thinInt F s))
    | .PfcInt s => some (.PfcInt { s with int := thinInt F s.int })
    | .CreditInt s => some (.CreditInt { s with int := thinInt F s.int })
@[reducible] def thinQueue (F : Moving) (q : image.SwitchQueueState) : image.SwitchQueueState := { q with pfc := thinControl F q.pfc }

/-- The telemetry records of a queue. -/
@[reducible] def portRecords (c : Option image.SwitchLinkControl) : List hpcc.HpccPacketInt := match c with
  | none => []
  | some c => match c with
    | .Pfc _ => []
    | .Credit _ => []
    | .Int s => s.live_int.val
    | .PfcInt s => s.int.live_int.val
    | .CreditInt s => s.int.live_int.val

/-! ## The hosts -/

section hosts
variable {F : Nat → Moving} {hs hs' : scalar.HostStore} {i : Usize}

/-- `hs'` are the hosts `hs` without the records in `F`. -/
structure HostRows (F : Nat → Moving) (hs hs' : scalar.HostStore) : Prop where
  rows : HostArm.states hs' = (HostArm.states hs).mapIdx fun i s => { s with pfc := thinLink (F i) s.pfc }
  full : ∀ i s, (HostArm.states hs)[i]? = some s → Full (F i) (linkRecords s.pfc)
  indices : HostArm.indices hs' = HostArm.indices hs
  tabled : HostArm.tabled hs' = HostArm.tabled hs

/-- An access to a host returns, and it lends the host if there is one. -/
theorem entry_returns (hs : scalar.HostStore) (i : Usize) :
    ∃ o b, scalar.HostStore.entry_mut hs i = ok (o, b) ∧ (o = none → (HostArm.states hs)[i.val]? = none ∨ (HostArm.indices hs)[i.val]? = none) := by
  have none {α : Type} {v : alloc.vec.Vec α} (h : ¬i < v.len) : v.val[i.val]? = none := List.getElem?_eq_none (by scalar_tac)
  have single {α : Type} {l : List α} {a : α} (h : ¬i = 0#usize) (e : l = [a]) : l[i.val]? = .none := List.getElem?_eq_none (by subst e; simp; scalar_tac)
  have both {S I : Type} {s : alloc.vec.Vec S} {t : alloc.vec.Vec I} (h : i < s.len) (h' : i < t.len) :
      ∃ a b c d, alloc.vec.Vec.index_mut one s i = ok (a, b) ∧ alloc.vec.Vec.index_mut one t i = ok (c, d) := by
    have h : i.val < s.val.length := by scalar_tac
    have h' : i.val < t.val.length := by scalar_tac
    obtain ⟨_, x⟩ := mut_of (List.getElem?_eq_getElem h)
    obtain ⟨_, y⟩ := mut_of (List.getElem?_eq_getElem h')
    exact ⟨_, _, _, _, x, y⟩
  cases hs with
  | Empty => exact ⟨_, _, rfl, fun _ => .inl rfl⟩
  | Local e =>
    unfold scalar.HostStore.entry_mut; dsimp only
    split
    · exact ⟨_, _, rfl, nofun⟩
    · exact ⟨_, _, rfl, fun _ => .inl (single ‹_› rfl)⟩
  | Table t =>
    unfold scalar.HostStore.entry_mut; dsimp only
    split
    · rename_i h
      split
      · rename_i h'
        obtain ⟨a, b, c, d, x, y⟩ := both h h'
        simp only [x, y]; exact ⟨some (a, c), _, (bind_tc_ok _ _).trans (bind_tc_ok _ _), nofun⟩
      · exact ⟨_, _, rfl, fun _ => .inr (none ‹_›)⟩
    · exact ⟨_, _, rfl, fun _ => .inl (none ‹_›)⟩
  | LocalSwift e =>
    unfold scalar.HostStore.entry_mut scalar.HostStore.swift_entry_mut; dsimp only
    split
    · exact ⟨_, _, rfl, nofun⟩
    · exact ⟨_, _, rfl, fun _ => .inl (single ‹_› rfl)⟩
  | TableSwift t =>
    unfold scalar.HostStore.entry_mut scalar.HostStore.swift_entry_mut; dsimp only
    split
    · rename_i h
      split
      · rename_i h'
        obtain ⟨a, b, c, d, x, y⟩ := both h h'
        simp only [x, y]; exact ⟨some (a, c), _, (bind_tc_ok _ _).trans (bind_tc_ok _ _), nofun⟩
      · exact ⟨_, _, rfl, fun _ => .inr (none ‹_›)⟩
    · exact ⟨_, _, rfl, fun _ => .inl (none ‹_›)⟩

/-- Both stores lend the host at one slot. -/
structure Given (F : Nat → Moving) (hs hs' : scalar.HostStore) (i : Usize) (s : image.HostState) (j : stage_index.HostStageSlot) (b b' : Option Host → scalar.HostStore) : Prop where
  one : HostArm.Entered hs i s j b
  two : ∃ s', HostArm.Entered hs' i s' j b'

/-- Both stores lend the host, or the first has none. A host has link control in both or in neither. -/
inductive Lends (F : Nat → Moving) (hs hs' : scalar.HostStore) (i : Usize) : Lent → Lent → Prop
  | bare {s : image.HostState} {j b b'} : Given F hs hs' i { s with pfc := none } j b b' → HostRows F hs hs' → Full (F i.val) [] → Lends F hs hs' i (some ({ s with pfc := none }, j), b) (some ({ s with pfc := none }, j), b')
  | link {s : image.HostState} {l : image.HostPfcState} {j b b'} : Given F hs hs' i { s with pfc := some l } j b b' → HostRows F hs hs' → Full (F i.val) (records l.extra) →
      Lends F hs hs' i (some ({ s with pfc := some l }, j), b) (some ({ s with pfc := some (thinPfc (F i.val) l) }, j), b')
  | none {b y} : Lends F hs hs' i (none, b) y

@[agree] theorem enter_follow (H : HostRows F hs hs') : Follow (Calls (Lends F hs hs' i)) (scalar.HostStore.entry_mut hs i) (scalar.HostStore.entry_mut hs' i) := by
  rintro ⟨x, b⟩ one -
  obtain ⟨o, b', two, missing⟩ := entry_returns hs' i
  refine ⟨_, two, ?_⟩
  cases x with
  | none => exact .none
  | some x =>
  obtain ⟨s, j⟩ := x
  have E := HostArm.entered one
  cases o with
  | none =>
    rcases missing rfl with h | h
    · rw [H.rows, List.getElem?_mapIdx, E.state] at h; cases h
    · rw [H.indices, E.index] at h; cases h
  | some o =>
    obtain ⟨s', j'⟩ := o
    have E' := HostArm.entered two
    have a := E'.state
    have c := E'.index
    rw [H.rows, List.getElem?_mapIdx, E.state] at a
    rw [H.indices, E.index] at c
    cases a; cases c
    have full := H.full _ _ E.state
    cases s with
    | mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 pfc f12 f13 f14 f15 f16 =>
    cases pfc with
    | none => exact .bare (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) ⟨E, _, E'⟩ H full
    | some l => exact .link (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) (l := l) ⟨E, _, E'⟩ H full

/-- Both stores take back a host. `F'` may name more records of this host. -/
theorem HostRows.give {F' : Nat → Moving} {s j b b'} {v v' : image.HostState} {j'} (H : HostRows F hs hs') (G : Given F hs hs' i s j b b') (other : ∀ m, m ≠ i.val → F' m = F m)
    (alike : v' = { v with pfc := thinLink (F' i.val) v.pfc }) (full : Full (F' i.val) (linkRecords v.pfc)) : HostRows F' (b (some (v, j'))) (b' (some (v', j'))) := by
  obtain ⟨E, _, E'⟩ := G
  subst alike
  refine ⟨?_, fun m s here => ?_, by rw [E.indexed, E'.indexed, H.indices], by rw [E.formed, E'.formed, H.tabled]⟩
  · rw [E.stored, E'.stored, H.rows]
    apply List.ext_getElem?
    intro m
    by_cases h : i.val = m
    · subst h
      by_cases inside : i.val < (HostArm.states hs).length
      · simp [inside]
      · simp [inside]
    · simp [h, other m (Ne.symm h)]
  · rw [E.stored, List.getElem?_set] at here
    split at here
    · rename_i h; subst h
      split at here
      · cases here; exact full
      · cases here
    · rename_i h
      rw [other m (Ne.symm h)]; exact H.full m s here

@[write] theorem HostRows.put {s j b b'} {v v' : image.HostState} {j'} (H : HostRows F hs hs') (G : Given F hs hs' i s j b b')
    (alike : v' = { v with pfc := thinLink (F i.val) v.pfc }) (full : Full (F i.val) (linkRecords v.pfc)) : HostRows F (b (some (v, j'))) (b' (some (v', j'))) :=
  H.give G (fun _ _ => rfl) alike full

end hosts

/-! ## The queues of a switch -/

/-- The records on their way to the ports of one switch, and the links of these ports. No call changes the links. -/
structure PortSet where
  due : Nat → Moving
  links : List (Option event.LinkId)
instance : CoeFun PortSet fun _ => Nat → Moving := ⟨PortSet.due⟩

section queues
variable {F : PortSet} {v v' : alloc.vec.Vec image.SwitchQueueState} {c : Usize}

/-- `v'` are the queues `v` without the records in `F`. -/
structure Queues (F : PortSet) (v v' : alloc.vec.Vec image.SwitchQueueState) : Prop where
  rows : v'.val = v.val.mapIdx fun c q => { q with pfc := thinControl (F c) q.pfc }
  links : v.val.map (·.egress_link) = F.links
  full : ∀ c q, v.val[c]? = some q → Full (F c) (portRecords q.pfc)

@[shape] theorem Queues.size (Q : Queues F v v') : v'.len = v.len := by
  have := congrArg List.length Q.rows
  exact UScalar.eq_of_val_eq (by simpa using this)

theorem Queues.at' (Q : Queues F v v') {i : Nat} {q} (h : v.val[i]? = some q) : v'.val[i]? = some { q with pfc := thinControl (F i) q.pfc } ∧ Full (F i) (portRecords q.pfc) := by
  refine ⟨?_, Q.full i q h⟩
  rw [Q.rows, List.getElem?_mapIdx, h]; rfl

/-- Both tables lend the queue `c`. -/
structure Bay (v v' : alloc.vec.Vec image.SwitchQueueState) (c : Usize) (q : image.SwitchQueueState) (b b' : image.SwitchQueueState → alloc.vec.Vec image.SwitchQueueState) : Prop where
  here : v.val[c.val]? = some q
  one : ∀ a, (b a).val = v.val.set c.val a
  two : ∀ a, (b' a).val = v'.val.set c.val a

@[agree] theorem queue_mut_follow (Q : Queues F v v') :
    Follow (Calls fun x y => ∃ q b b', x = (q, b) ∧ y = ({ q with pfc := thinControl (F c.val) q.pfc }, b') ∧ Bay v v' c q b b' ∧ Queues F v v' ∧ Full (F c.val) (portRecords q.pfc))
      (alloc.vec.Vec.index_mut one v c) (alloc.vec.Vec.index_mut one v' c) := by
  rintro ⟨q, b⟩ x -
  obtain ⟨here, put⟩ := mut_get x
  obtain ⟨here', full⟩ := Q.at' here
  obtain ⟨b', y⟩ := mut_of here'
  exact ⟨_, y, _, _, _, rfl, rfl, ⟨here, put, (mut_get y).2⟩, Q, full⟩

theorem index_get {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a} (h : alloc.vec.Vec.index one v i = ok a) : v.val[i.val]? = some a := by
  simp only [alloc.vec.Vec.index_slice_index] at h; exact slice_get h
theorem index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a} (h : v.val[i.val]? = some a) : alloc.vec.Vec.index one v i = ok a := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact StoreProof.vindex _ _ inside

@[agree] theorem queue_follow (Q : Queues F v v') :
    Follow (Calls fun q y => y = { q with pfc := thinControl (F c.val) q.pfc } ∧ Full (F c.val) (portRecords q.pfc) ∧ v.val[c.val]? = some q) (alloc.vec.Vec.index one v c) (alloc.vec.Vec.index one v' c) := by
  rintro q x -
  obtain ⟨here, full⟩ := Q.at' (index_get x)
  exact ⟨_, index_of here, rfl, full, index_get x⟩

theorem set_links {l : List image.SwitchQueueState} {i : Nat} {q a : image.SwitchQueueState} (here : l[i]? = some q) (stays : a.egress_link = q.egress_link) :
    (l.set i a).map (·.egress_link) = l.map (·.egress_link) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  rw [List.map_set, stays, ← List.getElem_map (fun q : image.SwitchQueueState => q.egress_link) (h := by simpa using inside)]
  exact List.set_getElem_self _

theorem Queues.give {F' : PortSet} {q b b'} {a a' : image.SwitchQueueState} (Q : Queues F v v') (P : Bay v v' c q b b') (other : ∀ m, m ≠ c.val → F' m = F m)
    (same' : F'.links = F.links) (stays : a.egress_link = q.egress_link) (alike : a' = { a with pfc := thinControl (F' c.val) a.pfc }) (full : Full (F' c.val) (portRecords a.pfc)) : Queues F' (b a) (b' a') := by
  subst alike
  refine ⟨?_, by rw [P.one, same', ← Q.links]; exact set_links P.here stays, fun m s here => ?_⟩
  · rw [P.one, P.two, Q.rows]
    apply List.ext_getElem?
    intro m
    by_cases h : c.val = m
    · subst h
      by_cases inside : c.val < v.val.length
      · simp [inside]
      · simp [inside]
    · simp [h, other m (Ne.symm h)]
  · rw [P.one, List.getElem?_set] at here
    split at here
    · rename_i h; subst h
      split at here
      · cases here; exact full
      · cases here
    · rename_i h
      rw [other m (Ne.symm h)]; exact Q.full m s here

@[write] theorem Queues.put {q b b'} {a a' : image.SwitchQueueState} (Q : Queues F v v') (P : Bay v v' c q b b')
    (stays : a.egress_link = q.egress_link) (alike : a' = { a with pfc := thinControl (F c.val) a.pfc }) (full : Full (F c.val) (portRecords a.pfc)) : Queues F (b a) (b' a') :=
  Q.give P (fun _ _ => rfl) rfl stays alike full

end queues

/-! ## The switches -/

section switches
variable {F : Nat → PortSet} {v v' : alloc.vec.Vec image.SwitchState} {i : Usize}

/-- `v'` are the switches `v` without the records in `F`. -/
structure Switches (F : Nat → PortSet) (v v' : alloc.vec.Vec image.SwitchState) : Prop where
  size : v'.val.length = v.val.length
  rows : ∀ i s s', v.val[i]? = some s → v'.val[i]? = some s' → ∃ q, s' = { s with queues := q } ∧ Queues (F i) s.queues q

theorem Switches.len (S : Switches F v v') : v'.len = v.len := UScalar.eq_of_val_eq (by simpa using S.size)

theorem Switches.at' (S : Switches F v v') {i : Nat} {s} (h : v.val[i]? = some s) : ∃ q, v'.val[i]? = some { s with queues := q } ∧ Queues (F i) s.queues q := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp h
  have here := List.getElem?_eq_getElem (l := v'.val) (i := i) (by rw [S.size]; exact inside)
  obtain ⟨q, eq, Q⟩ := S.rows i s _ h here
  exact ⟨q, eq ▸ here, Q⟩

/-- Both tables lend the switch `i`. -/
structure Site (v v' : alloc.vec.Vec image.SwitchState) (i : Usize) (s : image.SwitchState) (b b' : image.SwitchState → alloc.vec.Vec image.SwitchState) : Prop where
  here : v.val[i.val]? = some s
  one : ∀ a, (b a).val = v.val.set i.val a
  two : ∀ a, (b' a).val = v'.val.set i.val a

@[agree] theorem switch_mut_follow (S : Switches F v v') :
    Follow (Calls fun x y => ∃ s q b b', x = (s, b) ∧ y = ({ s with queues := q }, b') ∧ Site v v' i s b b' ∧ Switches F v v' ∧ Queues (F i.val) s.queues q)
      (alloc.vec.Vec.index_mut one v i) (alloc.vec.Vec.index_mut one v' i) := by
  rintro ⟨s, b⟩ x -
  obtain ⟨here, put⟩ := mut_get x
  obtain ⟨q, here', Q⟩ := S.at' here
  obtain ⟨b', y⟩ := mut_of here'
  exact ⟨_, y, _, _, _, _, rfl, rfl, ⟨here, put, (mut_get y).2⟩, S, Q⟩

@[agree] theorem switch_follow (S : Switches F v v') :
    Follow (Calls fun s y => ∃ q, y = { s with queues := q } ∧ Queues (F i.val) s.queues q ∧ v.val[i.val]? = some s) (alloc.vec.Vec.index one v i) (alloc.vec.Vec.index one v' i) := by
  rintro s x -
  obtain ⟨q, here, Q⟩ := S.at' (index_get x)
  exact ⟨_, index_of here, _, rfl, Q, index_get x⟩

theorem Switches.give {F' : Nat → PortSet} {s b b'} {a a' : image.SwitchState} (S : Switches F v v') (P : Site v v' i s b b') (other : ∀ m, m ≠ i.val → F' m = F m)
    (alike : a' = { a with queues := a'.queues }) (Q : Queues (F' i.val) a.queues a'.queues) : Switches F' (b a) (b' a') := by
  refine ⟨by rw [P.one, P.two]; simp [S.size], fun m x x' here here' => ?_⟩
  rw [P.one, List.getElem?_set] at here
  rw [P.two, List.getElem?_set] at here'
  split at here
  · rename_i h; subst h
    split at here <;> cases here
    rw [ite_eq_left rfl] at here'
    split at here' <;> cases here'
    exact ⟨_, alike, Q⟩
  · rename_i h
    rw [ite_eq_right h] at here'
    rw [other m (Ne.symm h)]; exact S.rows m x x' here here'

@[write] theorem Switches.put {s b b'} {a a' : image.SwitchState} (S : Switches F v v') (P : Site v v' i s b b')
    (alike : a' = { a with queues := a'.queues }) (Q : Queues (F i.val) a.queues a'.queues) : Switches F (b a) (b' a') :=
  S.give P (fun _ _ => rfl) alike Q

end switches

/-! ## The state -/

/-- The records on their way to hosts, and to the ports of switches. -/
structure Way where
  host : Nat → Moving
  port : Nat → PortSet

/-- **`k` is `g` without the records that are on their way**, and the tables of `g` have these records. -/
structure Ahead (W : Way) (g k : State) : Prop where
  hosts : HostRows W.host g.hosts k.hosts
  switches : Switches W.port g.switch_states k.switch_states
  rest : k = { g with hosts := k.hosts, switch_states := k.switch_states }

@[shape] theorem Ahead.shape {W : Way} {g k : State} (A : Ahead W g k) :
    ∃ hs ss, k = { g with hosts := hs, switch_states := ss } ∧ ss.len = g.switch_states.len := ⟨_, _, A.rest, A.switches.len⟩

end LocalProof
