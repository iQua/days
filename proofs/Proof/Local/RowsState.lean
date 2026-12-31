import Proof.Local.RowsPart
import Proof.Local.Access

/-! # Reading the two whole states with and without the SACK rows in flight

The global filter is split into a host store, a switch array and the queues of a single switch.
Only the first queue can lose rows. The other entries retain their exact controls. -/

namespace LocalProof
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (states layout entered)
open DispatchProof.SwitchArm (ReplyTable)

/-- The filter seen while the program holds the host store. -/
structure FilterHosts (F : Nat → ReplyDebts) (hs ks : scalar.HostStore) : Prop where
  rows : states ks = (states hs).mapIdx fun i s => lessHost (F i) s
  laid : layout ks = layout hs
  has : ∀ i s, (states hs)[i]? = some s → ∀ bit, Holding (F i bit) (hostRows s bit)

/-- The port-zero test stays inside the projection when the queue number is unknown. -/
def filterLink (F : Rows) (c : Nat) (l : Option image.SwitchLinkControl) : Option image.SwitchLinkControl :=
  if c = 0 then lessControl F l else l

structure FilterQueues (F : Rows) (v w : alloc.vec.Vec image.SwitchQueueState) : Prop where
  rows : w.val = v.val.mapIdx fun c q => { q with pfc := filterLink F c q.pfc }
  has : ∀ q, v.val[0]? = some q → Holding F (portRows q)

structure FilterSwitches (F : Nat → Rows) (v w : alloc.vec.Vec image.SwitchState) : Prop where
  size : w.val.length = v.val.length
  rows : ∀ i s s', v.val[i]? = some s → w.val[i]? = some s' →
    ∃ q, s' = { s with queues := q } ∧ FilterQueues (F i) s.queues q

theorem FilterSwitches.at' {F v w} (S : FilterSwitches F v w) {i : Nat} {s} (h : v.val[i]? = some s) :
    ∃ q, w.val[i]? = some { s with queues := q } ∧ FilterQueues (F i) s.queues q := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp h
  have here := List.getElem?_eq_getElem (l := w.val) (i := i) (by rw [S.size]; exact inside)
  obtain ⟨q, eq, Q⟩ := S.rows i s _ h here
  exact ⟨q, eq ▸ here, Q⟩

variable {R : Owed} {g k x y : State}

theorem Owing.filterHosts (O : Owing R g k) : FilterHosts R.host g.hosts k.hosts :=
  ⟨O.hosts, O.laid, O.hostHas⟩

theorem Owing.filterSwitches (O : Owing R g k) : FilterSwitches R.port g.switch_states k.switch_states :=
  ⟨O.size, fun i s s' h e => by
    obtain ⟨v, eq, rows⟩ := O.ports i s s' h e
    exact ⟨v, eq, rows, fun q head => O.portHas i s q h head⟩⟩

@[shape] theorem Owing.shape (O : Owing R g k) :
    ∃ hs ss, k = { g with hosts := hs, switch_states := ss } ∧ FilterHosts R.host g.hosts hs ∧
      FilterSwitches R.port g.switch_states ss ∧ ss.len = g.switch_states.len :=
  ⟨_, _, O.rest, O.filterHosts, O.filterSwitches, UScalar.eq_of_val_eq (by simpa using O.size)⟩

/-- Reassemble the filters after the handler writes the two states. -/
theorem Owing.of_filters (whole : x.local_node = .none) (rest : y = { x with hosts := y.hosts, switch_states := y.switch_states })
    (H : FilterHosts R.host x.hosts y.hosts) (S : FilterSwitches R.port x.switch_states y.switch_states) :
    Owing R x y where
  whole := whole
  rest := rest
  hosts := H.rows
  laid := H.laid
  size := S.size
  ports := fun i s s' a b => by
    obtain ⟨v, eq, Q⟩ := S.rows i s s' a b
    exact ⟨v, eq, Q.rows⟩
  hostHas := H.has
  portHas := fun i s q a b => by
    obtain ⟨_, _, Q⟩ := S.at' a
    exact Q.has q b

@[write] theorem Owing.write (_before : Owing R g k) (whole : x.local_node = .none)
    (rest : y = { x with hosts := y.hosts, switch_states := y.switch_states })
    (H : FilterHosts R.host x.hosts y.hosts) (S : FilterSwitches R.port x.switch_states y.switch_states) :
    Owing R x y := .of_filters whole rest H S

namespace Rows

section host
variable {F : Nat → ReplyDebts} {hs ks : scalar.HostStore} {i : Usize}

structure HostLoan (hs ks : scalar.HostStore) (i : Usize) (s : image.HostState) (j : stage_index.HostStageSlot)
    (b c : Option Host → scalar.HostStore) : Prop where
  left : HostArm.Entered hs i s j b
  right : ∃ s', HostArm.Entered ks i s' j c

inductive Entries (F : Nat → ReplyDebts) (hs ks : scalar.HostStore) (i : Usize) : Lent → Lent → Prop
  | someRow {s : image.HostState} {j b c} : HostLoan hs ks i s j b c → FilterHosts F hs ks →
      Holding (F i.val false) (HostArm.optionsOf s.tcp_receivers) → Holding (F i.val true) (HostArm.bitmapsOf s.swift_receivers) →
      Entries F hs ks i (some (s, j), b) (some ({ s with tcp_receivers := lessReceivers (F i.val false) s.tcp_receivers, swift_receivers := lessEnds (F i.val true) s.swift_receivers }, j), c)
  | missing {b y} : Entries F hs ks i (none, b) y

@[agree] theorem enter (H : FilterHosts F hs ks) :
    Follow (Calls (Entries F hs ks i)) (scalar.HostStore.entry_mut hs i) (scalar.HostStore.entry_mut ks i) := by
  rintro ⟨o, b⟩ one -
  obtain ⟨o', c, two, missing⟩ := entry_returns ks i
  refine ⟨_, two, ?_⟩
  cases o with
  | none => exact .missing
  | some pair =>
    obtain ⟨s, j⟩ := pair
    have E := entered one
    obtain ⟨b', other⟩ := entry_at (hs := ks) (i := i) (s := lessHost (F i.val) s) (j := j)
      (by rw [H.rows, List.getElem?_mapIdx, E.state]; rfl) (by rw [HostArm.layout_indices H.laid]; exact E.index)
    cases Completion.same (two.symm.trans other)
    exact .someRow ⟨E, _, entered other⟩ H (H.has _ _ E.state false) (H.has _ _ E.state true)

@[write] theorem store {s j b c} {v v' : image.HostState} {j'} (H : FilterHosts F hs ks)
    (L : HostLoan hs ks i s j b c) (same : v' = { v with tcp_receivers := lessReceivers (F i.val false) v.tcp_receivers, swift_receivers := lessEnds (F i.val true) v.swift_receivers })
    (has : Holding (F i.val false) (HostArm.optionsOf v.tcp_receivers))
    (bits : Holding (F i.val true) (HostArm.bitmapsOf v.swift_receivers)) :
    FilterHosts F (b (some (v, j'))) (c (some (v', j'))) := by
  obtain ⟨E, _, K⟩ := L
  subst v'
  refine ⟨?_, ?_, fun m a here => ?_⟩
  · rw [E.stored, K.stored, H.rows, mapped_set]; rfl
  · exact Prod.ext (by rw [show (layout _).1 = _ from K.indexed _ _, show (layout _).1 = _ from E.indexed _ _, HostArm.layout_indices H.laid])
      ((K.formed _ _).trans ((congrArg Prod.snd H.laid).trans (E.formed _ _).symm))
  · rw [E.stored, set_look E.state] at here
    split at here
    · subst_vars; cases here; intro bit; cases bit <;> assumption
    · exact H.has _ _ here

@[agree] theorem read (H : FilterHosts F hs ks) :
    Follow (Calls fun o o' => o' = o.map fun (s : image.HostState) =>
      { s with tcp_receivers := lessReceivers (F i.val false) s.tcp_receivers, swift_receivers := lessEnds (F i.val true) s.swift_receivers })
      (scalar.HostStore.state hs i) (scalar.HostStore.state ks i) := by
  intro a one _
  cases Completion.same ((read_host _ _).symm.trans one)
  refine ⟨_, read_host _ _, ?_⟩
  rw [H.rows, List.getElem?_mapIdx]; rfl

end host

section queues
variable {F : Rows} {v w : alloc.vec.Vec image.SwitchQueueState} {c : Usize}

@[shape] theorem size (Q : FilterQueues F v w) : w.len = v.len :=
  UScalar.eq_of_val_eq (by simpa using congrArg List.length Q.rows)

theorem atQueue (Q : FilterQueues F v w) {i : Nat} {q} (h : v.val[i]? = some q) :
    w.val[i]? = some { q with pfc := filterLink F i q.pfc } := by
  rw [Q.rows, List.getElem?_mapIdx, h]; rfl

@[agree] theorem queue_mut (Q : FilterQueues F v w) :
    Follow (Calls fun x y => ∃ q b b', x = (q, b) ∧ y = ({ q with pfc := filterLink F c.val q.pfc }, b') ∧
      Bay v w c q b b' ∧ FilterQueues F v w) (alloc.vec.Vec.index_mut one v c) (alloc.vec.Vec.index_mut one w c) := by
  rintro ⟨q, b⟩ x -
  obtain ⟨here, put⟩ := mut_get x
  obtain ⟨b', y⟩ := mut_of (v := w) (i := c) (atQueue Q here)
  exact ⟨_, y, _, _, _, rfl, rfl, ⟨here, put, (mut_get y).2⟩, Q⟩

@[agree] theorem queue (Q : FilterQueues F v w) :
    Follow (Calls fun q y => y = { q with pfc := filterLink F c.val q.pfc } ∧ v.val[c.val]? = some q)
      (alloc.vec.Vec.index one v c) (alloc.vec.Vec.index one w c) := by
  rintro q x -
  exact ⟨_, index_of (atQueue Q (index_get x)), rfl, index_get x⟩

theorem give_queue {q b b'} {a a' : image.SwitchQueueState} (Q : FilterQueues F v w) (P : Bay v w c q b b')
    (alike : a' = { a with pfc := filterLink F c.val a.pfc }) (has : c.val = 0 → Holding F (portRows a)) :
    FilterQueues F (b a) (b' a') := by
  subst a'
  refine ⟨by rw [P.one, P.two, Q.rows, mapped_set], fun u here => ?_⟩
  rw [P.one, set_look P.here] at here
  split at here
  · cases here; exact has (Eq.symm ‹_›)
  · exact Q.has _ here

@[write] theorem store_queue {q b b'} {a a' : image.SwitchQueueState} (Q : FilterQueues F v w) (P : Bay v w c q b b')
    (alike : a' = { a with pfc := filterLink F c.val a.pfc }) (stays : SwitchArm.optionsOf a.pfc = SwitchArm.optionsOf q.pfc) :
    FilterQueues F (b a) (b' a') := by
  refine give_queue Q P alike fun h => ?_
  have here := P.here
  rw [h] at here
  unfold portRows
  rw [stays]
  exact Q.has q here

end queues

section switches
variable {F : Nat → Rows} {v w : alloc.vec.Vec image.SwitchState} {i : Usize}

@[agree] theorem switch_mut (S : FilterSwitches F v w) :
    Follow (Calls fun x y => ∃ s q b b', x = (s, b) ∧ y = ({ s with queues := q }, b') ∧
      Site v w i s b b' ∧ FilterSwitches F v w ∧ FilterQueues (F i.val) s.queues q)
      (alloc.vec.Vec.index_mut one v i) (alloc.vec.Vec.index_mut one w i) := by
  rintro ⟨s, b⟩ x -
  obtain ⟨here, put⟩ := mut_get x
  obtain ⟨q, here', Q⟩ := S.at' here
  obtain ⟨b', y⟩ := mut_of (i := i) here'
  exact ⟨_, y, _, _, _, _, rfl, rfl, ⟨here, put, (mut_get y).2⟩, S, Q⟩

@[agree] theorem switch (S : FilterSwitches F v w) :
    Follow (Calls fun s y => ∃ q, y = { s with queues := q } ∧ FilterQueues (F i.val) s.queues q ∧ v.val[i.val]? = some s)
      (alloc.vec.Vec.index one v i) (alloc.vec.Vec.index one w i) := by
  rintro s x -
  obtain ⟨q, here, Q⟩ := S.at' (index_get x)
  exact ⟨_, index_of here, _, rfl, Q, index_get x⟩

@[write] theorem store_switch {s b b'} {a a' : image.SwitchState} (S : FilterSwitches F v w) (P : Site v w i s b b')
    (alike : a' = { a with queues := a'.queues }) (Q : FilterQueues (F i.val) a.queues a'.queues) :
    FilterSwitches F (b a) (b' a') := by
  refine ⟨by rw [P.one, P.two]; simp [S.size], fun j x y h e => ?_⟩
  rw [P.one, set_look P.here] at h
  have other := (S.at' P.here).choose_spec.1
  rw [P.two, set_look other] at e
  split at h
  · subst j; cases h; rw [ite_eq_left rfl] at e; cases e; exact ⟨_, alike, Q⟩
  · rw [ite_eq_right ‹_›] at e; exact S.rows j x y h e

end switches
end Rows
end LocalProof
