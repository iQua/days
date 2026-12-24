import Proof.Hpcc.Int
import Proof.Dispatch.Handover
import Proof.Local.HostReady
import Proof.Local.SwitchStart
import Proof.Local.Spray

/-! # A telemetry table without the records that are on their way

When the serial engine sends a packet of HPCC, it installs the packet's telemetry record at the target at once. A worker puts the
record into its outbox, and the target gets it at the end of the round. So during a round the serial tables have some records
that no worker has yet. `thin F t` is the table `t` without the records of the packets in `F`. The operations on tables
commute with it, for a packet that is not in `F`. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion (bound same)
open HpccProof (StrictlySortedBy)
open private DispatchProof.HostArm.inserting from Proof.Dispatch.Handover

abbrev Telemetry := alloc.vec.Vec hpcc.HpccPacketInt

/-- The records are in the order of their packets, and each packet has at most one. -/
def Sorted (t : Telemetry) : Prop := t.val.Pairwise (·.payload.val < ·.payload.val)

def thin (F : Nat → Bool) (t : Telemetry) : Telemetry :=
  alloc.vec.Vec.from (t.val.filter fun r => !F r.payload.val) ((List.length_filter_le _ _).trans t.property)

theorem from_val {α : Type} {l : List α} {h} : (alloc.vec.Vec.from l h).val = l := by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]

variable {F : Nat → Bool} {t t' u : Telemetry} {r : hpcc.HpccPacketInt} {p : event.PayloadId} {b b' : Bool}

theorem thin_val : (thin F t).val = t.val.filter fun r => !F r.payload.val := from_val
theorem Sorted.thin (s : Sorted t) : Sorted (thin F t) := by unfold Sorted; rw [thin_val]; exact List.Pairwise.filter _ s

theorem sorted_iff : Sorted t ↔ StrictlySortedBy (fun x => x.payload.val) t.val :=
  List.pairwise_iff_getElem

/-- An insertion that changes nothing found a record of the packet. -/
theorem refused (pos : Usize) (run : hpcc.live_int_insert_loop0 t r pos = ok (false, t')) : t' = t ∧ ∃ e ∈ t.val, e.payload = r.payload := by
  rw [hpcc.live_int_insert_loop0.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : pos.val < t.val.length := (UScalar.lt_equiv _ _).mp more
    rw [HpccProof.vec_index_usize_eq t pos inside, bind_ok] at run
    split at run
    · rename_i eq
      exact ⟨(Prod.mk.inj (same run)).2.symm, _, List.getElem_mem inside, eq⟩
    · split at run
      · obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases (Prod.mk.inj (same run)).1
      · obtain ⟨pos1, add, run⟩ := bound run
        have moved : pos1.val = pos.val + 1 := by
          have := UScalar.add_equiv pos 1#usize
          rw [add] at this; exact this.2.1
        exact refused pos1 run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases (Prod.mk.inj (same run)).1
termination_by t.val.length - pos.val
decreasing_by omega

/-- What an insertion into a sorted table does. -/
theorem insert_run (s : Sorted t) (run : hpcc.live_int_insert t r = ok (b, t')) :
    if b then (∀ e ∈ t.val, e.payload.val ≠ r.payload.val) ∧ Sorted t' ∧
      t'.val = t.val.filter (·.payload.val < r.payload.val) ++ r :: t.val.filter (r.payload.val < ·.payload.val) ∧
      ∃ front back, t.val = front ++ back ∧ t'.val = front ++ r :: back
    else t' = t ∧ ∃ e ∈ t.val, e.payload = r.payload := by
  cases b with
  | false => exact refused _ run
  | true =>
  have room : t.val.length < Usize.max := by
    obtain ⟨front, back, old, new, _⟩ := DispatchProof.HostArm.inserting 0#usize (Nat.zero_le _) (by simp) run
    have := t'.property
    rw [new] at this; rw [old]; simp at this ⊢; omega
  obtain ⟨_, _, ran, spec⟩ := HpccProof.live_int_insert_spec t r (sorted_iff.mp s) room
  cases same (ran.symm.trans run)
  split at spec
  · exact absurd spec.1 (by simp)
  rename_i no
  obtain ⟨-, sorted, p, le, eq⟩ := spec
  have S := sorted_iff.mpr sorted
  have S' := S
  unfold Sorted at S'
  rw [eq, List.append_assoc, List.pairwise_append] at S'
  obtain ⟨_, two, three⟩ := S'
  obtain ⟨two, _⟩ := List.pairwise_cons.mp two
  have low : ∀ e ∈ t.val.take p, e.payload.val < r.payload.val := fun e mem => three e mem r (by simp)
  have high : ∀ e ∈ t.val.drop p, r.payload.val < e.payload.val := two
  refine ⟨fun e mem eq => no ⟨e, mem, UScalar.eq_of_val_eq eq⟩, S, ?_, _, _, (List.take_append_drop p t.val).symm, by rw [eq]; simp⟩
  rw [eq]
  have cut := (List.take_append_drop p t.val).symm
  conv_rhs => rw [cut]
  rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using low), List.filter_eq_nil_iff.mpr (by simpa using fun e h => (high e h).le),
    List.filter_eq_nil_iff.mpr (by simpa using fun e h => (low e h).le), List.filter_eq_self.mpr (by simpa using high)]
  simp

/-- What a removal from a sorted table does. -/
theorem remove_run (s : Sorted t) {o} (run : hpcc.live_int_remove t p = ok (o, t')) :
    Sorted t' ∧ t'.val = t.val.filter (·.payload.val ≠ p.val) ∧ o = t.val.find? (·.payload.val = p.val) := by
  obtain ⟨_, _, ran, spec⟩ := HpccProof.live_int_remove_spec t p (sorted_iff.mp s)
  cases same (ran.symm.trans run)
  cases o with
  | none =>
    obtain ⟨rfl, no⟩ := spec
    have no : ∀ e ∈ t'.val, e.payload.val ≠ p.val := fun e mem eq => no e mem (UScalar.eq_of_val_eq eq)
    exact ⟨s, (List.filter_eq_self.mpr (by simpa using no)).symm, (List.find?_eq_none.mpr (by simpa using no)).symm⟩
  | some r =>
    obtain ⟨i, hi, is, named, eq, sorted⟩ := spec
    have cut : t.val = t.val.take i ++ r :: t.val.drop (i + 1) := by rw [is, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have S := s
    unfold Sorted at S
    rw [cut, List.pairwise_append] at S
    obtain ⟨_, two, three⟩ := S
    obtain ⟨two, _⟩ := List.pairwise_cons.mp two
    have low : ∀ e ∈ t.val.take i, e.payload.val ≠ p.val := fun e mem => named ▸ (three e mem r (by simp)).ne
    have high : ∀ e ∈ t.val.drop (i + 1), e.payload.val ≠ p.val := fun e mem => named ▸ (two e mem).ne'
    refine ⟨sorted_iff.mpr sorted, ?_, ?_⟩
    · rw [eq]
      conv_rhs => rw [cut]
      rw [List.filter_append, List.filter_cons_of_neg (by simp [named]), List.filter_eq_self.mpr (by simpa using low), List.filter_eq_self.mpr (by simpa using high)]
    · conv_rhs => rw [cut]
      rw [List.find?_append, List.find?_eq_none.mpr (by simpa using low)]
      simp [named]

/-- **An insertion of a record that is not on its way** does the same in the table without those that are. -/
theorem insert_thin (s : Sorted t) (own : F r.payload.val = false) (one : hpcc.live_int_insert t r = ok (b, t')) (two : hpcc.live_int_insert (thin F t) r = ok (b', u)) :
    b = b' ∧ u = thin F t' ∧ Sorted t' := by
  have one := insert_run s one
  have two := insert_run s.thin two
  have inside : ∀ e : hpcc.HpccPacketInt, e.payload = r.payload → (e ∈ (thin F t).val ↔ e ∈ t.val) := fun e eq => by
    simp [thin_val, eq, own]
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at one two
  · obtain ⟨rfl, _⟩ := one; exact ⟨rfl, two.1, s⟩
  · obtain ⟨_, e, mem, eq⟩ := one; exact absurd (congrArg UScalar.val eq) (two.1 e ((inside e eq).mpr mem))
  · obtain ⟨_, e, mem, eq⟩ := two; exact absurd (congrArg UScalar.val eq) (one.1 e ((inside e eq).mp mem))
  · refine ⟨rfl, alloc.vec.Vec.ext _ _ ?_, one.2.1⟩
    rw [two.2.2.1]
    simp only [thin_val, one.2.2.1, List.filter_append, List.filter_cons, own, Bool.not_false, ite_true, List.filter_filter, Bool.and_comm]

/-- **An insertion of a record that goes on its way** changes nothing in the table without those that are. -/
theorem insert_away {F' : Nat → Bool} (s : Sorted t) (one : hpcc.live_int_insert t r = ok (true, t')) (more : ∀ p, F' p = (F p || decide (p = r.payload.val))) :
    thin F' t' = thin F t ∧ Sorted t' := by
  have one := insert_run s one
  simp only [ite_true] at one
  refine ⟨alloc.vec.Vec.ext _ _ ?_, one.2.1⟩
  obtain ⟨no, -, -, front, back, was, now⟩ := one
  have same' : ∀ e ∈ t.val, (!F' e.payload.val) = !F e.payload.val := fun e mem => by rw [more, decide_eq_false (no e mem), Bool.or_false]
  simp only [thin_val, now, was, List.filter_append, List.filter_cons, more r.payload.val, decide_true, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [List.filter_congr fun e mem => same' e (was ▸ List.mem_append_left _ mem), List.filter_congr fun e mem => same' e (was ▸ List.mem_append_right _ mem)]

/-- **A removal of a record that is not on its way** does the same in the table without those that are. -/
theorem remove_thin (s : Sorted t) (own : F p.val = false) {o o'} (one : hpcc.live_int_remove t p = ok (o, t')) (two : hpcc.live_int_remove (thin F t) p = ok (o', u)) :
    o = o' ∧ u = thin F t' ∧ Sorted t' := by
  obtain ⟨S, eq, is⟩ := remove_run s one
  obtain ⟨_, eq', is'⟩ := remove_run s.thin two
  refine ⟨?_, alloc.vec.Vec.ext _ _ ?_, S⟩
  · rw [is, is']
    simp only [thin_val, List.find?_filter]
    congr 1; funext e
    by_cases h : e.payload.val = p.val <;> simp [h, own]
  · rw [eq']; simp only [thin_val, eq, List.filter_filter, Bool.and_comm]

end LocalProof

attribute [irreducible] LocalProof.thin

/-! # The serial state without the telemetry records that are on their way -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

/-- Which records are on their way: at a host, and at a queue of a switch. -/
structure Way where
  host : Nat → Nat → Bool
  queue : Nat → Nat → Nat → Bool

@[reducible] def thinHpcc (F : Nat → Bool) (s : hpcc.HostHpccState) : hpcc.HostHpccState := { s with live_int := thin F s.live_int }
@[reducible] def thinExtra (F : Nat → Bool) (e : Option image.HostLinkExtra) : Option image.HostLinkExtra := match e with
  | none => none
  | some e => match e with
    | .Credit c => some (.Credit c)
    | .Hpcc s => some (.Hpcc (thinHpcc F s))
    | .CreditHpcc c s => some (.CreditHpcc c (thinHpcc F s))
@[reducible] def thinLink (F : Nat → Bool) (l : Option image.HostPfcState) : Option image.HostPfcState := match l with
  | none => none
  | some l => some { l with extra := thinExtra F l.extra }
@[reducible] def thinHost (F : Nat → Bool) (s : image.HostState) : image.HostState := { s with pfc := thinLink F s.pfc }

@[reducible] def thinInt (F : Nat → Bool) (s : hpcc.SwitchIntState) : hpcc.SwitchIntState := { s with live_int := thin F s.live_int }
@[reducible] def thinControl (F : Nat → Bool) (c : Option image.SwitchLinkControl) : Option image.SwitchLinkControl := match c with
  | none => none
  | some c => match c with
    | .Pfc p => some (.Pfc p)
    | .Credit c => some (.Credit c)
    | .Int s => some (.Int (thinInt F s))
    | .PfcInt s => some (.PfcInt { s with int := thinInt F s.int })
    | .CreditInt s => some (.CreditInt { s with int := thinInt F s.int })
@[reducible] def thinQueue (F : Nat → Bool) (q : image.SwitchQueueState) : image.SwitchQueueState := { q with pfc := thinControl F q.pfc }

/-- Each entry of a vector by its place. -/
def mapped {α : Type} (f : Nat → α → α) (v : alloc.vec.Vec α) : alloc.vec.Vec α := alloc.vec.Vec.from (v.val.mapIdx f) (by simpa using v.property)
theorem mapped_val {α : Type} {f : Nat → α → α} {v : alloc.vec.Vec α} : (mapped f v).val = v.val.mapIdx f := from_val
@[reducible] def thinSwitch (F : Nat → Nat → Bool) (s : image.SwitchState) : image.SwitchState := { s with queues := mapped (fun q => thinQueue (F q)) s.queues }

def thinStore (F : Nat → Nat → Bool) : scalar.HostStore → scalar.HostStore
  | .Empty => .Empty
  | .Local e => .Local { e with state := thinHost (F 0) e.state }
  | .Table t => .Table { t with states := mapped (fun i => thinHost (F i)) t.states }
  | .LocalSwift s => .LocalSwift { s with entry := { s.entry with state := thinHost (F 0) s.entry.state } }
  | .TableSwift s => .TableSwift { s with tables := { s.tables with states := mapped (fun i => thinHost (F i)) s.tables.states } }

/-- The telemetry of a host is in order. -/
def InOrder (s : image.HostState) : Prop := ∀ l, s.pfc = some l → (∀ c, l.extra = some (.Hpcc c) → Sorted c.live_int) ∧ ∀ d c, l.extra = some (.CreditHpcc d c) → Sorted c.live_int
/-- The telemetry of a queue is in order. -/
def Ordered' (q : image.SwitchQueueState) : Prop := ∀ s, (q.pfc = some (.Int s) ∨ (∃ p, q.pfc = some (.PfcInt ⟨p, s⟩)) ∨ ∃ c, q.pfc = some (.CreditInt ⟨c, s⟩)) → Sorted s.live_int

/-- **`k` is `g` without the records that are on their way.** -/
structure Ahead (W : Way) (g k : State) : Prop where
  eq : k = { g with hosts := thinStore W.host g.hosts, switch_states := mapped (fun i => thinSwitch (W.queue i)) g.switch_states }
  hosts : ∀ s ∈ HostArm.states g.hosts, InOrder s
  switches : ∀ s ∈ g.switch_states.val, ∀ q ∈ s.queues.val, Ordered' q

@[shape] theorem Ahead.shape {W : Way} {g k : State} (A : Ahead W g k) :
    k = { g with hosts := thinStore W.host g.hosts, switch_states := mapped (fun i => thinSwitch (W.queue i)) g.switch_states } := A.eq

/-! ## The store of the hosts -/

section store
variable {F : Nat → Nat → Bool} {hs : scalar.HostStore}

theorem states_thin : HostArm.states (thinStore F hs) = (HostArm.states hs).mapIdx fun i => thinHost (F i) := by
  cases hs <;> simp [thinStore, HostArm.states, mapped_val]
theorem indices_thin : HostArm.indices (thinStore F hs) = HostArm.indices hs := by cases hs <;> rfl
theorem tabled_thin : HostArm.tabled (thinStore F hs) = HostArm.tabled hs := by cases hs <;> rfl

theorem store_ext {a b : scalar.HostStore} (s : HostArm.states a = HostArm.states b) (i : HostArm.indices a = HostArm.indices b) (t : HostArm.tabled a = HostArm.tabled b) : a = b := by
  have ext {α : Type} {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w := alloc.vec.Vec.ext _ _ h
  cases a <;> cases b <;> simp [HostArm.states, HostArm.indices, HostArm.tabled, HostArm.swiftTables] at s i t ⊢
  · rename_i a b; cases a; cases b; simp_all
  · rename_i a b; cases a; cases b; cases ext s; cases ext i; rfl
  · rename_i a b; cases a with | mk e _ _ => cases b with | mk f _ _ => cases e; cases f; simp_all
  · rename_i a b; cases a with | mk e _ _ => cases b with | mk f _ _ => cases e; cases f; cases ext s; cases ext i; cases ext t.1; cases ext t.2; rfl

/-- The two stores lend the host at one slot. -/
structure Loan (F : Nat → Nat → Bool) (hs : scalar.HostStore) (i : Usize) (s : image.HostState) (j : stage_index.HostStageSlot) (b b' : Option Host → scalar.HostStore) : Prop where
  one : HostArm.Entered hs i s j b
  two : HostArm.Entered (thinStore F hs) i (thinHost (F i.val) s) j b'

inductive Loans (F : Nat → Nat → Bool) (hs : scalar.HostStore) (i : Usize) : Lent → Lent → Prop
  | bare {s : image.HostState} {j b b'} : Loan F hs i { s with pfc := none } j b b' → InOrder { s with pfc := none } → Loans F hs i (some ({ s with pfc := none }, j), b) (some ({ s with pfc := none }, j), b')
  | link {s : image.HostState} {l : image.HostPfcState} {j b b'} : Loan F hs i { s with pfc := some l } j b b' → InOrder { s with pfc := some l } →
      Loans F hs i (some ({ s with pfc := some l }, j), b) (some ({ s with pfc := some { l with extra := thinExtra (F i.val) l.extra } }, j), b')
  | left {b y} : Loans F hs i (none, b) y
  | right {b x} : Loans F hs i x (none, b)

theorem lend_agree {i : Usize} (O : ∀ s ∈ HostArm.states hs, InOrder s) : Agree (Loans F hs i) (scalar.HostStore.entry_mut hs i) (scalar.HostStore.entry_mut (thinStore F hs) i) := by
  rintro ⟨_ | ⟨s, j⟩, b⟩ ⟨_ | ⟨s', j'⟩, b'⟩ x y
  · exact .left
  · exact .left
  · exact .right
  · have E := HostArm.entered x
    have E' := HostArm.entered y
    have a := E'.state
    have c := E'.index
    rw [states_thin, List.getElem?_mapIdx, E.state] at a
    rw [indices_thin, E.index] at c
    cases a; cases c
    have O := O _ (List.mem_of_getElem? E.state)
    cases s with
    | mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 pfc f12 f13 f14 f15 f16 =>
    cases pfc with
    | none => exact .bare (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) ⟨E, E'⟩ O
    | some l => exact .link (s := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, none, f12, f13, f14, f15, f16⟩) (l := l) ⟨E, E'⟩ O

/-- What the thin store takes back is the thin store of what the other takes back, if only the records at this host changed. -/
theorem Loan.put {F' : Nat → Nat → Bool} {i s j b b' v j'} (L : Loan F hs i s j b b') (other : ∀ m, m ≠ i.val → F' m = F m) :
    b' (some (thinHost (F' i.val) v, j')) = thinStore F' (b (some (v, j'))) := by
  refine store_ext ?_ ?_ ?_
  · rw [L.two.stored, states_thin, states_thin, L.one.stored]
    apply List.ext_getElem?
    intro m
    simp only [List.getElem?_set, List.getElem?_mapIdx, List.length_mapIdx]
    by_cases h : i.val = m
    · subst h; simp
    · simp [h, other m (Ne.symm h)]
  · rw [L.two.indexed, indices_thin, indices_thin, L.one.indexed]
  · rw [L.two.formed, tabled_thin, tabled_thin, L.one.formed]

/-- A store without the records on their way does not see one more of them. -/
theorem store_away {F' : Nat → Nat → Bool} {i s j b v} (E : HostArm.Entered hs i s j b) (unseen : thinHost (F' i.val) v = thinHost (F i.val) s) (other : ∀ m, m ≠ i.val → F' m = F m) :
    thinStore F' (b (some (v, j))) = thinStore F hs := by
  refine store_ext ?_ ?_ ?_
  · rw [states_thin, states_thin, E.stored]
    apply List.ext_getElem?
    intro m
    simp only [List.getElem?_set, List.getElem?_mapIdx]
    by_cases h : i.val = m
    · subst h
      have := (List.getElem?_eq_some_iff.mp E.state).1
      simp only [this, ite_true, Option.map_some, E.state, unseen]
    · simp [h, other m (Ne.symm h)]
  · rw [indices_thin, indices_thin, E.indexed]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
    rw [← eq]; exact List.set_getElem_self fits
  · rw [tabled_thin, tabled_thin, E.formed]

/-- The same for a table. -/
theorem mapped_away {α : Type} {f f' : Nat → α → α} {v : alloc.vec.Vec α} {i : Nat} {a b : α} {w : alloc.vec.Vec α} (at' : v.val[i]? = some a) (put : w.val = v.val.set i b)
    (unseen : f' i b = f i a) (other : ∀ m, m ≠ i → f' m = f m) : mapped f' w = mapped f v := by
  refine alloc.vec.Vec.ext _ _ ?_
  rw [mapped_val, mapped_val, put]
  apply List.ext_getElem?
  intro m
  simp only [List.getElem?_set, List.getElem?_mapIdx]
  by_cases h : i = m
  · subst h
    have := (List.getElem?_eq_some_iff.mp at').1
    simp only [this, ite_true, Option.map_some, at', unseen]
  · simp [h, other m (Ne.symm h)]

end store

/-! ## What the handlers read of a host -/

section parts
variable {F : Nat → Bool} {e : Option image.HostLinkExtra}

@[agree] theorem paused_thin {H : Bool} {p} : Agree Eq (image.HostPfcState.paused_in H p e) (image.HostPfcState.paused_in H p (thinExtra F e)) := by
  have : image.HostPfcState.paused_in H p (thinExtra F e) = image.HostPfcState.paused_in H p e := by rcases e with _ | _ | _ | _ <;> rfl
  rw [this]; exact fun _ _ x y => same (x.symm.trans y)

/-- The rest of the link that is no credit is in order. -/
def Straight (e : Option image.HostLinkExtra) : Prop := (∀ c, e = some (.Hpcc c) → Sorted c.live_int) ∧ ∀ d c, e = some (.CreditHpcc d c) → Sorted c.live_int

/-- Both hosts take back the credit state in the same way. -/
structure Credited (F : Nat → Bool) (e : Option image.HostLinkExtra) (b b' : Option image.CreditEgressState → Option image.HostLinkExtra) : Prop where
  back : ∀ c, b' c = thinExtra F (b c)
  calm : ∀ c, Straight e → Straight (b c)

@[agree] theorem credit_thin {H : Bool} : Agree (fun x y => x.1 = y.1 ∧ Credited F e x.2 y.2)
    (image.HostPfcState.credit_in_mut H e) (image.HostPfcState.credit_in_mut H (thinExtra F e)) := by
  intro _ _ x y
  rcases e with _ | _ | _ | _ <;> simp only [image.HostPfcState.credit_in_mut] at x y
  · cases same x; cases same y; exact ⟨rfl, ⟨fun _ => rfl, fun _ => id⟩⟩
  · cases same x; cases same y; exact ⟨rfl, ⟨fun _ => rfl, fun _ _ => ⟨nofun, nofun⟩⟩⟩
  · cases same x; cases same y; exact ⟨rfl, ⟨fun _ => rfl, fun _ => id⟩⟩
  · split at x <;> cases same x <;> simp only [*, ite_true, ite_false, Bool.false_eq_true] at y <;> cases same y
    · exact ⟨rfl, ⟨fun _ => rfl, fun _ S => ⟨nofun, fun _ _ h => by cases h; exact S.2 _ _ rfl⟩⟩⟩
    · exact ⟨rfl, ⟨fun _ => rfl, fun _ => id⟩⟩

end parts

/-! ## The telemetry of a host -/

section purse
variable {F : Nat → Bool} {s : image.HostState}

abbrev Lent' := Option hpcc.HostHpccState × (Option hpcc.HostHpccState → image.HostState)

/-- Both hosts lend their telemetry, or neither has any. -/
inductive Purse (F : Nat → Bool) (s : image.HostState) : Lent' → Lent' → Prop
  | some {u b b'} : Sorted u.live_int → (∀ l h t, Sorted t → InOrder (b (some ⟨l, h, t⟩))) →
      (∀ F' l h t, b' (some ⟨l, h, thin F' t⟩) = thinHost F' (b (some ⟨l, h, t⟩))) →
      (∀ F' t, thin F' t = thin F u.live_int → thinHost F' (b (some ⟨u.link_pfc, u.histories, t⟩)) = thinHost F s) → Purse F s (some u, b) (some (thinHpcc F u), b')
  | none {b b'} : InOrder (b none) → b' none = thinHost F (b none) → Purse F s (none, b) (none, b')

theorem purse_run {z} (S : InOrder s) (x : image.HostState.hpcc_state_mut s = ok z) : ∃ y, image.HostState.hpcc_state_mut (thinHost F s) = ok y ∧ Purse F s z y := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | u | ⟨c, u⟩)⟩ <;> simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at x ⊢ <;> cases same x
  · exact ⟨_, rfl, .none S rfl⟩
  · exact ⟨_, rfl, .none S rfl⟩
  · exact ⟨_, rfl, .none S rfl⟩
  · refine ⟨_, rfl, .some ((S _ rfl).1 _ rfl) (fun _ _ t S l h => ?_) (fun _ _ _ _ => rfl) fun F' t eq => ?_⟩
    · cases h; exact ⟨fun _ h => by cases h; exact S, nofun⟩
    · simp only [thinHost, thinLink, thinExtra, thinHpcc, eq]
  · refine ⟨_, rfl, .some ((S _ rfl).2 _ _ rfl) (fun _ _ t S l h => ?_) (fun _ _ _ _ => rfl) fun F' t eq => ?_⟩
    · cases h; exact ⟨nofun, fun _ _ h => by cases h; exact S⟩
    · simp only [thinHost, thinLink, thinExtra, thinHpcc, eq]

@[agree] theorem purse_agree (S : InOrder s) : Agree (Purse F s) (image.HostState.hpcc_state_mut s) (image.HostState.hpcc_state_mut (thinHost F s)) := fun _ _ x y => by
  obtain ⟨_, ran, P⟩ := purse_run (F := F) S x
  cases same (ran.symm.trans y); exact P

end purse

/-- What a queue lends, and what it is with a new table. -/
theorem queue_lent {q : image.SwitchQueueState} {u : hpcc.SwitchIntState} {b} (run : image.SwitchQueueState.int_state_mut q = ok (some u, b)) (O : Ordered' q) :
    Sorted u.live_int ∧ (∀ v, Sorted v → Ordered' (b (some { u with live_int := v }))) ∧
      ∀ {F : Nat → Bool} F' v, thin F' v = thin F u.live_int → thinQueue F' (b (some { u with live_int := v })) = thinQueue F q := by
  cases q with
  | mk egress scheduler capacity mark control waiting serving wake =>
  rcases control with _ | (_ | _ | u | ⟨c, u⟩ | ⟨c, u⟩) <;> simp only [image.SwitchQueueState.int_state_mut] at run <;> first | (cases (Prod.mk.inj (same run)).1; done) | cases same run
  · refine ⟨O _ (.inl rfl), fun v S s h => ?_, fun F' v eq => by simp only [thinQueue, thinControl, thinInt, eq]⟩
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact S
  · refine ⟨O _ (.inr (.inl ⟨_, rfl⟩)), fun v S s h => ?_, fun F' v eq => by simp only [thinQueue, thinControl, thinInt, eq]⟩
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact S
  · refine ⟨O _ (.inr (.inr ⟨_, rfl⟩)), fun v S s h => ?_, fun F' v eq => by simp only [thinQueue, thinControl, thinInt, eq]⟩
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact S

/-! ## Writes -/

variable {W W' : Way} {g k : State} {n : Node}

/-- Both engines store the same host, one of them without the records on their way. -/
@[write] theorem Ahead.host {i : Usize} {s v v' j j' b b' r} (A : Ahead W g k) (L : Loan W.host g.hosts i s j b b') (alike : v' = thinHost (W.host i.val) v) (S : InOrder v) :
    Ahead W { g with hosts := b (some (v, j')), mechanism_transitions := r } { k with hosts := b' (some (v', j')), mechanism_transitions := r } where
  eq := by
    subst alike
    rw [L.put fun _ _ => rfl]
    exact congrArg (fun x : State => { x with hosts := thinStore W.host (b (some (v, j'))), mechanism_transitions := r }) A.eq
  hosts u mem := by
    rw [L.one.stored] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    exacts [A.hosts u mem, S]
  switches := A.switches

@[agree] theorem loan_agree {i : Usize} (A : Ahead W g k) : Agree (Loans W.host g.hosts i) (scalar.HostStore.entry_mut g.hosts i) (scalar.HostStore.entry_mut (thinStore W.host g.hosts) i) :=
  lend_agree A.hosts

/-- Both engines change the rest of the state in the same way. -/
@[write] theorem Ahead.rest {g' k' : State} (A : Ahead W g k) (h : g'.hosts = g.hosts) (s : g'.switch_states = g.switch_states)
    (eq : k' = { g' with hosts := thinStore W.host g.hosts, switch_states := mapped (fun i => thinSwitch (W.queue i)) g.switch_states }) : Ahead W g' k' :=
  ⟨by rw [eq, h, s], h ▸ A.hosts, s ▸ A.switches⟩

/-- One more record is on its way: of the packet `p`, to the LP `t`. -/
structure Posts (W W' : Way) (t : Node) (p : Nat) : Prop where
  host : ∀ i q, W'.host i q = (W.host i q || (hosts t && decide (i = (home t).val) && decide (q = p)))
  queue : ∃ c, ∀ i d q, W'.queue i d q = (W.queue i d q || (!hosts t && decide (i = (home t).val) && decide (d = c) && decide (q = p)))

/-- **The serial engine installs a record at once, and a worker does not.** The record is on its way then. -/
theorem install_ahead {t : Node} {packet : Packet} {rec : hpcc.HpccPacketInt} {g' : State} (A : Ahead W g k) (whole : g.local_node = none)
    (run : scalar.TransitionState.install_hpcc_int_at g t packet rec = ok (.Ok (), g')) :
    ∃ W', Posts W W' t rec.payload.val ∧ Ahead W' g' k ∧ g'.local_node = none ∧ g'.image = g.image := by
  unfold scalar.TransitionState.install_hpcc_int_at at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
  cases same place
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  cases kind : t.kind with
  | Host =>
    rw [kind] at run; dsimp only at run
    obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; simp at run
    | some pair =>
    obtain ⟨s, i⟩ := pair
    have E := HostArm.entered enter
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    cases o with
    | none => simp at run
    | some state =>
    obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    cases same run
    have mem := List.mem_of_getElem? E.state
    let W' : Way := ⟨fun i q => W.host i q || (hosts t && decide (i = (home t).val) && decide (q = rec.payload.val)), W.queue⟩
    obtain ⟨_, _, P⟩ := purse_run (F := W.host (home t).val) (A.hosts s mem) lend
    cases P with
    | some sorted ordered _ away =>
    obtain ⟨gone, S⟩ := insert_away (F := W.host (home t).val) (F' := W'.host (home t).val) sorted insert fun p => by simp [W', hosts, kind]
    refine ⟨W', ⟨fun _ _ => rfl, 0, fun _ _ _ => by simp [W', hosts, kind]⟩, ⟨?_, ?_, A.switches⟩, whole, rfl⟩
    · have back' := store_away (F := W.host) (F' := W'.host) E (away (W'.host (home t).val) v gone) fun m ne => by
        funext q; simp only [W', decide_eq_false (show m ≠ (home t).val from ne), Bool.and_false, Bool.false_and, Bool.or_false]
      exact A.eq.trans (congrArg (fun h : scalar.HostStore => { g with hosts := h, switch_states := mapped (fun i => thinSwitch (W.queue i)) g.switch_states }) back'.symm)
    · intro u mem'
      rw [E.stored] at mem'
      rcases List.mem_or_eq_of_mem_set mem' with mem' | rfl
      exacts [A.hosts u mem', ordered _ _ _ S]
  | Switch =>
    rw [kind] at run; dsimp only at run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok link =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    dsimp only at run
    obtain ⟨⟨s, back⟩, enter, run⟩ := bound run
    obtain ⟨here, wrote⟩ := mut_get enter
    obtain ⟨c, _, run⟩ := bound run
    split at run
    · simp at run
    obtain ⟨⟨q, putQ⟩, enterQ, run⟩ := bound run
    obtain ⟨hereQ, wroteQ⟩ := mut_get enterQ
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    cases o with
    | none => simp at run
    | some state =>
    obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    cases same run
    have mem := List.mem_of_getElem? here
    have memQ := List.mem_of_getElem? hereQ
    let W' : Way := ⟨W.host, fun i d q => W.queue i d q || (!hosts t && decide (i = (home t).val) && decide (d = c.val) && decide (q = rec.payload.val))⟩
    obtain ⟨sorted, ordered, away⟩ := queue_lent lend (A.switches s mem q memQ)
    obtain ⟨gone, S⟩ := insert_away (F := W.queue (home t).val c.val) (F' := W'.queue (home t).val c.val) sorted insert fun p => by simp [W', hosts, kind]
    refine ⟨W', ⟨fun _ _ => by simp [W', hosts, kind], c.val, fun _ _ _ => rfl⟩, ⟨?_, A.hosts, ?_⟩, whole, rfl⟩
    · have inner := mapped_away (f := fun d => thinQueue (W.queue (home t).val d)) (f' := fun d => thinQueue (W'.queue (home t).val d)) hereQ (wroteQ _) (away _ _ gone) fun m ne => by
        have : W'.queue (home t).val m = W.queue (home t).val m := by
          funext q; simp only [W', decide_eq_false ne, Bool.and_false, Bool.false_and, Bool.or_false]
        rw [this]
      have outer := mapped_away (f := fun i => thinSwitch (W.queue i)) (f' := fun i => thinSwitch (W'.queue i)) here (wrote _)
        (show thinSwitch (W'.queue (home t).val) { s with queues := putQ (put (some { state with live_int := v })) } = thinSwitch (W.queue (home t).val) s by
          simp only [thinSwitch, inner]) fun m ne => by
        have : W'.queue m = W.queue m := by
          funext d q; simp only [W', decide_eq_false (show m ≠ (home t).val from ne), Bool.and_false, Bool.false_and, Bool.or_false]
        rw [this]
      exact A.eq.trans (congrArg (fun h : alloc.vec.Vec image.SwitchState => { g with hosts := thinStore W.host g.hosts, switch_states := h }) outer.symm)
    · intro u mem'
      rw [wrote] at mem'
      rcases List.mem_or_eq_of_mem_set mem' with mem' | rfl
      · exact A.switches u mem'
      · intro x mem'
        rw [wroteQ] at mem'
        rcases List.mem_or_eq_of_mem_set mem' with mem' | rfl
        exacts [A.switches s mem x mem', ordered _ S]

/-! ## The records that leave a host -/

@[agree] theorem remove_agree {F : Nat → Bool} {t : Telemetry} {p : event.PayloadId} (S : Sorted t) (own : F p.val = false) :
    Agree (fun x y => x.1 = y.1 ∧ y.2 = thin F x.2 ∧ Sorted x.2) (hpcc.live_int_remove t p) (hpcc.live_int_remove (thin F t) p) := fun _ _ x y =>
  remove_thin S own x y

@[agree] theorem slot_ahead (A : Ahead W g k) (whole : g.local_node = none) : Agree (Both fun a b => a = home n ∧ b = home n)
    (scalar.TransitionState.local_state_slot g n) (scalar.TransitionState.local_state_slot k n) := fun a b x y => by
  have same' : k.local_node = none := by rw [A.eq]; exact whole
  simp only [scalar.TransitionState.local_state_slot, whole, same', scalar.state_slot, lift, bind_ok] at x y
  cases same x; cases same y
  intro _ _ i j; cases i; cases j; exact ⟨rfl, rfl⟩

@[agree] theorem take_ahead {p : event.PayloadId} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val p.val = false) :
    Agree (Step fun a b x y => a = b ∧ Ahead W x y ∧ x.local_node = none ∧ x.image = net) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int k n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk
  rename_i ord _ _ _ _ S; exact ord _ _ _ S

/-- What a call puts into the outbox: nothing, or the record of one packet, which is on its way to its target then. -/
inductive Mails (net : image.SimulationImage) (W W' : Way) : List scalar.hpcc.OutboundHpccInt → Prop
  | none : W' = W → Mails net W W' []
  | one {r t} : t ∈ net.nodes.val → t.id = r.target → Posts W W' t r.record.payload.val → Mails net W W' [r]

/-- What a call does to the outbox `out` and to the set of the records on their way. -/
structure Outgoing (net : image.SimulationImage) (W W' : Way) (out out' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt) : Prop where
  mails : ∃ mail, Mails net W W' mail ∧ out'.val = out.val ++ mail

/-- What a call of the serial engine and the same call that fills an outbox leave. -/
@[reducible] def Mailed (net : image.SimulationImage) (W : Way) (out : alloc.vec.Vec scalar.hpcc.OutboundHpccInt) (x y : State × Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) : Prop :=
  ∃ g' k' W' out', x = (g', .none) ∧ y = (k', some out') ∧ Ahead W' g' k' ∧ g'.local_node = .none ∧ g'.image = net ∧ Outgoing net W W' out out'

@[agree] theorem deliver_ahead {t : event.NodeId} {packet rec out net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Agree (Step fun _ _ x y => Mailed net W out x y)
      (scalar.TransitionState.deliver_hpcc_int g t packet rec none) (scalar.TransitionState.deliver_hpcc_int k t packet rec (some out)) := by
  subst same'
  rintro ⟨r, x, o⟩ ⟨r', y, o'⟩ x y _ _ rfl rfl
  unfold scalar.TransitionState.deliver_hpcc_int at x y
  dsimp only at x y
  obtain ⟨out', push, y⟩ := bound y
  cases same y
  obtain ⟨r, look, x⟩ := bound x
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at x
  | Ok d =>
  obtain ⟨cf, again, x⟩ := bound x
  cases same again
  obtain ⟨⟨r, z⟩, install, x⟩ := bound x
  cases same x
  obtain ⟨W', posts, A', whole', net⟩ := install_ahead A whole install
  obtain ⟨mem, named⟩ := DispatchProof.node_lookup (nodes := alloc.vec.Vec.deref g.image.nodes) look
  have mem : d ∈ g.image.nodes.val := by simpa [alloc.vec.Vec.deref, Slice.from_val] using mem
  exact ⟨_, _, W', _, rfl, rfl, A', whole', net, _, .one mem named posts, DispatchProof.Route.pushed push⟩

theorem send_ahead {S : core.result.Result event.NodeId scalar.ExecutionError} {packet out net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = false) :
    Agree (Step fun _ _ x y => Mailed net W out x y)
      (scalar.host.TransitionState.send_host_int true g n S packet none) (scalar.host.TransitionState.send_host_int true k n S packet (some out)) := by
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int
  have stays : Outgoing net W W out out := ⟨[], .none rfl, by simp⟩
  walk

/-! ## The start of a transmission at a host -/

/-- The host serves a packet that waits there. -/
theorem took {F : core.ops.function.Fn (packet_store.PacketStore scalar.ResidentPacket) event.PayloadId (core.result.Result Packet scalar.ExecutionError)}
    {C : Type} {G : core.ops.function.Fn C (event.FlowId × image.PacketKind) Fetch} {c : C} {q : Library.Ids} {at' link busy pending sets credit t r q' busy' pending' credit'}
    (run : scalar.pfc.host.ready Library.queueOps alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers F G at' link q busy pending sets credit t c =
      ok (.Ok r, q', busy', pending', credit')) : Picks r (· ∈ q.contents) := by
  have ⟨_, _, _, P⟩ := host_ready_agree (F := F) (G := G) (t := t) (t' := t) (fun _ _ => fun _ _ x y _ _ i j => by cases same (x.symm.trans y); cases i; cases j; rfl) _ _ run run _ _ rfl rfl
  exact fun e p h => (P e p h).2.1

@[agree] theorem service_ahead (A : Ahead W g k) (whole : g.local_node = none) (own : ∀ s i, seats g.hosts (home n).val = some (s, i) → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = false) :
    Agree (Step fun a b x y => a = b ∧ Ahead W x y ∧ x.local_node = none ∧ x.image = g.image ∧ x.packets = g.packets ∧ Picks a (W.host (home n).val ·.val = false))
      (scalar.host.TransitionState.host_service true g n (home n)) (scalar.host.TransitionState.host_service true k n (home n)) := by
  unfold scalar.host.TransitionState.host_service
  walk
  · exact nofun
  · exact fun e p h => own _ _ (seat_entered (‹Loan _ _ _ _ _ _ _›).one) p (took ‹_› e p h)
  · rename_i C _ _ _ _ _ _
    have back := C.back
    dsimp only at back
    rw [back]
  · exact fun l h => by cases h; exact (‹Credited _ _ _ _›).calm _ (‹InOrder _› _ rfl)
  · exact fun e p h => own _ _ (seat_entered (‹Loan _ _ _ _ _ _ _›).one) p (took ‹_› e p h)

/-- The next LP of a packet does not depend on the hosts and the switches. -/
theorem target_ahead {S : Bool} {packet : Packet} {link : event.LinkId} (A : Ahead W g k) :
    Agree Eq (scalar.TransitionState.packet_remote_target_for_mode S g packet link) (scalar.TransitionState.packet_remote_target_for_mode S k packet link) := by
  rw [A.eq]; exact fun _ _ x y => same (x.symm.trans y)

/-- The packet whose transmission starts is the one that the call names. -/
theorem started_id {ps ps' : Packets} {at' : event.NodeId} {p : event.PayloadId} {d : Packet} (inv : StoreProof.StoreInv StoreProof.payloadOf ps)
    (run : scalar.residency.start StoreProof.shippedStore ps at' p = ok (.Ok d, ps')) : d.id = p := by
  obtain ⟨_, _, rfl, one⟩ := stepped (StoreProof.shipped_start _ inv at' p) run
  obtain ⟨e, here, rfl, _⟩ := started one
  unfold StoreProof.specOf at here
  obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
  exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ inv _ r i)

/-- **The start of a transmission at a host, on two serial states**: the state `g`, and `k`, which is `g` without the records that are on their way.
    The call on `g` installs the record of the packet at the next LP. The call on `k` puts it into the outbox. Everything else is the same, and `k'` is again
    `g'` without the records on their way, to which that record belongs now. -/
theorem tx_ready_ahead {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event} {out} (A : Ahead W g k) (whole : g.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ s i, seats g.hosts (home n).val = some (s, i) → ∀ p ∈ s.queue.contents, W.host (home n).val p.val = false) :
    Agree (Step fun _ _ x y => x.2.1 = y.2.1 ∧ Mailed g.image W out (x.1, x.2.2) (y.1, y.2.2))
      (scalar.host.TransitionState.host_tx_ready true S g n parent children none) (scalar.host.TransitionState.host_tx_ready true S k n parent children (some out)) := by
  unfold scalar.host.TransitionState.host_tx_ready scalar.TransitionState.start_transmission
  have stays : Outgoing g.image W W out out := ⟨[], .none rfl, by simp⟩
  have target := fun (g k : State) packet link (A : Ahead W g k) => target_ahead (S := S) (packet := packet) (link := link) A
  have send := fun (g k : State) S packet out net (A : Ahead W g k) whole same' own => send_ahead (n := n) (S := S) (packet := packet) (out := out) (net := net) A whole same' own
  walk
  · exact fun l h => ‹InOrder _› l h
  · exact fun l h => ‹InOrder _› l h
  · have : _ = g.packets := ‹_›
    rw [started_id (this ▸ store) (by assumption)]
    exact ‹Picks _ _› _ _ rfl
  · exact own _ _ ‹_› _ ‹_›

/-! ## The same call on the state of the worker, with an outbox on both sides -/

section worker
variable {A : Owned} {o : State × State} {l : State}

/-- Two outboxes got the same record for the same target, or nothing. The packet that comes with it may differ in its congestion bit. -/
inductive Boxed (out out' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt) : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt) → Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt) → Prop
  | none : Boxed out out' (some out) (some out')
  | one {t a b r v w} : Near a b → v.val = out.val ++ [⟨t, a, r⟩] → w.val = out'.val ++ [⟨t, b, r⟩] → Boxed out out' (some v) (some w)

@[agree] theorem box_agree {out out' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt} {t a b r} (near : Near a b) :
    Agree (fun v w => v.val = out.val ++ [⟨t, a, r⟩] ∧ w.val = out'.val ++ [⟨t, b, r⟩])
      (alloc.vec.Vec.push out (⟨t, a, r⟩ : scalar.hpcc.OutboundHpccInt)) (alloc.vec.Vec.push out' (⟨t, b, r⟩ : scalar.hpcc.OutboundHpccInt)) :=
  fun _ _ x y => ⟨DispatchProof.Route.pushed x, DispatchProof.Route.pushed y⟩

theorem purse_queue {s : image.HostState} {u b} (run : image.HostState.hpcc_state_mut s = ok (u, b)) :
    ∀ v, (b v).queue = s.queue := by
  cases s with
  | mk link waiting serving wake f1 f2 f3 f4 f5 f6 f7 pfc f8 f9 f10 f11 f12 =>
  rcases pfc with _ | ⟨a, b, _ | (_ | _ | _)⟩ <;> simp only [image.HostState.hpcc_state_mut, image.HostPfcState.hpcc_state_mut, bind_ok] at run <;> cases same run <;> exact fun _ => rfl

@[agree] theorem take_agree {p : event.PayloadId} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y) (scalar.host.TransitionState.take_host_int g n p) (scalar.host.TransitionState.take_host_int l n p) := by
  unfold scalar.host.TransitionState.take_host_int
  walk <;> exact .inl ((purse_queue ‹_› _) ▸ ‹_›)

@[agree] theorem send_agree {S : core.result.Result event.NodeId scalar.ExecutionError} {a b : Packet} {out out'} (T : Twin n A o g l) (near : Near a b) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ Boxed out out' x.2 y.2)
      (scalar.host.TransitionState.send_host_int true g n S a (some out)) (scalar.host.TransitionState.send_host_int true l n S b (some out')) := by
  have near' := near
  obtain ⟨e, rfl, _⟩ := near
  unfold scalar.host.TransitionState.send_host_int scalar.host.TransitionState.transfer_host_hpcc_int scalar.TransitionState.deliver_hpcc_int
  walk

@[agree] theorem service_agree {H : Bool} (T : Twin n A o g l) (once : (waiting l).Nodup) (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (own : ∀ p, ¬A p) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ Picks a (·.val ∉ waiting y) ∧ Picks a (Read n A o ·.val))
      (scalar.host.TransitionState.host_service H g n (home n)) (scalar.host.TransitionState.host_service H l n 0#usize) := by
  unfold scalar.host.TransitionState.host_service
  walk
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1
  · exact .inl (‹Within _ _› _ ‹_›)
  · exact fun _ _ h => served_out once ‹_› (‹Picks _ _› _ _ h) rfl
  · exact fun _ _ h => waited T first own ‹_› (‹Picks _ (Took _ · _)› _ _ h).2.1

theorem tx_ready_boxed {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event} {out out'} (T : Twin n A o g l) (host : n.kind = .Host) (own : ∀ p, ¬A p) (once : (waiting l).Nodup)
    (first : l.hosts = o.2.hosts ∧ l.packets = o.2.packets) (ready : Ready n A o) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ x.2.1 = y.2.1 ∧ Boxed out out' x.2.2 y.2.2)
      (scalar.host.TransitionState.host_tx_ready true S g n parent children (some out)) (scalar.host.TransitionState.host_tx_ready true S l n parent children (some out')) := by
  unfold scalar.host.TransitionState.host_tx_ready scalar.TransitionState.start_transmission
  have := fun (g l : State) at' p ps ps' (T : Twin n A o g l) h h' out => begins_agree (at' := at') (p := p) (ps := ps) (ps' := ps') T h h' out (fun mem => absurd mem (T.free host _))
  walk
  · exact ‹Picks _ (Read _ _ _ ·.val)› _ _ rfl
  · exact ‹Picks _ (·.val ∉ _)› _ _ rfl

end worker

end LocalProof
