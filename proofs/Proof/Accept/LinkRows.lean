import Proof.Accept.Readers
import Proof.Dispatch.OnSpec.SelectiveSound
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Pfc.Inventory

/-! # The queue pairs that wait for the link of their host

The validator computes for each class the pairs that wait and that the link stops (`parked::expected`), and compares them with the
sets of the host (`parked::agrees`). It also refuses a pair that waits although the link does not stop it (`schedule`, `parked::stuck`). Together
these checks say that the sets hold exactly the pairs that wait (`LinkSound` and `Recovery.waits`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image)
open HostArm hiding waits
open OnSpec
open Completion (bound same)
open PfcControl.Host (activeAt)
open validate.parked

/-- `flow(image, id).map(|flow| flow.priority)`. -/
def classOf (im : Image) (id : event.FlowId) : Option U8 := (flowOf im id).map (·.priority)

/-- The class as the index of its set. -/
abbrev room (cls : U8) : Usize := core.convert.num.FromUsizeU8.from cls

/-- `|| host_link_stops(..)`: the closure of the two `schedule` checks. -/
def stopping (l : image.HostPfcState) (cls : U8) (g : image.FlowGeneratorState) (record : Option roce_selective.RoceSelectiveSenderState) :
    core.ops.function.FnOnce Unit Unit Bool := ⟨fun _ _ => stops l (room cls) g record⟩

/-- **The check of one sender against the link of its host**, by its transport. `gated`: its stage has not started. -/
def Scheduled (l : image.HostPfcState) (cls : U8) (g : image.FlowGeneratorState) (record : Option roce_selective.RoceSelectiveSenderState)
    (gated : Bool) : Prop :=
  match g.kind, record with
  | .Roce r, none => ∃ ticks, validate.qp.schedule (stopping l cls g none) g r gated ticks () = ok (.Ok ())
  | .Roce r, some s => ∃ ticks, validate.selective.schedule (stopping l cls g (some s)) g r s gated ticks () = ok (.Ok ())
  | .Hpcc _, _ => gated = false → stuck l (room cls) g none = ok false
  | _, _ => True

/-- **What the validator checks of the link of each host.** `ascending` is a property of a `BTreeSet`. `vacant` is a check of
    `validate_hpcc_state`, `listed` one of `validate_pfc` and `validate_credit`, and `scheduled` one of `validate_generators`. -/
structure Parking (im : Image) : Prop where
  ascending : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → ∀ c ∈ l.paused_by_controller.val, SwitchArm.Ascending c
  vacant : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → validate.parked.vacant l = ok true
  listed : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l →
    image.HostPfcState.is_pfc l = ok true ∨ (∃ credit, image.HostPfcState.credit_state l = ok (some credit)) →
      ∃ found, expected (reads (classOf im)) l s.generators.deref s.stages.deref s.roce_selective () = ok found ∧ agrees l.pause_parked found = ok true
  scheduled : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → ∀ (i : Nat) g, s.generators.val[i]? = some g → ∀ cls, classOf im g.flow = some cls →
    ∀ record, scalar.selective.find_sender s.roce_selective g.flow = ok record → Scheduled l cls g record (!activeAt s.stages.deref i)

/-! ## The comparison of two lists of sets -/

theorem same_sets (a b : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) : validate.parked.same a b = ok (decide (a.entries = b.entries)) := by
  have loop : ∀ x y : List Usize, same_loop ⟨x⟩ ⟨y⟩ = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil =>
      intro y
      rw [same_loop]
      cases y <;> simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
    | cons p x ih =>
      intro y
      rw [same_loop]
      cases y with
      | nil => simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
      | cons q y =>
        by_cases equal : p = q <;> simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, equal, ih]
  unfold validate.parked.same
  simp [alloc.collections.btree.set.BTreeSet.iter, loop]

/-- **`agrees` compares all sets.** -/
theorem agrees_iff (a b : Rooms) : agrees a b = ok true ↔ a = b := by
  have loop : ∀ (n : Nat) {k : Usize}, 8 - k.val = n →
      (agrees_loop a b k = ok true ↔ ∀ c, k.val ≤ c → a.val[c]? = b.val[c]?) := by
    intro n
    induction n with
    | zero =>
      intro k left
      rw [agrees_loop, if_neg (by scalar_tac)]
      refine ⟨fun _ c le => ?_, fun _ => rfl⟩
      rw [List.getElem?_eq_none (by have := a.property; scalar_tac), List.getElem?_eq_none (by have := b.property; scalar_tac)]
    | succ n ih =>
      intro k left
      have low : k.val < 8 := by omega
      have one : k.val < a.val.length := by simpa using low
      have two : k.val < b.val.length := by simpa using low
      have readA : Array.index_usize a k = ok a.val[k.val] := by simp [Array.index_usize, List.getElem?_eq_getElem one]
      have readB : Array.index_usize b k = ok b.val[k.val] := by simp [Array.index_usize, List.getElem?_eq_getElem two]
      obtain ⟨j, step, at'⟩ := Protocols.success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have at' : j.val = k.val + 1 := by simpa using at'
      rw [agrees_loop, if_pos (by scalar_tac), readA, bind_ok, readB, bind_ok, same_sets, bind_ok]
      by_cases equal : a.val[k.val].entries = b.val[k.val].entries
      · simp only [equal, decide_true, ↓reduceIte, step, bind_ok, ih (show 8 - j.val = n by omega)]
        constructor
        · intro rest c le
          rcases Nat.eq_or_lt_of_le le with rfl | less
          · rw [List.getElem?_eq_getElem one, List.getElem?_eq_getElem two]
            congr 1
            revert equal
            cases a.val[k.val]; cases b.val[k.val]
            rintro rfl; rfl
          · exact rest c (by omega)
        · exact fun all c le => all c (by omega)
      · simp only [equal, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq, false_iff, not_forall]
        refine ⟨k.val, Nat.le_refl _, fun eq => equal ?_⟩
        rw [List.getElem?_eq_getElem one, List.getElem?_eq_getElem two] at eq
        rw [Option.some.inj eq]
  refine (loop _ rfl).trans ⟨fun all => Aeneas.Std.Array.ext _ _ (List.ext_getElem? fun c => all c (Nat.zero_le _)), fun eq c _ => by rw [eq]⟩

/-! ## The sets that the validator computes -/

/-- **`new` has the pairs of `old` and those of `P`.** -/
def Adds (old new : Rooms) (P : Nat → Nat → Prop) : Prop := Ordered8 old → Ordered8 new ∧
  ∀ (c : Nat) w', new.val[c]? = some w' → ∃ w, old.val[c]? = some w ∧ ∀ j, j ∈ members w' ↔ j ∈ members w ∨ P c j

theorem Adds.none {sets : Rooms} {P : Nat → Nat → Prop} (no : ∀ c j, ¬P c j) : Adds sets sets P :=
  fun old => ⟨old, fun _ w' at' => ⟨w', at', fun j => by simp [no]⟩⟩

theorem Adds.trans {a b c : Rooms} {P Q R : Nat → Nat → Prop} (first : Adds a b P) (second : Adds b c Q)
    (both : ∀ k j, R k j ↔ P k j ∨ Q k j) : Adds a c R := by
  intro old
  obtain ⟨old, one⟩ := first old
  obtain ⟨new, two⟩ := second old
  refine ⟨new, fun k w' at' => ?_⟩
  obtain ⟨w1, at1, mem1⟩ := two k w' at'
  obtain ⟨w, at0, mem0⟩ := one k w1 at1
  exact ⟨w, at0, fun j => by rw [mem1, mem0, both, or_assoc]⟩

section
variable {T : Type} (rd : core.ops.function.Fn T event.FlowId (Option U8)) (p : T) (l : image.HostPfcState)

/-- The pair waits, and the link stops its class `c`. -/
def Stops (g : image.FlowGeneratorState) (record : Option roce_selective.RoceSelectiveSenderState) (c : Nat) : Prop :=
  waits g record = ok true ∧ ∃ cls, rd.call p g.flow = ok (some cls) ∧ c = cls.val ∧ stops l (room cls) g record = ok true

/-- **The pair at the position `i` waits, and the link stops its class `c`.** -/
def Parks (records : Option roce_selective.HostSelectiveRoceState) (stages : Slice (Option image.CollectiveStage))
    (gens : List image.FlowGeneratorState) (c i : Nat) : Prop :=
  ∃ g, gens[i]? = some g ∧ activeAt stages i = true ∧ ∃ record, scalar.selective.find_sender records g.flow = ok record ∧ Stops rd p l g record c

variable {rd p l}

theorem visit_adds {g : image.FlowGeneratorState} {position : Usize} {record : Option roce_selective.RoceSelectiveSenderState}
    {credit : Option image.CreditEgressState} {sets sets' : Rooms} (link : image.HostPfcState.credit_state l = ok credit)
    (run : visit_parked rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd) ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit
      g position record credit p l sets = ok sets') : Adds sets sets' fun c j => j = position.val ∧ Stops rd p l g record c := by
  unfold visit_parked at run
  obtain ⟨w, waits', run⟩ := bound run
  cases w with
  | false => cases same run; exact .none fun c j ⟨_, on, _⟩ => by cases same (waits'.symm.trans on)
  | true =>
  obtain ⟨o, asks, run⟩ := bound run
  cases o with
  | none => cases same run; exact .none fun c j ⟨_, _, cls, on, _⟩ => by cases same (asks.symm.trans on)
  | some cls =>
  obtain ⟨k, cast, run⟩ := bound run
  cases same cast
  obtain ⟨stopped, gate, run⟩ := bound run
  have stop : stops l (room cls) g record = ok stopped := by
    unfold stops
    rw [link, bind_ok]
    cases credit <;> exact gate
  cases stopped with
  | false =>
    cases same run
    exact .none fun c j ⟨_, _, cls', on, _, off⟩ => by
      cases same (asks.symm.trans on)
      cases same (stop.symm.trans off)
  | true =>
    intro old
    obtain ⟨new, edit⟩ := OnSpec.stored (cls := cls) (position := position) (sets := sets) (sets' := sets')
      (by simpa only [lift, bind_ok, ↓reduceIte, ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit.visit] using run) old
    refine ⟨new, fun c w' at' => ?_⟩
    obtain ⟨w, at0, mem⟩ := edit c w' at'
    refine ⟨w, at0, fun j => ?_⟩
    rw [mem]
    have here : (j = position.val ∧ Stops rd p l g record c) ↔ c = cls.val ∧ j = position.val :=
      ⟨fun ⟨eq, _, cls', on, is, _⟩ => by cases same (asks.symm.trans on); exact ⟨is, eq⟩,
        fun ⟨is, eq⟩ => ⟨eq, waits', cls, asks, is, stop⟩⟩
    show _ ↔ _ ∨ (j = position.val ∧ Stops rd p l g record c)
    rw [here]
    split <;> simp [*]

theorem loop_adds {records : Option roce_selective.HostSelectiveRoceState} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {credit : Option image.CreditEgressState} (link : image.HostPfcState.credit_state l = ok credit)
    {out : Rooms} (sets : Rooms) (i : Usize)
    (run : inventory_loop rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd) ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit
      gens stages records credit p l sets i = ok out) : Adds sets out fun c j => i.val ≤ j ∧ Parks rd p l records stages gens.val c j := by
  rw [inventory_loop.eq_def] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  by_cases h : i.val < gens.val.length
  · have at_i : gens.index_usize i = ok gens.val[i.val] := by simp [Slice.index_usize, List.getElem?_eq_getElem h]
    obtain ⟨j, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (Nat.le_trans h gens.length_ineq))
    change j.val = i.val + 1 at eq
    have gate := PfcControl.Host.dormant_eq rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd)
      ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit stages i
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at gate
    simp only [h, ↓reduceIte, at_i, bind_ok, gate, add] at run
    obtain ⟨mid, one, run⟩ := bound run
    have rest := loop_adds link mid j run
    have first : Adds sets mid fun c n => n = i.val ∧ Parks rd p l records stages gens.val c i.val := by
      cases active : activeAt stages i.val with
      | false =>
        simp only [active, Bool.not_false, ↓reduceIte] at one
        cases same one
        exact .none fun c n ⟨_, _, _, on, _⟩ => by cases active.symm.trans on
      | true =>
        simp only [active, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at one
        obtain ⟨record, look, one⟩ := bound one
        refine (visit_adds link one).trans (Adds.none (P := fun _ _ => False) fun _ _ => id) fun c n => ?_
        refine ⟨fun ⟨eq, g, at', _, record', look', on⟩ => .inl ⟨eq, ?_⟩, fun on => ?_⟩
        · obtain rfl := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans at')
          cases same (look.symm.trans look')
          exact on
        · obtain ⟨eq, on⟩ := on.resolve_right id
          exact ⟨eq, _, List.getElem?_eq_getElem h, active, record, look, on⟩
    refine first.trans rest fun c n => ?_
    rw [eq]
    by_cases here : n = i.val
    · subst here; simp
    · simp only [here, false_and, false_or]; exact and_congr_left' (by omega)
  · simp only [h, ↓reduceIte] at run
    cases same run
    exact .none fun c n ⟨le, g, at', _⟩ => h (Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp at').1)
termination_by gens.val.length - i.val
decreasing_by omega

/-- **The computed sets hold exactly the pairs that wait and that the link stops**, in ascending order. -/
theorem expected_sound {records : Option roce_selective.HostSelectiveRoceState} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {out : Rooms} (run : expected rd l gens stages records p = ok out) :
    Ordered8 out ∧ ∀ (c : Nat) w, out.val[c]? = some w → ∀ j, j ∈ members w ↔ Parks rd p l records stages gens.val c j := by
  unfold expected at run
  obtain ⟨empty, new, run⟩ := bound run
  cases same new
  obtain ⟨credit, link, run⟩ := bound run
  obtain ⟨credit', copy, run⟩ := bound run
  obtain rfl : credit = credit' := by
    cases credit <;> simp_all [core.option.OptionShared0T.copied]
  obtain ⟨order, all⟩ := loop_adds link _ _ run (by simp [Ordered8, Array.make, members])
  refine ⟨order, fun c w at' j => ?_⟩
  obtain ⟨w0, at0, mem⟩ := all c w at'
  have none' : members w0 = [] := by
    have := List.mem_of_getElem? at0
    simp [Array.make] at this
    simp [this]
  rw [mem, none']
  simp

/-- The sets of a link that holds no pair. -/
def blank : Rooms := Array.make 8#usize [⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩]

theorem blank_get {c : Nat} (small : c < 8) : blank.val[c]? = some ⟨[]⟩ := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The validator computes empty sets** for a host in which each pair whose stage has started does not wait. -/
theorem quiet_expected {records : Option roce_selective.HostSelectiveRoceState} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {credit : Option image.CreditEgressState} (link : image.HostPfcState.credit_state l = ok credit)
    {out : Rooms} (is : out = blank) (each : ∀ (i : Nat) g, gens.val[i]? = some g → ∃ record, scalar.selective.find_sender records g.flow = ok record ∧
      (activeAt stages i = false ∨ waits g record = ok false)) : expected rd l gens stages records p = ok out := by
  subst is
  have loop : ∀ (n : Nat) (i : Usize), gens.val.length - i.val = n → inventory_loop rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd)
      ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit gens stages records credit p l blank i = ok blank := by
    intro n
    induction n with
    | zero =>
      intro i no
      rw [inventory_loop.eq_def]
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
      rw [ite_eq_right (by omega)]
    | succ n ih =>
      intro i more
      have h : i.val < gens.val.length := by omega
      have at_i : gens.index_usize i = ok gens.val[i.val] := by simp [Slice.index_usize, List.getElem?_eq_getElem h]
      obtain ⟨j, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (Nat.le_trans h gens.length_ineq))
      change j.val = i.val + 1 at eq
      have gate := PfcControl.Host.dormant_eq rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd)
        ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit stages i
      obtain ⟨record, look, rest⟩ := each i.val _ (List.getElem?_eq_getElem h)
      have one : (if (!activeAt stages i.val) = true then ok blank else do
          let record ← scalar.selective.find_sender records gens.val[i.val].flow
          visit_parked rd (expected.closure.Insts.CoreOpsFunctionFnTupleUsizeBool rd) ArrayBTreeSetUsizeGlobal8.Insts.Days_executorValidateParkedVisit
            gens.val[i.val] i record credit p l blank) = ok blank := by
        cases active : activeAt stages i.val with
        | false => rfl
        | true =>
          have calm := rest.resolve_left (by simp [active])
          simp [look, visit_parked, calm]
      rw [inventory_loop.eq_def]
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at gate ⊢
      simp only [h, ↓reduceIte, at_i, bind_ok, gate, add, one]
      exact ih j (by omega)
  unfold expected
  have copied : core.option.OptionShared0T.copied image.CreditEgressState.Insts.CoreMarkerCopy credit = ok credit := by
    cases credit <;> rfl
  simp only [show alloc.collections.btree.set.BTreeSetTGlobal.new Usize = ok ⟨[]⟩ from rfl, bind_ok, link, copied]
  exact loop _ 0#usize rfl

/-! ## A link that stops nothing -/

theorem vacant_loop_empty (k : Usize) (run : vacant_loop l k = ok true) :
    ∀ (c : Nat) w, k.val ≤ c → l.pause_parked.val[c]? = some w → w.entries = [] := by
  rw [vacant_loop.eq_def] at run
  obtain ⟨s, is, run⟩ := bound run
  cases same is
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  intro c w le at'
  have inside := (List.getElem?_eq_some_iff.mp at').1
  split at run
  · rename_i h
    obtain ⟨w0, at0, run⟩ := bound run
    obtain ⟨n, len, run⟩ := bound run
    split at run
    · cases same run
    rename_i zero
    obtain ⟨k', add, run⟩ := bound run
    have next : k'.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [add] at this
      simpa using this.2.1
    by_cases here : c = k.val
    · subst here
      have : w0 = w := by
        rw [Array.index_usize, Array.getElem?_Usize_eq, at'] at at0
        exact (same at0).symm
      subst this
      unfold alloc.collections.btree.set.BTreeSet.len at len
      split at len
      · rename_i small
        cases same len
        have : (BitVec.ofNat UScalarTy.Usize.numBits w0.entries.length).toNat = 0 := by
          have : (⟨BitVec.ofNat _ w0.entries.length⟩ : Usize).val = 0 := by simpa using zero
          exact this
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)] at this
        exact List.length_eq_zero_iff.mp this
      · simp at len
    · exact vacant_loop_empty k' run c w (by omega) at'
  · rename_i h
    simp at h inside
    omega
termination_by 8 - k.val
decreasing_by simp at *; omega

theorem vacant_empty (run : vacant l = ok true) : image.HostPfcState.is_pfc l = ok true ∨ (∃ credit, image.HostPfcState.credit_state l = ok (some credit)) ∨
    image.HostPfcState.is_pfc l = ok false ∧ image.HostPfcState.credit_state l = ok none ∧ ∀ w ∈ l.pause_parked.val, w.entries = [] := by
  unfold vacant at run
  obtain ⟨on, pfc, run⟩ := bound run
  cases on with
  | true => exact .inl pfc
  | false =>
  obtain ⟨credit, link, run⟩ := bound run
  cases credit with
  | some c => exact .inr (.inl ⟨c, link⟩)
  | none =>
    refine .inr (.inr ⟨pfc, link, fun w mem => ?_⟩)
    obtain ⟨c, at'⟩ := List.mem_iff_getElem?.mp mem
    exact vacant_loop_empty 0#usize (by simpa using run) c w (Nat.zero_le _) at'

end

/-! ## Each pair that waits is stopped -/

theorem stuck_stops {l : image.HostPfcState} {k : Usize} {g : image.FlowGeneratorState} {record : Option roce_selective.RoceSelectiveSenderState}
    (free : stuck l k g record = ok false) (waiting : waits g record = ok true) : stops l k g record = ok true := by
  unfold stuck at free
  rw [waiting] at free
  obtain ⟨b, stop, free⟩ := bound (show (do let b ← stops l k g record; ok (decide ¬b = true)) = ok false by simpa using free)
  cases b with
  | true => exact stop
  | false => cases same free

/-- **An HPCC sender waits for the link** exactly if `parked::waits` says so. -/
theorem waits_halted {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (kind : g.kind = .Hpcc q)
    (record : Option roce_selective.RoceSelectiveSenderState) : waits g record = ok true ↔ Halted g q := by
  simp only [waits, kind, UScalar.lt_equiv, PfcControl.Host.unstopped, Halted, HpccProof.senderOf, HpccProof.pacerOf, HpccProof.flowOf,
    HpccSpec.Sender.waits, Bool.and_eq_true]
  by_cases next : q.next_psn.val < q.pacer.total_bytes.val <;> by_cases una : q.snd_una.val < q.pacer.total_bytes.val <;>
    cases q.pacer_armed <;> cases q.window_parked <;> cases g.next_emission.status <;> simp [next, una, PfcControl.Grid.status]

theorem waits_stalled {g : image.FlowGeneratorState} {r : image.RoceGenerator} (kind : g.kind = .Roce r) :
    waits g none = ok true ↔ Stalled g r := by
  rw [PfcControl.Host.waits_bare kind]
  simp only [ok.injEq, decide_eq_true_eq, Stalled, PfcControl.HostRole.ParkedWork, PfcControl.Grid.senderState, PfcControl.Grid.senderConfig,
    PfcControl.Grid.pacerFor]
  cases r.pacer_armed <;> cases PfcControl.Grid.status g.next_emission.status <;> simp

theorem waits_held {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} (kind : g.kind = .Roce r)
    (inv : SelectiveProof.SenderInv g r s) : waits g (some s) = ok true ↔ SelectiveProof.Held g r s := by
  simp only [waits, kind, SelectiveProof.has_send_work_refines (ackSize := 0) inv, bind_ok, PfcControl.Host.unstopped, SelectiveProof.Held,
    SelectiveProof.waitsOn, Bool.and_eq_true, decide_eq_true_eq]
  cases work : SelectiveSpec.hasSendWork (SelectiveProof.selectiveConfig r s 0) (SelectiveProof.selectiveSenderState g r s) with
  | false => simp
  | true =>
    have more : s.exhausted = false := by
      simp only [SelectiveSpec.hasSendWork, SelectiveProof.selectiveSenderState, Bool.and_eq_true, Bool.not_eq_true'] at work
      exact work.1.1
    simp only [SelectiveProof.selectiveSenderState, SelectiveProof.selectivePacer, more]
    cases r.pacer_armed <;> cases r.window_parked <;> cases PfcControl.Grid.status g.next_emission.status <;> simp

/-- A pair that waits, without a tick or an end, is blocked. -/
private theorem blocked {g : image.FlowGeneratorState} (one : g.next_emission.status ≠ .Finished) (two : PfcControl.Grid.status g.next_emission.status ≠ .stopped)
    (three : g.next_emission.status ≠ .Scheduled) : g.next_emission.status = .Blocked := by
  cases is : g.next_emission.status <;> simp_all [PfcControl.Grid.status]

/-- **`qp::schedule` accepted a waiting pair**, so the link stops it. -/
theorem schedule_stops {F : Type} {f : core.ops.function.FnOnce F Unit Bool} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {ticks : Usize} {arg : F}
    (run : validate.qp.schedule f g r false ticks arg = ok (.Ok ())) (rest : g.next_emission.status ≠ .Finished) (stalled : Stalled g r) :
    f.call_once arg () = ok true := by
  obtain ⟨⟨parked, next, una⟩, window⟩ := stalled
  simp only [PfcControl.Grid.senderState, PfcControl.Grid.senderConfig, PfcControl.Grid.pacerFor] at parked next una
  have armed : r.pacer_armed = false := by
    by_contra on
    simp [Bool.eq_true_of_not_eq_false on] at parked
  have live : PfcControl.Grid.status g.next_emission.status ≠ .stopped := by intro stop; simp [armed, stop] at parked
  have wait : g.next_emission.status ≠ .Scheduled → g.next_emission.status = .Blocked := blocked rest live
  unfold validate.qp.schedule at run
  obtain ⟨grid, _, run⟩ := bound run
  simp only [armed, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, run⟩ := Start.passed run
  obtain ⟨due, is, run⟩ := bound run
  obtain ⟨no, run⟩ := Start.passed run
  have status := wait (by rintro at'; rw [at'] at is; cases same is; exact no rfl)
  simp only [window, status, UScalar.lt_equiv, next, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨on, blocks, run⟩ := bound (by simpa using run)
  cases on with
  | true => exact blocks
  | false => simp at run

/-- **`selective::schedule` accepted a waiting pair**, so the link stops it. -/
theorem selective_stops {F : Type} {f : core.ops.function.FnOnce F Unit Bool} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {ticks : Usize} {arg : F} (kind : g.kind = .Roce r)
    (run : validate.selective.schedule f g r s false ticks arg = ok (.Ok ())) (rest : g.next_emission.status ≠ .Finished)
    (waiting : waits g (some s) = ok true) : f.call_once arg () = ok true := by
  simp only [waits, kind] at waiting
  obtain ⟨work, more, waiting⟩ := bound (show (do
      let b ← roce_selective.has_send_work r s
      if b = true then if r.pacer_armed = true then ok false else if r.window_parked = true then ok false else
        core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus g.next_emission.status .Stopped
      else ok false) = ok true by simpa using waiting)
  cases work with
  | false => cases same waiting
  | true =>
  cases armed : r.pacer_armed with
  | true => simp [armed] at waiting
  | false =>
  cases window : r.window_parked with
  | true => simp [armed, window] at waiting
  | false =>
  simp only [armed, window, Bool.false_eq_true, ↓reduceIte, PfcControl.Host.unstopped, ok.injEq, decide_eq_true_eq] at waiting
  have wait := blocked rest waiting
  unfold validate.selective.schedule at run
  obtain ⟨grid, _, run⟩ := bound run
  simp only [armed, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, run⟩ := Start.passed run
  obtain ⟨due, is, run⟩ := bound run
  obtain ⟨no, run⟩ := Start.passed run
  have status := wait (by rintro at'; rw [at'] at is; cases same is; exact no rfl)
  cases ended : s.exhausted <;>
    simp [window, status, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, more, ended] at run <;>
    (obtain ⟨on, blocks, run⟩ := bound run
     cases on with
     | true => exact blocks
     | false => simp at run)

/-! ## The sets of the link -/

variable {im : Image}

/-- A flow without a record. -/
theorem bare_look {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} (bare : Bare sel flow) :
    scalar.selective.find_sender sel flow = ok none := by
  obtain ⟨o, look⟩ := record_search_ends sel flow
  obtain ⟨back, again⟩ := mut_found look
  obtain ⟨back', none'⟩ := bare
  have := same (none'.symm.trans again)
  simp only [Prod.mk.injEq] at this
  rw [look, this.1]

/-- A flow with a record. -/
theorem record_look {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s : roce_selective.RoceSelectiveSenderState}
    (is : recordFor sel flow = some s) : scalar.selective.find_sender sel flow = ok (some s) := by
  obtain ⟨o, look⟩ := record_search_ends sel flow
  obtain ⟨back, again⟩ := mut_found look
  cases o with
  | none => cases (recordFor_none again).symm.trans is
  | some s' => cases (recordFor_some again).symm.trans is; exact look

/-- The validator and the engine read the same class. -/
theorem class_read {id : event.FlowId} {cls : U8} (run : scalar.image_flow_priority im id = ok (.Ok cls)) : classOf im id = some cls := by
  unfold scalar.image_flow_priority at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok f =>
    have read : flowOf im id = some f := by unfold flowOf; rw [look]; rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    simp [classOf, read]

/-- **The sets of a link hold exactly the pairs that wait and that the link stops**, also those of a link that stops nothing. -/
theorem Parking.sets (parking : Parking im) {s : image.HostState} (inS : s ∈ im.host_states.val) {l : image.HostPfcState} (is : s.pfc = some l) :
    Ordered8 l.pause_parked ∧ ∀ (c : Nat) w, l.pause_parked.val[c]? = some w → ∀ j,
      j ∈ members w ↔ Parks (reads (classOf im)) () l s.roce_selective s.stages.deref s.generators.val c j := by
  rcases or_assoc.mpr (vacant_empty (parking.vacant s inS l is)) with on | ⟨pfc, credit, empty⟩
  · obtain ⟨found, run, agree⟩ := parking.listed s inS l is on
    obtain rfl := (agrees_iff _ _).mp agree
    simpa only [Start.slice_val] using expected_sound run
  · refine ⟨fun w mem => by simp [members, empty w mem], fun c w at' j => ?_⟩
    simp only [members, empty w (List.mem_of_getElem? at'), List.map_nil, List.not_mem_nil, false_iff]
    rintro ⟨g, _, _, record, _, _, cls, _, _, stop⟩
    unfold stops at stop
    simp [credit, pfc] at stop

/-- **A pair is in the set of its class exactly if its stage has started and it waits.** `stopped`: if it waits, the link stops it. -/
theorem Parking.member (parking : Parking im) {s : image.HostState} (inS : s ∈ im.host_states.val) {l : image.HostPfcState} (is : s.pfc = some l)
    {i : Nat} {g : image.FlowGeneratorState} (at' : s.generators.val[i]? = some g) {cls : U8} (known : classOf im g.flow = some cls)
    {record : Option roce_selective.RoceSelectiveSenderState} (look : scalar.selective.find_sender s.roce_selective g.flow = ok record)
    (stopped : activeAt s.stages.deref i = true → waits g record = ok true → stops l (room cls) g record = ok true)
    {c : Nat} {w} (here : l.pause_parked.val[c]? = some w) :
    i ∈ members w ↔ c = cls.val ∧ activeAt s.stages.deref i = true ∧ waits g record = ok true := by
  rw [(parking.sets inS is).2 c w here]
  constructor
  · rintro ⟨g', there, active, record', look', waiting, cls', reads', eq, _⟩
    cases at'.symm.trans there
    cases same (look.symm.trans look')
    cases known.symm.trans (same reads')
    exact ⟨eq, active, waiting⟩
  · rintro ⟨eq, active, waiting⟩
    exact ⟨g, at', active, record, look, waiting, cls, by simp [reads, known], eq, stopped active waiting⟩

/-- **The link of each host of an accepted image is in a good state** (`LinkSound`). `state`: the check of each Go-back-N pair. -/
theorem Parking.sound (parking : Parking im) (asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Start.Asked s.roce_selective g) :
    ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → LinkSound im s s.generators.val s.stages.deref l := by
  intro s inS l is
  refine ⟨parking.ascending s inS l is, (parking.sets inS is).1, fun i g₀ r₀ g r cls at₀ kind₀ bare known at' kind c w here => ?_,
    fun i g₀ q₀ g q cls at₀ kind₀ known at' kind c w here => ?_⟩
  · cases at₀.symm.trans at'
    have look := bare_look bare
    have class' := class_read known
    refine (parking.member inS is at' class' look (fun active waiting => ?_) here).trans (by rw [waits_stalled kind])
    have check := parking.scheduled s inS l is i g₀ at' cls class' none look
    simp only [Scheduled, kind, active, Bool.not_true] at check
    obtain ⟨ticks, run⟩ := check
    have stalled := (waits_stalled kind).mp waiting
    have state := asked s inS g₀ (List.mem_of_getElem? at')
    simp only [Start.Asked, kind] at state
    refine schedule_stops run (fun ended => ?_) stalled
    have := (RoceProof.state_refines g₀ r (state.1 _ bare.choose_spec)).completion.mp (by rw [ended]; rfl)
    have less : r.snd_una.val < r.pacer.total_bytes.val := stalled.1.2.2
    omega
  · cases at₀.symm.trans at'
    obtain ⟨record, look⟩ := record_search_ends s.roce_selective g₀.flow
    have class' := class_read known
    refine (parking.member inS is at' class' look (fun active waiting => ?_) here).trans (by rw [waits_halted kind])
    have check := parking.scheduled s inS l is i g₀ at' cls class' record look
    simp only [Scheduled, kind, active, Bool.not_true] at check
    have bare : waits g₀ none = ok true := (waits_halted kind none).mpr ((waits_halted kind record).mp waiting)
    have := stuck_stops (check trivial) bare
    unfold stops at this ⊢
    obtain ⟨credit, link, this⟩ := bound this
    rw [link, bind_ok]
    cases credit with
    | none => exact this
    | some k => simpa only [bind_ok, short, kind] using this

/-- **The sets hold exactly the selective pairs that wait** (`Recovery.waits`). -/
theorem Parking.recovers {via : Wiring.Choices} (parking : Parking im) (passed : Start.Passed im via) (whole : Start.Bound im) :
    ∀ h ∈ im.host_states.val, ∀ l, h.pfc = some l → ∀ (i : Nat) g r s cls, h.generators.val[i]? = some g → g.kind = .Roce r →
      recordFor h.roce_selective g.flow = some s → scalar.image_flow_priority im g.flow = ok (.Ok cls) → ∀ (c : Nat) w,
        l.pause_parked.val[c]? = some w → (i ∈ members w ↔ c = cls.val ∧ activeAt h.stages.deref i = true ∧ SelectiveProof.Held g r s) := by
  intro h inH l is i g r s cls at' kind found known c w here
  have inG := List.mem_of_getElem? at'
  have look := record_look found
  have class' := class_read known
  obtain ⟨inv, ended⟩ : SelectiveProof.SenderInv g r s ∧ (PfcControl.Grid.status g.next_emission.status = .finished ↔ _) := by
    obtain ⟨mode, config, control⟩ := whole.pairs h inH g inG r kind
    have asked := passed.asked h inH g inG
    simp only [Start.Asked, kind] at asked
    obtain ⟨_, back⟩ := recordFor_found found
    obtain ⟨stated, _, _, _, _, timed⟩ := asked.2 _ _ back
    have ready := RoceProof.controller_ready r mode config (controlled _ control)
    obtain ⟨inv, _, _, ended, _⟩ := SelectiveProof.validate_selective_state_timeout_admits ready.maximum stated timed
    exact ⟨inv, ended⟩
  refine (parking.member inH is at' class' look (fun active waiting => ?_) here).trans (by rw [waits_held kind inv])
  have check := parking.scheduled h inH l is i g at' cls class' (some s) look
  simp only [Scheduled, kind, active, Bool.not_true] at check
  obtain ⟨ticks, run⟩ := check
  refine selective_stops kind run (fun over => ?_) waiting
  have all := ended.mp (by rw [over]; rfl)
  have work := ((waits_held kind inv).mp waiting).1
  simp [SelectiveProof.waitsOn, SelectiveSpec.hasSendWork, SelectiveSpec.isComplete, SelectiveProof.selectiveSenderState,
    SelectiveProof.selectiveConfig, PfcControl.Grid.senderConfig, all] at work

end DispatchProof.Accept
