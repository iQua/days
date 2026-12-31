import Proof.Accept.Readers
import Proof.Dispatch.HostCard
import Proof.Dispatch.PauseSound
import Proof.Dispatch.Unrecorded
import Proof.Swift.Validate
import Proof.Falcon.First

/-! # The senders that wait for the card of their host

The validator lists the senders of a host that wait for its card (`card::waiting`), compares them with the sets of the host
(`card::agrees`), and checks what each sender can do next against its status (`card::status`). Together these checks say that
the sets hold exactly the senders that the engine takes for waiting (`HostArm.Attended`). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image)
open HostArm (Attended Waiting turnsOf waitingOf members)
open CardSpec (Class)
open Completion (bound same)

variable {im : Image} {ends : Option image.FalconHost}

/-- `flow(image, id).map(|flow| flow.priority)`. -/
def classOf (im : Image) (id : event.FlowId) : Option U8 := (HostArm.flowOf im id).map (·.priority)

/-- The stage of the sender at a place. A host without stages has an empty table. -/
def stageAt (stages : List (Option image.CollectiveStage)) (place : Nat) : Option image.CollectiveStage := (stages[place]?).join

/-- The stage has not started. -/
def gated (stage : Option image.CollectiveStage) : Bool := stage.any fun s => !s.activated

theorem gated_iff {stages : List (Option image.CollectiveStage)} {place : Nat} :
    gated (stageAt stages place) = true ↔ ∃ stage, stages[place]? = some (some stage) ∧ stage.activated = false := by
  unfold gated stageAt
  rcases stages[place]? with _ | _ | stage <;> simp

/-- The choice made in `validate::card::need` and `validate::selective::validate_sender`. -/
def selectiveNeed (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) : Option nscc.NsccSender → Result scalar.card.Need
  | none => roce_selective.need r s
  | some n => nscc.need r s n

/-- **The check of the tick and the status of one sender**, by its transport. -/
def Scheduled (stop : U64) (records : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (record : Option roce_selective.RoceSelectiveSenderState) (off : Bool) : Prop :=
  match g.kind, record with
  | .Roce r, none => ∃ need ticks, roce.need r = ok need ∧ validate.qp.schedule g r.pacer_armed need off ticks stop = ok (.Ok ())
  | .Roce r, some s => ∃ need ticks, selectiveNeed r s (HostArm.controlFor records g.flow) = ok need ∧ validate.qp.schedule g r.pacer_armed need off ticks stop = ok (.Ok ())
  | .Hpcc q, _ => off = false → ∃ need, scalar.hpcc.need q = ok need ∧ validate.card.status g.next_emission q.pacer_armed need stop = ok (.Ok ())
  | .Swift q, _ => ∃ token ticks timeouts due, RustSwift.validate.swift.validate_sender_timers g q off token ticks timeouts due stop = ok (.Ok ())
  | _, _ => True

/-- **What the validator checks of the card of each host.** `listed` and `bare` are `validate_card`: a host without a state of its card has no
    RoCE sender (`card::has_sender`). `scheduled` is a check of `validate_generators`. `ascending` is a property of a `BTreeSet`. -/
structure Carded (im : Image) : Prop where
  ascending : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → ∀ c ∈ l.paused_by_controller.val, SwitchArm.Ascending c
  listed : ∀ s ∈ im.host_states.val, ∀ l, s.pfc = some l → ∃ found,
    validate.card.waiting (reads (classOf im)) s.generators.deref s.stages.deref s.roce_selective (FalconProof.endsOf s.swift_receivers) () = ok found ∧
      validate.card.agrees l.waiting found = ok true ∧ validate.card.round l s.generators.deref = ok true
  bare : ∀ s ∈ im.host_states.val, s.pfc = none → ∀ g ∈ s.generators.val, validate.card.takes_part g.kind = ok false
  scheduled : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → ∀ record,
    scalar.selective.find_sender s.roce_selective g.flow = ok record → Scheduled im.stop_time_ns s.roce_selective g record (gated (stageAt s.stages.val i))

/-! ## The comparison of two lists of sets -/

theorem same_sets (a b : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) : validate.card.same a b = ok (decide (a.entries = b.entries)) := by
  have loop : ∀ x y : List Usize, validate.card.same_loop ⟨x⟩ ⟨y⟩ = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil =>
      intro y
      rw [validate.card.same_loop]
      cases y <;> simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
    | cons p x ih =>
      intro y
      rw [validate.card.same_loop]
      cases y with
      | nil => simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
      | cons q y =>
        by_cases equal : p = q <;> simp [alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next, equal, ih]
  unfold validate.card.same
  simp [alloc.collections.btree.set.BTreeSet.iter, loop]

/-- **`agrees` compares all sets.** -/
theorem agrees_iff (a b : Waiting) : validate.card.agrees a b = ok true ↔ a = b := by
  have loop : ∀ (n : Nat) {k : Usize}, 8 - k.val = n →
      (validate.card.agrees_loop a b k = ok true ↔ ∀ c, k.val ≤ c → a.val[c]? = b.val[c]?) := by
    intro n
    induction n with
    | zero =>
      intro k left
      rw [validate.card.agrees_loop, ite_eq_right (by scalar_tac)]
      refine ⟨fun _ c le => ?_, fun _ => rfl⟩
      rw [List.getElem?_eq_none (by have := a.property; scalar_tac), List.getElem?_eq_none (by have := b.property; scalar_tac)]
    | succ n ih =>
      intro k left
      have one : k.val < a.val.length := by simp; omega
      have two : k.val < b.val.length := by simp; omega
      have readA : Array.index_usize a k = ok a.val[k.val] := by simp [Array.index_usize, List.getElem?_eq_getElem one]
      have readB : Array.index_usize b k = ok b.val[k.val] := by simp [Array.index_usize, List.getElem?_eq_getElem two]
      obtain ⟨j, step, at'⟩ := Protocols.success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have at' : j.val = k.val + 1 := by simpa using at'
      rw [validate.card.agrees_loop, ite_eq_left (by scalar_tac), readA, bind_ok, readB, bind_ok, same_sets, bind_ok]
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

/-- The library keeps the places of a class in ascending order. -/
def Up (sets : Waiting) : Prop := ∀ s ∈ sets.val, (members s).Pairwise (· < ·)

/-- The places of a class. -/
def placesOf (sets : Waiting) (k : Class) : List Nat := members (sets.val[k.val]'(by simp))

/-- **`new` has the places of `old` and those of `P`.** -/
def Adds (old new : Waiting) (P : Class → Nat → Prop) : Prop :=
  Up old → Up new ∧ ∀ k j, j ∈ placesOf new k ↔ j ∈ placesOf old k ∨ P k j

theorem Adds.none {sets : Waiting} {P : Class → Nat → Prop} (no : ∀ k j, ¬P k j) : Adds sets sets P :=
  fun old => ⟨old, fun k j => by simp [no]⟩

theorem Adds.trans {a b c : Waiting} {P Q R : Class → Nat → Prop} (first : Adds a b P) (second : Adds b c Q)
    (both : ∀ k j, R k j ↔ P k j ∨ Q k j) : Adds a c R := by
  intro old
  obtain ⟨old, one⟩ := first old
  obtain ⟨new, two⟩ := second old
  exact ⟨new, fun k j => by rw [two, one, both, or_assoc]⟩

/-- A place enters the set of its class. -/
private theorem entered {sets sets' : Waiting} {cls : U8} {place : Usize} (run : (do
      let i ← lift (core.convert.num.FromUsizeU8.from cls)
      let (w, back) ← Array.index_mut_usize sets i
      let (_, w1) ← alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdUsize w place
      ok (back w1)) = ok sets') : Adds sets sets' fun k j => cls.val = k.val ∧ j = place.val := by
  intro old
  obtain ⟨i, cast, run⟩ := bound run
  cases same cast
  have is : (core.convert.num.FromUsizeU8.from cls).val = cls.val := core.convert.num.FromUsizeU8.from_val_eq cls
  obtain ⟨⟨w, back⟩, index, run⟩ := bound run
  obtain ⟨⟨fresh, w1⟩, insert, run⟩ := bound run
  cases same run
  unfold Array.index_mut_usize at index
  obtain ⟨w', look, index⟩ := bound index
  cases same index
  rw [Array.index_usize, Array.getElem?_Usize_eq, is] at look
  have here : sets.val[cls.val]? = some w := by
    cases there : sets.val[cls.val]? <;> simp_all
  have inside : cls.val < sets.val.length := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨up, mem⟩ := HostArm.set_inserted insert (old w (List.mem_of_getElem? here))
  refine ⟨fun s ms => ?_, fun k j => ?_⟩
  · rw [Array.set_val_eq] at ms
    rcases List.mem_or_eq_of_mem_set ms with ms | rfl
    exacts [old s ms, up]
  · simp only [placesOf, Array.set_val_eq, is, List.getElem_set]
    by_cases mine : cls.val = k.val
    · have : sets.val[k.val]'(by simp) = w := by
        obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp here
        rw [← eq]; congr 1; exact mine.symm
      simp only [mine, ↓reduceIte, this, mem, true_and]
      exact or_comm
    · simp [mine]

/-- The scan reads the stage at a place, if the table has one. -/
theorem stage_read {stages : Slice (Option image.CollectiveStage)} {i : Usize} : (if i.val < stages.val.length then do
      let o ← Slice.index_usize stages i
      core.option.Option.as_ref o
    else ok none) = ok (stageAt stages.val i.val) := by
  split
  · next less =>
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem less, stageAt, core.option.Option.as_ref, bind_ok]
    cases stages.val[i.val] <;> rfl
  · next not => simp [stageAt, List.getElem?_eq_none (Nat.le_of_not_lt not)]

section
variable {T : Type} {rd : core.ops.function.Fn T event.FlowId (Option U8)} {p : T}

/-- **The places that the scan adds from `i` on**: those for which `card::waits_in` returns the class. It asks this for each place. -/
theorem loop_adds {records : Option roce_selective.HostSelectiveRoceState} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {out : Waiting} (sets : Waiting) (i : Usize)
    (run : validate.card.waiting_loop rd gens stages records ends p sets i = ok out) :
    (Adds sets out fun k j => i.val ≤ j ∧ ∃ g cls, gens.val[j]? = some g ∧
      validate.card.waits_in rd g (stageAt stages.val j) records ends p = ok (some cls) ∧ cls.val = k.val) ∧
      ∀ j g, i.val ≤ j → gens.val[j]? = some g → ∃ o, validate.card.waits_in rd g (stageAt stages.val j) records ends p = ok o := by
  rw [validate.card.waiting_loop.eq_def] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  by_cases h : i.val < gens.val.length
  · have at_i : gens.index_usize i = ok gens.val[i.val] := by simp [Slice.index_usize, List.getElem?_eq_getElem h]
    obtain ⟨next, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (Nat.le_trans h gens.length_ineq))
    change next.val = i.val + 1 at eq
    have staged := stage_read (stages := stages) (i := i)
    simp only [h, ↓reduceIte] at run
    rw [staged, bind_ok, at_i, bind_ok] at run
    obtain ⟨o, asks, run⟩ := bound run
    obtain ⟨mid, one, run⟩ := bound run
    rw [add, bind_ok] at run
    obtain ⟨rest, asked⟩ := loop_adds mid next run
    have first : Adds sets mid fun k j => j = i.val ∧ ∃ cls, o = some cls ∧ cls.val = k.val := by
      cases o with
      | none => cases same one; exact .none fun k j ⟨_, cls, no, _⟩ => nomatch no
      | some cls =>
        refine (entered one).trans (Adds.none (P := fun _ _ => False) fun _ _ => id) fun k j => ?_
        simp only [or_false, Option.some.injEq, exists_eq_left']
        exact and_comm
    refine ⟨first.trans rest fun k j => ?_, fun j g le at' => ?_⟩
    swap
    · rcases Nat.eq_or_lt_of_le le with rfl | less
      · cases (List.getElem?_eq_getElem h).symm.trans at'; exact ⟨o, asks⟩
      · exact asked j g (by omega) at'
    rw [eq]
    by_cases here : j = i.val
    · subst here
      simp only [Nat.le_refl, true_and, List.getElem?_eq_getElem h, Option.some.injEq, exists_and_left, exists_eq_left', asks, ok.injEq,
        Nat.not_succ_le_self, false_and, or_false]
    · simp only [here, false_and, false_or]; exact and_congr_left' (by omega)
  · simp only [h, ↓reduceIte] at run
    cases same run
    exact ⟨.none fun k j ⟨le, g, _, at', _⟩ => h (Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp at').1),
      fun j g le at' => absurd (Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp at').1) h⟩
termination_by gens.val.length - i.val
decreasing_by omega

/-- **The computed sets hold exactly the places for which `card::waits_in` returns the class**, in ascending order. -/
theorem waiting_sound {records : Option roce_selective.HostSelectiveRoceState} {gens : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {out : Waiting} (run : validate.card.waiting rd gens stages records ends p = ok out) :
    Up out ∧ (∀ k j, j ∈ placesOf out k ↔ ∃ g cls, gens.val[j]? = some g ∧
      validate.card.waits_in rd g (stageAt stages.val j) records ends p = ok (some cls) ∧ cls.val = k.val) ∧
      ∀ j g, gens.val[j]? = some g → ∃ o, validate.card.waits_in rd g (stageAt stages.val j) records ends p = ok o := by
  unfold validate.card.waiting at run
  obtain ⟨empty, new, run⟩ := bound run
  cases same new
  obtain ⟨adds, asked⟩ := loop_adds _ _ run
  obtain ⟨up, all⟩ := adds (by simp [Up, Array.make, members])
  refine ⟨up, fun k j => (all k j).trans ?_, fun j g => asked j g (Nat.zero_le _)⟩
  have none' : placesOf (Array.make 8#usize [⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩, ⟨[]⟩]) k = [] := by
    fin_cases k <;> rfl
  rw [none']
  simp

end

/-! ## The scan and the engine agree on who waits -/

/-- **`card::status` accepted a sender**, so it could send and has neither a tick nor an end exactly if it waits. -/
theorem status_waits {next : image.ScheduledEmission} {armed : Bool} {need : scalar.card.Need} {stop : U64}
    (run : validate.card.status next armed need stop = ok (.Ok ())) :
    (next.status ≠ .Stopped ∧ need = .Send ∧ armed = false) ↔ (armed = false ∧ next.status = .Scheduled) := by
  unfold validate.card.status at run
  cases is : next.status <;> cases need <;> cases armed <;>
    simp_all [CardProof.status_eq, CardProof.statusOf]

/-- What `card::waits` reads. -/
theorem waits_of {g : image.FlowGeneratorState} {armed : Bool}
    (kind : (∃ r, g.kind = .Roce r ∧ r.pacer_armed = armed) ∨ (∃ q, g.kind = .Hpcc q ∧ q.pacer_armed = armed) ∨ ∃ q, g.kind = .Swift q ∧ q.pacer_armed = armed) :
    scalar.card.waits g = ok (!armed && decide (CardProof.statusOf g.next_emission.status = .scheduled)) := by
  unfold scalar.card.waits
  rcases kind with ⟨r, kind, rfl⟩ | ⟨r, kind, rfl⟩ | ⟨r, kind, rfl⟩ <;> simp only [kind] <;> cases r.pacer_armed <;>
    cases g.next_emission.status <;> simp [CardProof.status_eq, CardProof.statusOf]

/-- A stage that has started makes no difference to the scan. -/
theorem waits_in_awake {T : Type} {rd : core.ops.function.Fn T event.FlowId (Option U8)} {p : T} {g : image.FlowGeneratorState}
    {stage : Option image.CollectiveStage} {records : Option roce_selective.HostSelectiveRoceState} (awake : gated stage = false) :
    validate.card.waits_in rd g stage records ends p = validate.card.waits_in rd g none records ends p := by
  cases stage with
  | none => rfl
  | some s =>
    have : s.activated = true := by simpa [gated] using awake
    simp only [validate.card.waits_in, this, ↓reduceIte]

/-- The read-only lookup checks the first matching entry, like the mutable one. -/
theorem read_entry {V : Type} (m : alloc.collections.btree.map.BTreeMap event.FlowId V alloc.alloc.Global) (f : event.FlowId) :
    alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.FlowId)
      event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m f = ok (SelectiveProof.entry m f) := by
  change Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp f m.entries = ok ((m.entries.find? fun e => decide (e.1 = f)).map (·.2))
  generalize m.entries = l
  induction l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    have compared : event.FlowId.Insts.CoreCmpOrd.cmp f t = ok (compare f.val t.val) := rfl
    by_cases eq : f = t
    · subst eq; simp [Entries.find, compared]
    · have other : compare f.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      simp only [Entries.find, bind_ok, compared, ih, List.find?_cons, show decide (t = f) = false by simp [Ne.symm eq]]

theorem selective_need {g : image.FlowGeneratorState} {r : image.RoceGenerator} {records s need}
    (kind : g.kind = .Roce r) (look : scalar.selective.find_sender records g.flow = ok (some s))
    (request : selectiveNeed r s (HostArm.controlFor records g.flow) = ok need) :
    validate.card.need g records ends = ok (some (need, r.pacer_armed)) := by
  simp only [validate.card.need, kind, look, bind_ok]
  cases records with
  | none => simp [scalar.selective.find_sender] at look
  | some h =>
    cases h with
    | Plain rows =>
      change roce_selective.need r s = ok need at request
      simp only [roce_selective.HostSelectiveRoceState.nscc, bind_ok, request]
    | WithNscc both =>
      obtain ⟨rows, table⟩ := both
      change selectiveNeed r s (SelectiveProof.entry table.senders g.flow) = ok need at request
      have read : roce_selective.HostSelectiveRoceState.nscc (.WithNscc (rows, table)) = ok (some table) := rfl
      simp only [read, bind_ok, read_entry]
      cases is : SelectiveProof.entry table.senders g.flow <;> rw [is] at request <;>
        simp only [selectiveNeed] at request <;> simp only [request, bind_ok]

/-- The wait list sees exactly the sender whose turn passed the status check.
A stage waiting for its release has no turn. -/
structure FalconTurn (stop : U64) (ends : Option image.FalconHost) (g : image.FlowGeneratorState)
    (h : image.FalconHandle) (off : Bool) : Prop where
  blocked : off = true → g.next_emission.status = .Blocked
  awake : off = false → ∃ tx n, ends.bind (fun e => FalconProof.entry g.flow e.senders.entries) = some tx ∧
    falcon.need tx = ok n ∧ validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ())

theorem FalconTurn.of_checks {tx r new stop hops off h} {g : image.FlowGeneratorState}
    (found : ends.bind (fun e => FalconProof.entry g.flow e.senders.entries) = some tx)
    (start : validate.falcon.start (stop, hops, off) g h tx r = ok (.Ok new))
    (later : tx.window.next ≠ 0#u64 → ∃ n, falcon.need tx = ok n ∧
      validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ())) :
    FalconTurn stop ends g h off := by
  refine ⟨fun eq => FalconProof.waiting_blocked (eq ▸ start), fun free => ?_⟩
  by_cases fresh : tx.window.next = 0#u64
  · obtain ⟨_, _, _, _, begin'⟩ := FalconProof.start_ran start
    obtain ⟨_, _, _, _, _, _, _, _, status⟩ := begin' fresh
    obtain ⟨n, ask, pass⟩ := status free
    exact ⟨tx, n, found, ask, pass⟩
  · obtain ⟨n, ask, pass⟩ := later fresh
    exact ⟨tx, n, found, ask, pass⟩

theorem falcon_waits {g : image.FlowGeneratorState} {h : image.FalconHandle} (kind : g.kind = .Falcon h) :
    scalar.card.waits g = ok (!h.pacer_armed && decide (CardProof.statusOf g.next_emission.status = .scheduled)) := by
  simp only [scalar.card.waits, kind]
  cases h.pacer_armed <;> cases g.next_emission.status <;> simp [CardProof.status_eq, CardProof.statusOf]

/-- **The scan finds a sender exactly if the engine takes it for waiting.** `off`: a sender whose stage has not started has no turn. -/
theorem waits_in_spec {T : Type} {rd : core.ops.function.Fn T event.FlowId (Option U8)} {p : T} {stop : U64} {g : image.FlowGeneratorState}
    {stage : Option image.CollectiveStage} {records : Option roce_selective.HostSelectiveRoceState} {o : Option U8}
    (checked : ∀ record, scalar.selective.find_sender records g.flow = ok record → Scheduled stop records g record (gated stage))
    (off : gated stage = true → ((∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q) → g.next_emission.status = .Blocked)
    (turns : ∀ h, g.kind = .Falcon h → FalconTurn stop ends g h (gated stage))
    (run : validate.card.waits_in rd g stage records ends p = ok o) :
    ∃ w, scalar.card.waits g = ok w ∧ if w then rd.call p g.flow = ok o else o = none := by
  -- A sender whose stage has not started.
  by_cases sleeps : gated stage = true
  · have none' : o = none := by
      cases stage with
      | none => cases sleeps
      | some s =>
        have : s.activated = false := by simpa [gated] using sleeps
        unfold validate.card.waits_in at run
        simp only [this, Bool.false_eq_true, ↓reduceIte] at run
        exact (same run).symm
    refine ⟨false, ?_, by simpa using none'⟩
    cases kind : g.kind with
    | Roce r => rw [waits_of (.inl ⟨r, kind, rfl⟩), off sleeps (.inl ⟨r, kind⟩)]; simp [CardProof.statusOf]
    | Hpcc q => rw [waits_of (.inr (.inl ⟨q, kind, rfl⟩)), off sleeps (.inr ⟨q, kind⟩)]; simp [CardProof.statusOf]
    | Swift q =>
      obtain ⟨record, look⟩ := HostArm.record_search_ends records g.flow
      have := checked record look
      simp only [Scheduled, kind] at this
      obtain ⟨token, ticks, timeouts, due, this⟩ := this
      exact nomatch sleeps.symm.trans (SwiftProof.validate_sender_timers_sound this).free
    | Falcon h =>
      rw [falcon_waits kind, (turns h kind).blocked sleeps]
      simp [CardProof.statusOf]
    | _ => simp [scalar.card.waits, kind]
  -- A sender that runs.
  have sleeps : gated stage = false := by simpa using sleeps
  rw [waits_in_awake sleeps] at run
  unfold validate.card.waits_in at run
  dsimp only at run
  -- With a status that `card::status` accepted, both sides ask the same.
  have both : ∀ {need armed}, validate.card.need g records ends = ok (some (need, armed)) →
      validate.card.status g.next_emission armed need stop = ok (.Ok ()) →
      scalar.card.waits g = ok (!armed && decide (CardProof.statusOf g.next_emission.status = .scheduled)) →
      ∃ w, scalar.card.waits g = ok w ∧ if w then rd.call p g.flow = ok o else o = none := by
    intro need armed asks accepted waits
    have who := status_waits accepted
    refine ⟨_, waits, ?_⟩
    rw [asks] at run
    cases is : g.next_emission.status <;> cases need <;> cases armed <;>
      simp_all [CardProof.status_eq, CardProof.statusOf]
  have turn : ∀ {armed need ticks}, validate.qp.schedule g armed need false ticks stop = ok (.Ok ()) →
      validate.card.status g.next_emission armed need stop = ok (.Ok ()) := by
    intro armed need ticks run
    unfold validate.qp.schedule at run
    obtain ⟨i, _, run⟩ := bound run
    split at run
    · cases same run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨r, is, run⟩ := bound run
    cases r with
    | Err => cases same run
    | Ok => exact is
  cases kind : g.kind with
  | Roce r =>
    obtain ⟨record, look⟩ := HostArm.record_search_ends records g.flow
    have := checked record look
    cases record with
    | none =>
      simp only [Scheduled, kind, sleeps] at this
      obtain ⟨need, ticks, is, this⟩ := this
      exact both (by simp only [validate.card.need, kind, look, bind_ok, is]) (turn this) (waits_of (.inl ⟨r, kind, rfl⟩))
    | some s =>
      simp only [Scheduled, kind, sleeps] at this
      obtain ⟨need, ticks, is, this⟩ := this
      exact both (selective_need kind look is) (turn this) (waits_of (.inl ⟨r, kind, rfl⟩))
  | Hpcc q =>
    obtain ⟨record, look⟩ := HostArm.record_search_ends records g.flow
    have := checked record look
    simp only [Scheduled, kind, sleeps] at this
    obtain ⟨need, is, this⟩ := this trivial
    exact both (by simp only [validate.card.need, kind, is, bind_ok]) this (waits_of (.inr (.inl ⟨q, kind, rfl⟩)))
  | Swift q =>
    obtain ⟨record, look⟩ := HostArm.record_search_ends records g.flow
    have := checked record look
    simp only [Scheduled, kind, sleeps] at this
    obtain ⟨token, ticks, timeouts, due, this⟩ := this
    obtain ⟨need, is, this⟩ := (SwiftProof.validate_sender_timers_sound this).card
    have is : swift.need q = ok need := (show swift.need q = RustSwift.swift.need q by with_unfolding_all rfl).trans is
    exact both (by simp only [validate.card.need, kind, is, bind_ok]) this (waits_of (.inr (.inr ⟨q, kind, rfl⟩)))
  | Falcon h =>
    obtain ⟨tx, n, found, ask, pass⟩ := (turns h kind).awake sleeps
    obtain ⟨e, rfl, read⟩ := Option.bind_eq_some_iff.mp found
    exact both (by simp only [validate.card.need, kind, FalconProof.read, read, ask, bind_ok]) pass (falcon_waits kind)
  | _ =>
    refine ⟨false, by simp [scalar.card.waits, kind], ?_⟩
    simp only [validate.card.need, kind, bind_ok] at run
    obtain ⟨b, _, run⟩ := bound run
    cases b <;> simpa using (same run).symm

/-! ## The card of each host -/

/-- The validator and the engine read the same class. -/
theorem class_same (id : event.FlowId) : HostArm.classOf im id = (classOf im id).map (·.val) := by
  unfold HostArm.classOf classOf HostArm.flowOf SwitchArm.flowAt
  cases (scalar.image_flow im id).match with
  | ok r => cases r <;> rfl
  | _ => rfl

/-- The round goes on after one of the senders, or from the start. -/
theorem round_inside {l : image.HostPfcState} {gens : Slice image.FlowGeneratorState} (run : validate.card.round l gens = ok true) :
    l.next.val ≤ gens.val.length := by
  unfold validate.card.round at run
  simp only [UScalar.le_equiv, Slice.len_val, Slice.length] at run
  split at run
  · next zero => rw [zero]; exact Nat.zero_le _
  · split at run
    · next le => exact le
    · cases same run

/-- **The card of each host of an accepted image is in a good state** (`HostArm.Attended`): its sets hold exactly the senders that wait, and its
    round goes on at a sender. `asleep` is what the validator says of a sender whose stage has not started. -/
theorem Carded.attended (c : Carded im)
    (turns : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → ∀ h, g.kind = .Falcon h →
      FalconTurn im.stop_time_ns (FalconProof.endsOf s.swift_receivers) g h (gated (stageAt s.stages.val i)))
    (asleep : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g stage, s.generators.val[i]? = some g →
      s.stages.val[i]? = some (some stage) → stage.activated = false → ((∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q) →
        g.next_emission.status = .Blocked) :
    ∀ s ∈ im.host_states.val, Attended im s.generators.val (waitingOf s.pfc) ∧ turnsOf s.generators.val.length s.pfc = true := by
  intro s ms
  cases is : s.pfc with
  | none =>
    refine ⟨fun g mg waits => ?_, rfl⟩
    have out := c.bare s ms is g mg
    cases kind : g.kind <;> simp [kind, validate.card.takes_part, scalar.card.waits] at out waits
  | some l =>
    obtain ⟨found, run, agree, round⟩ := c.listed s ms l is
    obtain rfl := (agrees_iff _ _).mp agree
    obtain ⟨up, all, asked⟩ := waiting_sound run
    simp only [Start.slice_val] at all asked
    refine ⟨⟨up, fun k p => (all k p).trans (exists_congr fun g => ?_)⟩, ?_⟩
    · -- What the scan reads of this sender.
      have reads' : s.generators.val[p]? = some g → ∃ o w, validate.card.waits_in (reads (classOf im)) g (stageAt s.stages.val p) s.roce_selective (FalconProof.endsOf s.swift_receivers) () = ok o ∧
          scalar.card.waits g = ok w ∧ if w then classOf im g.flow = o else o = none := by
        intro at'
        obtain ⟨o, read⟩ := asked p g at'
        have sleeps : gated (stageAt s.stages.val p) = true → ((∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q) →
            g.next_emission.status = .Blocked := by
          intro off kind
          obtain ⟨stage, there, off⟩ := gated_iff.mp off
          exact asleep s ms p g stage at' there off kind
        obtain ⟨w, is, both⟩ := waits_in_spec (c.scheduled s ms p g at') sleeps (turns s ms p g at') read
        exact ⟨o, w, read, is, by cases w <;> simpa [reads] using both⟩
      rw [class_same]
      constructor
      · rintro ⟨cls, at', read, eq⟩
        obtain ⟨o, w, read', is, both⟩ := reads' at'
        cases same (read.symm.trans read')
        cases w with
        | false => simp at both
        | true => exact ⟨at', is, by simp only [↓reduceIte] at both; rw [both, Option.map_some, eq]⟩
      · rintro ⟨at', is, own⟩
        obtain ⟨o, w, read, is', both⟩ := reads' at'
        cases same (is.symm.trans is')
        simp only [↓reduceIte] at both
        obtain ⟨cls, known, eq⟩ := Option.map_eq_some_iff.mp own
        exact ⟨cls, at', by rw [read, ← both, known], eq⟩
    · simpa [turnsOf, Start.slice_val] using round_inside round

end DispatchProof.Accept
