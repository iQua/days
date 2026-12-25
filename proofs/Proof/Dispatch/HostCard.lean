import Proof.Card.Scan
import Proof.Dispatch.StageIndex
import Proof.Dispatch.PfcChoice

/-! # The card of a host in the shipped state

`card` reads the state of the card from the link of a host. `choose_refines`: if `card::choose` returns a choice, it is
that of the specification (`CardSpec.Card.choose`). `seated`: `card::seat` is `join` or `leave`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime CardSpec
open Model Completion

/-! ## The state of the shipped card -/

/-- The card of the specification. -/
def card (link : image.HostPfcState) : Card := ⟨fun k => (members (link.waiting.val[k.val]'(by simp))).toFinset, link.next.val⟩

/-- The classes that some controller has paused. -/
def paused (link : image.HostPfcState) (k : Class) : Bool :=
  !(link.paused_by_controller.val[k.val]'(by simp)).entries.isEmpty

/-- The library keeps the places of a class in ascending order. -/
def Seated (link : image.HostPfcState) : Prop := ∀ s ∈ link.waiting.val, (members s).Pairwise (· < ·)

/-! ## Who waits at the card -/

/-- The places that wait for the card, by class. -/
abbrev Waiting := Aeneas.Std.Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize

/-- What the card reads of a sender (`card::waits`): whether it has a packet to send and no tick. The flow never
    changes. -/
def standing (g : image.FlowGeneratorState) : Result Bool × event.FlowId := (scalar.card.waits g, g.flow)

/-- The class of the data of a flow. -/
def classOf (net : image.SimulationImage) (id : event.FlowId) : Option Nat := (SwitchArm.flowAt net id).map (·.priority.val)

/-- **Nobody is lost, and nobody waits in vain.** A sender waits at the card, in the class of its flow, exactly if it has a
    packet to send and no tick. A host without link control has no such sender. -/
def Attended (net : image.SimulationImage) (senders : List image.FlowGeneratorState) : Option Waiting → Prop
  | none => ∀ g ∈ senders, scalar.card.waits g ≠ ok true
  | some sets => (∀ s ∈ sets.val, (members s).Pairwise (· < ·)) ∧ ∀ (k : Class) (p : Nat),
      p ∈ members (sets.val[k.val]'(by simp)) ↔
        ∃ g, senders[p]? = some g ∧ scalar.card.waits g = ok true ∧ classOf net g.flow = some k.val

/-- A call that changes no sender in the eyes of the card. -/
theorem Attended.same {net : image.SimulationImage} {l l' : List image.FlowGeneratorState} {sets : Option Waiting}
    (old : Attended net l sets) (same : l'.map standing = l.map standing) : Attended net l' sets := by
  have at' : ∀ p : Nat, (l'[p]?).map standing = (l[p]?).map standing := fun p => by
    simpa only [List.getElem?_map] using congrArg (·[p]?) same
  cases sets with
  | none =>
    intro g mem waits
    obtain ⟨p, here⟩ := List.mem_iff_getElem?.mp mem
    have here := here ▸ at' p
    obtain ⟨h, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
    exact old h (List.mem_of_getElem? there) ((congrArg Prod.fst eq).trans waits)
  | some sets =>
    refine ⟨old.1, fun k p => (old.2 k p).trans ?_⟩
    have both : ∀ {a b : Option image.FlowGeneratorState}, b.map standing = a.map standing →
        (∃ g, a = some g ∧ scalar.card.waits g = ok true ∧ classOf net g.flow = some k.val) →
        ∃ g, b = some g ∧ scalar.card.waits g = ok true ∧ classOf net g.flow = some k.val := by
      rintro a b eq ⟨g, rfl, waits, own⟩
      obtain ⟨h, rfl, eq⟩ := Option.map_eq_some_iff.mp eq
      have eq : standing h = standing g := Option.some.inj eq
      exact ⟨h, rfl, (congrArg Prod.fst eq).trans waits, (congrArg (classOf net) (congrArg Prod.snd eq)).trans own⟩
    exact ⟨both (at' p), both (at' p).symm⟩

/-- **What the choice needs of a card**: the sets are in order, each place that waits is one of a sender, and so is the
    place at which the round goes on. -/
structure Orderly (link : image.HostPfcState) (senders : Nat) : Prop where
  sorted : Seated link
  host : ∀ k, ∀ p ∈ (card link).waiting k, p < senders
  round : link.next.val ≤ senders

/-! ## Results of successful calls -/

private theorem size {α : Type} {s : alloc.collections.btree.set.BTreeSet α alloc.alloc.Global} {n : Usize}
    (run : alloc.collections.btree.set.BTreeSet.len alloc.alloc.Global.Insts.CoreAllocAllocatorClone s = ok n) :
    (n != 0#usize) = !s.entries.isEmpty := by
  unfold alloc.collections.btree.set.BTreeSet.len at run
  split at run
  · next fits =>
    cases same run
    have val : (⟨BitVec.ofNat _ s.entries.length⟩ : Usize).val = s.entries.length := by
      change BitVec.toNat (BitVec.ofNat _ s.entries.length) = _
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    cases none : s.entries with
    | nil =>
      rw [none] at val
      simpa using UScalar.eq_of_val_eq val
    | cons x l =>
      rw [none] at val
      have : (⟨BitVec.ofNat _ s.entries.length⟩ : Usize) ≠ 0#usize := fun zero => by
        rw [none] at zero; rw [zero] at val; simp at val
      rw [none] at this
      simpa using this
  · simp at run

private theorem indexed {α : Type} {v : Array α 8#usize} {i : Usize} {x : α} (inside : i.val < 8)
    (run : Array.index_usize v i = ok x) : x = v.val[i.val]'(by simpa using inside) := by
  have h : i.val < v.val.length := by simpa using inside
  simp only [Array.index_usize] at run
  rw [show v[i]? = some v.val[i.val] from List.getElem?_eq_getElem h] at run
  exact (same run).symm

/-! ## The first place of a class -/

private theorem mem_places {s : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} {p : Nat} :
    p ∈ (members s).toFinset ↔ ∃ x ∈ s.entries, x.val = p := by simp [members]

/-- The entries from an element on. -/
private theorem cut (k : Usize) (l : List Usize) :
    ∃ before after, Entries.cut (Q := Usize) (core.borrow.Borrow.Blanket Usize).borrow core.cmp.OrdUsize.cmp k
      (l.map fun x => (x, ())) = ok (before, after) ∧ after.map Prod.fst = l.filter (k.val ≤ ·.val) := by
  induction l with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x l hyp =>
    obtain ⟨before, after, rest, kept⟩ := hyp
    simp only [List.map_cons, Entries.cut, core.borrow.Borrow.Blanket.borrow, core.cmp.impls.OrdUsize.cmp, rest, bind_ok]
    by_cases above : k.val ≤ x.val
    · have not : compare k.val x.val ≠ .gt := fun gt => absurd (Nat.compare_eq_gt.mp gt) (by omega)
      cases o : compare k.val x.val with
      | gt => exact absurd o not
      | lt | eq => exact ⟨_, _, rfl, by simp [above, kept]⟩
    · rw [Nat.compare_eq_gt.mpr (by omega)]
      exact ⟨_, _, rfl, by simp [above, kept]⟩

/-- `first_in` finds the least place from `from'` on. -/
private theorem first_in {s : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} {from' : Usize} {o : Option Usize} (up : (members s).Pairwise (· < ·))
    (run : scalar.card.first_in s from' = ok o) :
    match o with
    | none => ∀ q ∈ (members s).toFinset, q < from'.val
    | some p => p.val ∈ (members s).toFinset ∧ from'.val ≤ p.val ∧ ∀ q ∈ (members s).toFinset, from'.val ≤ q → p.val ≤ q := by
  obtain ⟨before, after, split, kept⟩ := cut from' s.entries
  unfold scalar.card.first_in alloc.collections.btree.set.BTreeSet.range at run
  simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, alloc.collections.btree.set.BTreeSet.units, bind_ok] at run
  erw [split] at run
  simp only [bind_ok, kept, alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next] at run
  have ordered : (s.entries.filter (from'.val ≤ ·.val)).Pairwise (·.val < ·.val) :=
    (List.pairwise_map.mp up).sublist List.filter_sublist
  have mem : ∀ x, x ∈ s.entries.filter (from'.val ≤ ·.val) ↔ x ∈ s.entries ∧ from'.val ≤ x.val := by simp
  cases found : s.entries.filter (from'.val ≤ ·.val) with
  | nil =>
    simp only [found, List.head?_nil] at run
    cases same run
    intro q inside
    obtain ⟨x, there, rfl⟩ := mem_places.mp inside
    by_contra above
    have := (mem x).mpr ⟨there, by omega⟩
    rw [found] at this; cases this
  | cons p rest =>
    simp only [found, List.head?_cons] at run
    cases same run
    rw [found] at ordered mem
    obtain ⟨there, above⟩ := (mem p).mp (List.mem_cons_self ..)
    refine ⟨mem_places.mpr ⟨p, there, rfl⟩, above, fun q inside from'' => ?_⟩
    obtain ⟨x, there, rfl⟩ := mem_places.mp inside
    rcases List.mem_cons.mp ((mem x).mpr ⟨there, from''⟩) with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (List.rel_of_pairwise_cons ordered later)

/-! ## The scan over the classes -/

/-- The result of a scan with its words read as numbers. -/
def Found : Option (Usize × Usize) → Option (Nat × Class) → Prop
  | none, none => True
  | some (p, c), some (q, k) => p.val = q ∧ c.val = k.val
  | _, _ => False

private theorem scan_loop {link : image.HostPfcState} {from' : Usize} (sorted : Seated link) :
    ∀ (n : Nat) {class' : Usize} {best o : Option (Usize × Usize)} {r : Option (Nat × Class)}, 8 - class'.val = n →
      Found best r → (card link).Scanned (fun k => paused link k || decide (class'.val ≤ k.val)) from'.val r →
      scalar.card.first_from_loop link from' best class' = ok o →
      ∃ r', Found o r' ∧ (card link).Scanned (paused link) from'.val r' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro class' best o r left reads part run
  rw [scalar.card.first_from_loop] at run
  split at run
  next more =>
    have inside : class'.val < 8 := by simpa using more
    let k : Class := ⟨class'.val, inside⟩
    obtain ⟨s, look, run⟩ := bound run
    obtain rfl := indexed inside look
    obtain ⟨count, len, run⟩ := bound run
    obtain ⟨best', pick, run⟩ := bound run
    obtain ⟨next, step, run⟩ := bound run
    have after : next.val = class'.val + 1 := by
      have := UScalar.add_equiv class' 1#usize
      rw [step] at this; simpa using this.2.1
    have up : (members (link.waiting.val[class'.val]'(by simpa using inside))).Pairwise (· < ·) := sorted _ (List.getElem_mem _)
    -- What the scan knows after this class.
    suffices ∃ r', Found best' r' ∧
        (card link).Scanned (fun k => paused link k || decide (next.val ≤ k.val)) from'.val r' by
      obtain ⟨r', reads', part'⟩ := this
      exact ih (8 - next.val) (by omega) rfl reads' part' run
    have open' : ∀ q : Class, (paused link q || decide (next.val ≤ q.val)) = false ↔
        (paused link q || decide (class'.val ≤ q.val)) = false ∨ q = k ∧ paused link k = false := by
      intro q
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, after]
      constructor
      · rintro ⟨runs, less⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | eq
        · exact .inl ⟨runs, less⟩
        · obtain rfl : q = k := Fin.ext eq
          exact .inr ⟨rfl, runs⟩
      · rintro (⟨runs, less⟩ | ⟨rfl, runs⟩)
        · exact ⟨runs, by omega⟩
        · exact ⟨runs, Nat.lt_succ_self _⟩
    -- Nothing new in this class.
    have skip : (paused link k = false → ∀ q ∈ (card link).waiting k, q < from'.val) → best' = best →
        ∃ r', Found best' r' ∧ (card link).Scanned (fun k => paused link k || decide (next.val ≤ k.val)) from'.val r' := by
      rintro nothing rfl
      refine ⟨r, reads, ?_⟩
      match r, part with
      | none, part =>
        intro q runs
        rcases (open' q).mp runs with old | ⟨rfl, free⟩
        · exact part q old
        · exact nothing free
      | some (p, c), ⟨⟨runs, waits⟩, above, least⟩ =>
        refine ⟨⟨(open' c).mpr (.inl runs), waits⟩, above, fun q runs => ?_⟩
        rcases (open' q).mp runs with old | ⟨rfl, free⟩
        · exact least q old
        · exact fun p' waits' above' => absurd (nothing free p' waits') (by omega)
    split at pick
    next some' =>
      obtain ⟨p, asks, pick⟩ := bound pick
      have stops : p = paused link k := by
        unfold image.HostPfcState.is_paused at asks
        obtain ⟨s, look, asks⟩ := bound asks
        obtain rfl := indexed inside look
        obtain ⟨count, len, asks⟩ := bound asks
        exact (same asks).symm.trans (size len)
      cases p with
      | true =>
        simp only [ite_true] at pick
        exact skip (fun runs => by rw [← stops] at runs; cases runs) (same pick).symm
      | false =>
        simp only [Bool.false_eq_true, ite_false] at pick
        obtain ⟨found, first, pick⟩ := bound pick
        have found' := first_in up first
        have runs := stops.symm
        cases found with
        | none =>
          refine skip (fun _ => found') ?_
          cases best <;> exact (same pick).symm
        | some place =>
          obtain ⟨waits, above, least⟩ := found'
          -- The new place is the first.
          have new : (∀ q : Class, (paused link q || decide (class'.val ≤ q.val)) = false →
              ∀ p ∈ (card link).waiting q, from'.val ≤ p → place.val ≤ p) → best' = some (place, class') →
              ∃ r', Found best' r' ∧ (card link).Scanned (fun k => paused link k || decide (next.val ≤ k.val)) from'.val r' := by
            rintro others rfl
            refine ⟨some (place.val, k), ⟨rfl, rfl⟩, ⟨(open' k).mpr (.inr ⟨rfl, runs⟩), waits⟩, above, fun q runs => ?_⟩
            rcases (open' q).mp runs with old | ⟨rfl, _⟩
            · exact others q old
            · exact least
          match best, r, reads, part with
          | none, none, _, part =>
            exact new (fun q old p waits above => absurd (part q old p waits) (by omega)) (same pick).symm
          | some (other, c), some (_, _), ⟨rfl, eq⟩, ⟨⟨old, waits'⟩, above', least'⟩ =>
            change (if place < other then ok (some (place, class')) else ok (some (other, c))) = ok best' at pick
            split at pick
            next less =>
              have less : place.val < other.val := less
              exact new (fun q old p waits above => by have := least' q old p waits above; omega) (same pick).symm
            next not =>
              have not : ¬place.val < other.val := not
              cases same pick
              refine ⟨some (other.val, _), ⟨rfl, eq⟩, ⟨(open' _).mpr (.inl old), waits'⟩, above', fun q runs => ?_⟩
              rcases (open' q).mp runs with old | ⟨rfl, _⟩
              · exact least' q old
              · exact fun p waits above => by have := least p waits above; omega
    next none' =>
      have empty : (link.waiting.val[class'.val]'(by simpa using inside)).entries = [] := by
        have := size len
        simpa using this.symm.trans (Bool.eq_false_iff.mpr none')
      refine skip (fun _ q waits => ?_) (same pick).symm
      obtain ⟨x, mem, _⟩ := mem_places.mp waits
      exact absurd (empty ▸ mem) (by simp)
  next last =>
    cases same run
    have all : ∀ q : Class, ¬class'.val ≤ q.val := by
      have : ¬class'.val < 8 := by simpa using last
      exact fun q => by have := q.isLt; omega
    exact ⟨r, reads, by simpa [all] using part⟩

/-- **The shipped scan**: the first place from `from'` on that waits in a class that is not paused. -/
theorem first_from_refines {link : image.HostPfcState} {from' : Usize} {o : Option (Usize × Usize)} (sorted : Seated link)
    (run : scalar.card.first_from link from' = ok o) :
    ∃ r, Found o r ∧ (card link).Scanned (paused link) from'.val r :=
  scan_loop sorted _ rfl (best := none) (r := none) trivial (fun k runs => by simp at runs) run

/-- Some scan of the whole card has a result. -/
private theorem whole_scan (c : Card) (stop : Class → Bool) : ∃ all, c.Scanned stop 0 all := by
  classical
  by_cases some' : ∃ p k, stop k = false ∧ p ∈ c.waiting k
  · obtain ⟨k, here⟩ := Nat.find_spec some'
    exact ⟨some (Nat.find some', k), here, Nat.zero_le _, fun k' runs q waits _ => Nat.find_min' some' ⟨k', runs, waits⟩⟩
  · exact ⟨none, fun k runs q waits => absurd ⟨q, k, runs, waits⟩ some'⟩

/-! ## Whom the card chooses -/

/-- A choice of the shipped code, as the specification names it. -/
def choice : scalar.card.Choice → Choice
  | .Queue _ _ => .queue
  | .Sender place _ => .sender place.val

/-- **`card::choose` is the choice of the card.** `first` is the first packet of the queue that may leave, and
    `front` says whether it is a control packet. The code takes this packet of the queue, or a sender that waits in a
    class that is not paused. -/
theorem choose_refines {P C : Type} {packet : P} {class' : C} {queue : Slice event.PayloadId × Slice event.PayloadId}
    {link : image.HostPfcState} {o : Option scalar.card.Choice} {senders : Nat}
    (packets : core.ops.function.Fn P event.PayloadId (core.result.Result image.PacketDescriptor scalar.ExecutionError))
    (classes : core.ops.function.Fn C (event.FlowId × image.PacketKind) (core.result.Result Usize scalar.ExecutionError))
    (sorted : Seated link) (host : ∀ k, ∀ p ∈ (card link).waiting k, p < senders) (round : link.next.val ≤ senders)
    (run : scalar.card.choose packets classes queue (some link) packet class' = ok (.Ok o)) :
    ∃ first, scalar.card.head packets classes queue link packet class' = ok (.Ok first) ∧
      (∀ front : Option Packet, (front = none ↔ first = none) →
        (∀ i payload d, first = some (i, payload) → packets.call packet payload = ok (.Ok d) →
          (front = some .control ↔ image.PacketKind.is_roce_control d.kind = ok true)) →
        o.map choice = (card link).choose senders (paused link) front) ∧
      (∀ i payload, o = some (.Queue i payload) → first = some (i, payload)) ∧
      ∀ place c, o = some (.Sender place c) → ∃ k : Class, c.val = k.val ∧ paused link k = false ∧
        place.val ∈ (card link).waiting k := by
  unfold scalar.card.choose at run
  dsimp only at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok first =>
  refine ⟨first, look, ?_⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨later, scan, run⟩ := bound run
  obtain ⟨l, reads, one⟩ := first_from_refines sorted scan
  -- A place that a scan found is that of a sender which may send.
  have found : ∀ {from' p r}, Found (some p) r → (card link).Scanned (paused link) from' r →
      ∃ k : Class, p.2.val = k.val ∧ paused link k = false ∧ p.1.val ∈ (card link).waiting k := by
    rintro from' ⟨p, c⟩ (_ | ⟨q, k⟩) reads part
    · cases reads
    · obtain ⟨rfl, eq⟩ := reads
      exact ⟨k, eq, part.1.1, part.1.2⟩
  have chosen : ∀ {all}, (card link).Scanned (paused link) 0 all → ∀ front, _ := fun two front =>
    CardSpec.Card.choose_scanned (front := front) host round one two
  have whole : ∃ all, (card link).Scanned (paused link) 0 all := by
    exact whole_scan ..
  match later, l, reads with
  | none, none, _ =>
    match first with
    | some (i, payload) =>
      dsimp only at run
      rw [show scalar.card.queued (some (i, payload)) = ok (some (.Queue i payload)) from rfl, bind_ok] at run
      cases same run
      obtain ⟨all, two⟩ := whole
      refine ⟨fun front none' _ => ?_, fun _ _ eq => ?_, fun _ _ eq => (by cases eq)⟩
      · rw [chosen two front]
        cases front with
        | none => exact absurd (none'.mp rfl) (by simp)
        | some _ => rfl
      · cases eq; rfl
    | none =>
      obtain ⟨sender, scan', run⟩ := bound run
      obtain ⟨all, reads', two⟩ := first_from_refines sorted scan'
      have value : ∀ front : Option Packet, (front = none ↔ (none : Option (Usize × event.PayloadId)) = none) → front = none :=
        fun _ none' => none'.mpr rfl
      match sender, all, reads' with
      | none, none, _ =>
        change ok (core.result.Result.Ok none) = ok (core.result.Result.Ok o) at run
        cases same run
        refine ⟨fun front none' _ => ?_, fun _ _ eq => (by cases eq), fun _ _ eq => (by cases eq)⟩
        rw [chosen two front, value front none']; rfl
      | some (p, c), some (q, k), reads' =>
        change ok (core.result.Result.Ok (some (scalar.card.Choice.Sender p c))) = ok (core.result.Result.Ok o) at run
        cases same run
        refine ⟨fun front none' _ => ?_, fun _ _ eq => (by cases eq), fun _ _ eq => ?_⟩
        · rw [chosen two front, value front none', ← reads'.1]; rfl
        · cases eq; exact found reads' two
  | some (p, c), some (q, k), reads =>
    obtain ⟨all, two⟩ := whole
    match first with
    | none =>
      change ok (core.result.Result.Ok (some (scalar.card.Choice.Sender p c))) = ok (core.result.Result.Ok o) at run
      cases same run
      refine ⟨fun front none' _ => ?_, fun _ _ eq => (by cases eq), fun _ _ eq => ?_⟩
      · rw [chosen two front, none'.mpr rfl, ← reads.1]; rfl
      · cases eq; exact found reads one
    | some (i, payload) =>
      dsimp only at run
      obtain ⟨r, asks, run⟩ := bound run
      cases r with
      | Err e => simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok d =>
      simp only [bind_ok] at run
      obtain ⟨control, kind, run⟩ := bound run
      have front' : ∀ front : Option Packet, (front = none ↔ (some (i, payload)) = none) →
          (∀ i' payload' d, some (i, payload) = some (i', payload') → packets.call packet payload' = ok (.Ok d) →
            (front = some .control ↔ image.PacketKind.is_roce_control d.kind = ok true)) →
          front = some (if control then .control else .plain) := by
        intro front none' kinds
        have := kinds i payload d rfl asks
        rw [kind] at this
        match front, control with
        | none, _ => exact absurd (none'.mp rfl) (by simp)
        | some .control, true | some .plain, false => rfl
        | some .control, false => exact absurd (this.mp rfl) (by simp)
        | some .plain, true => exact absurd (this.mpr rfl) (by simp)
      cases control with
      | true =>
        simp only [ite_true] at run
        rw [show scalar.card.queued (some (i, payload)) = ok (some (.Queue i payload)) from rfl, bind_ok] at run
        cases same run
        refine ⟨fun front none' kinds => ?_, fun _ _ eq => ?_, fun _ _ eq => (by cases eq)⟩
        · rw [chosen two front, front' front none' kinds]; rfl
        · cases eq; rfl
      | false =>
        change ok (core.result.Result.Ok (some (scalar.card.Choice.Sender p c))) = ok (core.result.Result.Ok o) at run
        cases same run
        refine ⟨fun front none' kinds => ?_, fun _ _ eq => (by cases eq), fun _ _ eq => ?_⟩
        · rw [chosen two front, front' front none' kinds, ← reads.1]; rfl
        · cases eq; exact found reads one

/-! ## A sender joins or leaves -/

/-- **`card::seat` lets the sender at `place` join the card or leave it**, in the class of its flow. -/
theorem seated {node : event.NodeId} {link : image.HostPfcState} {class' : U8} {place : Usize} {waits : Bool}
    {after : Option image.HostPfcState} (seats : Seated link)
    (run : scalar.card.seat node (some link) class' place waits = ok (.Ok (), after)) :
    ∃ inside : class'.val < 8, ∃ sets, after = some { link with waiting := sets } ∧ Seated { link with waiting := sets } ∧
      card { link with waiting := sets } =
        if waits then (card link).join ⟨class'.val, inside⟩ place.val else (card link).leave ⟨class'.val, inside⟩ place.val := by
  unfold scalar.card.seat at run
  dsimp only at run
  obtain ⟨i, cast, run⟩ := bound run
  cases same cast
  have is : (core.convert.num.FromUsizeU8.from class').val = class'.val := core.convert.num.FromUsizeU8.from_val_eq class'
  obtain ⟨⟨set, back⟩, index, run⟩ := bound run
  unfold Array.index_mut_usize at index
  obtain ⟨s, look, index⟩ := bound index
  have inside : class'.val < 8 := by
    rw [Array.index_usize, Array.getElem?_Usize_eq, is] at look
    cases here : link.waiting.val[class'.val]? with
    | none => simp [here] at look
    | some _ => simpa using (List.getElem?_eq_some_iff.mp here).1
  obtain rfl := indexed (by rw [is]; exact inside) look
  cases same index
  let k : Class := ⟨class'.val, inside⟩
  have old := seats _ (List.getElem_mem (l := link.waiting.val) (n := class'.val) (by simpa using inside))
  -- Any set with other places in this class.
  have put : ∀ {set' : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} {c : Card},
      (members set').Pairwise (· < ·) → c = ⟨Function.update (card link).waiting k (members set').toFinset, (card link).next⟩ →
      after = some { link with waiting := link.waiting.set (core.convert.num.FromUsizeU8.from class') set' } →
      ∃ sets, after = some { link with waiting := sets } ∧ Seated { link with waiting := sets } ∧
        card { link with waiting := sets } = c := by
    rintro set' c up rfl rfl
    refine ⟨_, rfl, fun s mem => ?_, ?_⟩
    · rw [Array.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      exacts [seats s mem, up]
    · refine Card.mk.injEq .. |>.mpr ⟨funext fun q => ?_, rfl⟩
      simp only [Array.set_val_eq, is, List.getElem_set]
      by_cases mine : q = k
      · subst mine; simp [k]
      · rw [Function.update_of_ne mine, ite_eq_right (fun eq => mine (Fin.ext eq.symm))]; rfl
  refine ⟨inside, ?_⟩
  cases waits with
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨⟨fresh, set'⟩, insert, run⟩ := bound run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (same run)
    simp only [is] at insert
    obtain ⟨up, mem⟩ := set_inserted insert old
    refine put up ?_ rfl
    unfold Card.join
    congr 2
    ext q; simp only [Finset.mem_insert, List.mem_toFinset, mem, card]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨⟨there, set'⟩, remove, run⟩ := bound run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (same run)
    simp only [is] at remove
    obtain ⟨up, mem⟩ := set_removed remove old
    refine put up ?_ rfl
    unfold Card.leave
    congr 2
    ext q; simp only [Finset.mem_erase, List.mem_toFinset, mem, card]

end DispatchProof.HostArm
