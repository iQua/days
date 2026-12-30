import Proof.Round.Code.Process

/-! # What a worker has while it runs

`Seats` is `Holds` without the buffers. It is true between two processes of a round, when the batches have messages. The index has the least
time of each LP: `update` after the LP ran, `lower` when an event comes for it. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)
open HorizonProof (Valid slots entries)

variable {H M A : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {S : Bool}

/-! ## The index -/

/-- The least time of an LP in the index. -/
def least (x : HorizonProof.Index) (s : Nat) : Option Nat := (entries x s).map (·.1.val)

/-- `update` writes the least time of one LP. -/
theorem updated {x y : HorizonProof.Index} {slot : Usize} {node : event.NodeId} {next : Option event.EventKey} {i j : U64} (valid : Valid x)
    (run : cpu.OwnerFrontierIndex.update x slot node next i = ok (.Ok (), y, j)) :
    Valid y ∧ slots y = slots x ∧ ∀ s, least y s = if s = slot.val then next.map (·.time_ns.val) else least x s := by
  obtain ⟨r, y', j', run', valid', size, is⟩ := HorizonProof.update_refines valid slot node next i
  cases same (run.symm.trans run')
  split at is
  · refine ⟨valid', size, fun s => ?_⟩
    unfold least
    rw [is.2, Function.update_apply]
    split
    · cases next <;> rfl
    · rfl
  · cases is.1

/-- `lower` writes the time of a new event of one LP if it is less. -/
theorem lowered {x y : HorizonProof.Index} {slot : Usize} {node : event.NodeId} {key : event.EventKey} {i j : U64} (valid : Valid x)
    (run : cpu.OwnerFrontierIndex.lower x slot node key i = ok (.Ok (), y, j)) :
    Valid y ∧ slots y = slots x ∧ ∀ s, least y s =
      if s = slot.val then some (((least x s).map (min · key.time_ns.val)).getD key.time_ns.val) else least x s := by
  have set (run : cpu.OwnerFrontierIndex.update x slot node (some key) i = ok (.Ok (), y, j))
      (first : ∀ t, least x slot.val = some t → key.time_ns.val ≤ t) :
      Valid y ∧ slots y = slots x ∧ ∀ s, least y s =
        if s = slot.val then some (((least x s).map (min · key.time_ns.val)).getD key.time_ns.val) else least x s := by
    obtain ⟨valid', size, is⟩ := updated valid run
    refine ⟨valid', size, fun s => ?_⟩
    rw [is]
    split
    · next eq =>
      subst eq
      cases had : least x slot.val with
      | none => rfl
      | some t => simp only [Option.map_some, Option.getD_some]; rw [Nat.min_eq_right (first t had)]
    · rfl
  -- the entry that `index_slot` names, if there is one
  have entry {q : Usize} (there : x.index_slot.val[slot.val]? = some q) :
      (∀ t, least x slot.val = some t → ∃ e, x.heap.val[q.val]? = some e ∧ e.time_ns.val = t) ∧
        ∀ e, x.heap.val[q.val]? = some e → least x slot.val = some e.time_ns.val := by
    have inside : slot.val < x.active.val.length := by
      have := (List.getElem?_eq_some_iff.mp there).1
      rw [valid.active, ← valid.places]; exact this
    cases on : x.active.val[slot.val]'inside with
    | false =>
      have off : x.active.val[slot.val]? = some false := by rw [List.getElem?_eq_getElem inside, on]
      have q_is := valid.bare _ off
      rw [there] at q_is
      cases q_is
      have out : x.heap.val.length ≤ cpu.NO_INDEX_SLOT.val := by
        have := x.heap.property
        have : cpu.NO_INDEX_SLOT.val = Usize.max := by unfold cpu.NO_INDEX_SLOT; rfl
        simp_all
      have none' : least x slot.val = none := by
        unfold least
        rw [HorizonProof.entries_none]; · rfl
        intro e mem is
        obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
        have := (valid.placed i e get).1
        rw [is, off] at this; cases this
      exact ⟨fun t is => (by rw [none'] at is; cases is), fun e get => by rw [List.getElem?_eq_none out] at get; cases get⟩
    | true =>
      obtain ⟨e, mem, is⟩ := valid.live slot.val (by rw [List.getElem?_eq_getElem inside, on])
      obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_, q', at', isI⟩ := valid.placed i e get
      rw [is, there] at at'; cases at'
      have has : least x slot.val = some e.time_ns.val := by unfold least; rw [← is, valid.entry mem]; rfl
      rw [has, isI]
      exact ⟨fun t eq => ⟨e, get, Option.some.inj eq⟩, fun f get' => by rw [get] at get'; cases get'; rfl⟩
  unfold cpu.OwnerFrontierIndex.lower at run
  dsimp only at run
  split at run
  · obtain ⟨q, there, run⟩ := bound run
    have there := read_is there
    split at run
    · obtain ⟨e, here, run⟩ := bound run
      have here := read_is here
      split at run
      · next before =>
        obtain ⟨n, _, run⟩ := bound run
        cases same run
        refine ⟨valid, rfl, fun s => ?_⟩
        split
        · next eq =>
          subst eq
          rw [(entry there).2 e here]
          simp only [Option.map_some, Option.getD_some]
          rw [Nat.min_eq_left ((UScalar.le_equiv _ _).mp before)]
        · rfl
      · next after =>
        refine set run fun t is => ?_
        obtain ⟨f, get, eq⟩ := (entry there).1 t is
        rw [here] at get; cases get
        have := (UScalar.le_equiv e.time_ns key.time_ns).not.mp after
        omega
    · next out =>
      refine set run fun t is => ?_
      obtain ⟨f, get, eq⟩ := (entry there).1 t is
      have := (List.getElem?_eq_some_iff.mp get).1
      simp at out; omega
  · next out =>
    refine set run fun t is => ?_
    obtain ⟨e, mem, eq⟩ : ∃ e ∈ x.heap.val, e.owner_slot.val = slot.val := by
      by_contra no
      rw [least, HorizonProof.entries_none fun e mem is => no ⟨e, mem, is⟩] at is; cases is
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_, q, at', _⟩ := valid.placed i e get
    have := (List.getElem?_eq_some_iff.mp at').1
    simp at out; omega

/-- The least time after an insert. -/
theorem insert_head {e : Event} {es : List Event} (order : Ordered es) :
    (insertEvent e es).head?.map (·.key.timeNs) = some (((es.head?.map (·.key.timeNs)).map (min · e.key.timeNs)).getD e.key.timeNs) := by
  cases es with
  | nil => rfl
  | cons f es =>
    rw [insertEvent]
    split
    · next le => simp only [List.head?_cons, Option.map_some, Option.getD_some]; rw [Nat.min_eq_right (time_le le)]
    · next gt =>
      have := time_le ((EventKey.le_total f.key e.key).resolve_right gt)
      simp only [List.head?_cons, Option.map_some, Option.getD_some]; rw [Nat.min_eq_left this]

/-! ## The LPs -/

/-- What the worker has for its LPs, whatever its batches and buffers have. -/
structure Seats (c : Containers H M A) (p : cpu.StaticPlacement) (w : cpu.rounds.Worker H M) (x : Node → Seat) (pin : Node → Nat → Prop) : Prop where
  lps : ∀ (s : Usize) lp, w.lps.val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (w.worker, s)) ∧
    (x lp.node).state = lp.transitions ∧ Lists c lp.futures (x lp.node).events ∧ (∀ q : event.PayloadId, pin lp.node q.val ↔ q ∈ lp.pinned_packets.entries) ∧
    least w.index s.val = (x lp.node).events.head?.map (·.key.timeNs)
  index : Valid w.index ∧ slots w.index = w.lps.val.length

theorem holds_iff {w : cpu.rounds.Worker H M} {x pin} : Holds c p w x pin ↔ Seats c p w x pin ∧ Empty w.buffers ∧
    ∀ b ∈ w.outgoing.batches.val ++ w.outgoing.spare.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = [] :=
  ⟨fun h => ⟨⟨h.lps, h.index⟩, h.buffers, h.outgoing⟩, fun ⟨a, b, c⟩ => ⟨a.lps, a.index, b, c⟩⟩

/-- Two slots have two LPs. -/
theorem Seats.once {w : cpu.rounds.Worker H M} {x pin} (X : Seats c p w x pin) {s t : Usize} {a b : cpu.CpuLp H M}
    (ha : w.lps.val[s.val]? = some a) (hb : w.lps.val[t.val]? = some b) (is : a.node.id = b.node.id) : s = t := by
  have one := (X.lps s a ha).1
  rw [is, (X.lps t b hb).1] at one
  cases same one; rfl

/-- The slot of an LP as a number of the machine. -/
theorem slot_of {w : cpu.rounds.Worker H M} {lp : cpu.CpuLp H M} (mem : lp ∈ w.lps.val) : ∃ s : Usize, w.lps.val[s.val]? = some lp := by
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
  have inside := (List.getElem?_eq_some_iff.mp get).1
  have small := w.lps.property
  exact ⟨Usize.ofNatCore i (by scalar_tac), by simpa using get⟩

noncomputable instance : DecidableEq Node := Classical.decEq _

/-- The worker changes one LP. -/
noncomputable def put (x : Node → Seat) (n : Node) (y : Seat) : Node → Seat := Function.update x n y

theorem put_self {x : Node → Seat} {n : Node} {y : Seat} : put x n y n = y := Function.update_self ..
theorem put_other {x : Node → Seat} {n m : Node} {y : Seat} (ne : m ≠ n) : put x n y m = x m := Function.update_of_ne ne ..

/-- **The worker has the rest as before after it changed the LP in one slot.** -/
theorem Seats.set {w w' : cpu.rounds.Worker H M} {x pin} (X : Seats c p w x pin) {s : Usize} {lp lp' : cpu.CpuLp H M} (here : w.lps.val[s.val]? = some lp)
    (stay : Stay lp lp') {y : Seat} (state : y.state = lp'.transitions) (lists : Lists c lp'.futures y.events)
    (worker : w'.worker = w.worker) (lps : w'.lps.val = w.lps.val.set s.val lp') (valid : Valid w'.index) (size : slots w'.index = slots w.index)
    (index : ∀ t, least w'.index t = if t = s.val then y.events.head?.map (·.key.timeNs) else least w.index t) : Seats c p w' (put x lp.node y) pin := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  refine ⟨fun t lq at' => ?_, valid, by rw [size, X.index.2, lps, List.length_set]⟩
  rw [lps] at at'
  rw [index, worker]
  by_cases is : t = s
  · subst is
    rw [List.getElem?_set_self inside] at at'
    cases at'
    obtain ⟨own, _, _, pins, _⟩ := X.lps t lp here
    rw [stay.1, put_self, ite_eq_left rfl]
    exact ⟨own, state, lists, fun q => by rw [stay.2]; exact pins q, rfl⟩
  · have ne : s.val ≠ t.val := fun eq => is (UScalar.eq_of_val_eq eq.symm)
    rw [List.getElem?_set_ne ne] at at'
    rw [ite_eq_right (Ne.symm ne), put_other fun eq => is (X.once at' here (by rw [eq]))]
    exact X.lps t lq at'

theorem nodes_set {l : List (cpu.CpuLp H M)} {s : Nat} {lp lp' : cpu.CpuLp H M} (here : l[s]? = some lp) (stay : Stay lp lp') :
    (l.set s lp').map (·.node) = l.map (·.node) := by
  rw [List.map_set, stay.1, set_same (by rw [List.getElem?_map, here]; rfl)]

end RoundCode
