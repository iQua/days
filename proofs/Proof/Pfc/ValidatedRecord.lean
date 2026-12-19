import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control

abbrev LaneClass := U32 × U8
abbrev Address := NodeId × NodeId × LinkId
abbrev Command := Event × PfcHeader
abbrev Index (I : Type) := core.ops.function.Fn I Address (Option PfcIngressState)

/-- The assignments and the delivery time retained per lane and class. -/
def bits (v : Option PendingControls) := (v.map (fun p => p.assignments.val)).getD []
def deadline (v : Option PendingControls) := v.map PendingControls.last_ns

/-- Primitive `HashMap::entry(...).or_default()` contract. The caller
supplies neither a selected class nor the contents of an update. -/
structure Log {S : Type} (ops : Actions S) where
  atKey : S → LaneClass → Option PendingControls
  entry : ∀ s lane p row back, ops.entry s lane p = ok (row, back) →
    row.assignments.val = bits (atKey s (lane, p)) ∧
    ∀ value k, atKey (back value) k = if k = (lane, p) then some value else atKey s k

def address (a : Command) : Address :=
  (a.1.key.origin_node, a.1.target, a.2.controlled_link)

def Declared (table : Address → Option PfcIngressState) (a : Command) : Prop :=
  ∃ m, table (address a) = some m ∧ a.2.priority.val < 8 ∧
    (Admission.monitors m a.2.priority.val).xoff ≠ 0

def belongs (table : Address → Option PfcIngressState) (k : LaneClass) (a : Command) : Bool :=
  (table (address a)).any fun m =>
    decide (k = (m.control_channel_index, a.2.priority))

private theorem pushed {α : Type} (xs : alloc.vec.Vec α) (x : α) (out : alloc.vec.Vec α)
    (run : xs.push x = ok out) : out.val = xs.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at run
  split at run <;> simp_all
  simp [← run]

variable {I S : Type} {ops : Actions S} {index : Index I} {ctx : I}
  {initial final : S} (log : Log ops) {table : Address → Option PfcIngressState}

/-- Successful collection requires a declared controller and enabled
class. The exact assignment and event time update just that entry. -/
theorem recorded (a : Command) (lookup : index.call ctx (address a) = ok (table (address a)))
    (run : record index ops a.1 a.2 ctx initial = ok (.Ok (), final)) :
    Declared table a ∧ ∀ k,
      bits (log.atKey final k) = bits (log.atKey initial k) ++
        (if belongs table k a then [a.2.pause] else []) ∧
      deadline (log.atKey final k) =
        (if belongs table k a then some a.1.key.time_ns else deadline (log.atKey initial k)) := by
  rw [record] at run
  unfold address at lookup
  simp only [lookup, bind_ok, lift] at run
  cases found : table (address a) with
  | none =>
    unfold address at found
    simp [found] at run
  | some m =>
    have row := found
    unfold address at row
    simp only [row] at run
    obtain ⟨xoff, readSlot, run⟩ := bound run
    let p := core.convert.num.FromUsizeU8.from a.2.priority
    have pp : p.val = a.2.priority.val := by simp [p]
    change m.xoff_threshold_bytes.index_usize p = ok xoff at readSlot
    have range : p.val < 8 := by
      by_contra out
      have missing : m.xoff_threshold_bytes.val[p.val]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_lt out)
      simp only [Array.index_usize, Array.getElem?_Usize_eq, missing] at readSlot
      simp at readSlot
    rw [Admission.index_slot _ p range] at readSlot
    split at run
    · simp at run
    rename_i enabled
    refine ⟨⟨m, found, by omega, ?_⟩, ?_⟩
    · rw [← pp, Admission.monitor_at _ _ range]
      rwa [UScalar.eq_equiv, ← ok.injEq.mp readSlot] at enabled
    obtain ⟨⟨old, back⟩, entry, run⟩ := bound run
    obtain ⟨same, update⟩ := log.entry _ _ _ _ _ entry
    obtain ⟨new, append, run⟩ := bound run
    have more := pushed _ _ _ append
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    subst final
    intro k
    rw [update]
    by_cases eq : k = (m.control_channel_index, a.2.priority)
    · subst k
      simp [belongs, found, bits, deadline, more, same]
    · simp [belongs, found, eq]

/-- A trace of the real collection calls, one per PFC RemoteArrival in
the validated event order. No assumptions on freshness of a PAUSE,
alternation with RESUME or monotonicity of the assigned bit. -/
inductive Collected {I S : Type} (ops : Actions S) (index : Index I) (ctx : I) :
    S → List Command → S → Prop
  | nil (s : S) : Collected ops index ctx s [] s
  | cons {s mid out : S} {a : Command} {xs : List Command}
      (head : record index ops a.1 a.2 ctx s = ok (.Ok (), mid))
      (tail : Collected ops index ctx mid xs out) : Collected ops index ctx s (a :: xs) out

/-- Exact retained bits and deadline, preserving multiplicity. -/
theorem imported {xs : List Command}
    (lookup : ∀ a ∈ xs, index.call ctx (address a) = ok (table (address a)))
    (run : Collected ops index ctx initial xs final) :
    (∀ a ∈ xs, Declared table a) ∧ ∀ k,
      let selected := xs.filter (belongs table k)
      bits (log.atKey final k) =
        bits (log.atKey initial k) ++ selected.map (fun a => a.2.pause) ∧
      deadline (log.atKey final k) =
        selected.foldl (fun _ a => some a.1.key.time_ns) (deadline (log.atKey initial k)) := by
  induction run with
  | nil => simp
  | @cons s mid out a tail first rest ih =>
    obtain ⟨declared, change⟩ := recorded log a (lookup a (.head _)) first
    obtain ⟨all, grouped⟩ := ih (fun b hb => lookup b (.tail _ hb))
    refine ⟨?_, ?_⟩
    · simpa using And.intro declared all
    intro k
    obtain ⟨bs, last⟩ := change k
    obtain ⟨more, date⟩ := grouped k
    dsimp only at more date ⊢
    rw [more, date, bs, last, List.filter_cons]
    split <;> simp

/-- Every imported command on a lane precedes or ties its recorded
deadline. Origin freshness breaks ties with subsequent commands. -/
theorem through {xs : List Command} (a : Command) (k : LaneClass)
    (sorted : xs.Pairwise fun x y => x.1.key.time_ns.val ≤ y.1.key.time_ns.val)
    (lookup : ∀ a ∈ xs, index.call ctx (address a) = ok (table (address a)))
    (run : Collected ops index ctx initial xs final)
    (here : a ∈ xs) (onLane : belongs table k a) :
    ∃ t, deadline (log.atKey final k) = some t ∧ a.1.key.time_ns.val ≤ t.val := by
  have mem := List.mem_filter.mpr ⟨here, onLane⟩
  have timing := (imported log lookup run).2 k
  dsimp only at timing
  have order := List.Pairwise.filter (belongs table k) sorted
  rcases List.eq_nil_or_concat' (xs.filter (belongs table k)) with nil | ⟨front, b, endAt⟩
  · simp [nil] at mem
  rw [endAt] at mem order timing
  refine ⟨b.1.key.time_ns, ?_, ?_⟩
  · rw [timing.2, List.foldl_append]; rfl
  · rcases List.mem_append.mp mem with before | last
    · exact (List.pairwise_append.mp order).2.2 a before b (.head _)
    · rw [List.mem_singleton.mp last]

end PfcControl.Validated
