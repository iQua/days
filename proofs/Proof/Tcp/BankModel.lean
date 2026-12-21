import Proof.Tcp.Image
import Proof.Tcp.MapModel

/-! Constructive instances of the flow-map and iterator contracts. -/

namespace TcpProof.Bank.Model

open Aeneas Aeneas.Std Result RustTime Ledger

abbrev Table := List (Flow × MapModel.Model)

def read : Table → Flow → Option MapModel.Model
  | [], _ => none
  | (k, v) :: l, g => if g = k then some v else read l g

def erase (l : Table) (f : Flow) : Table := l.filter (fun e => decide (e.1 ≠ f))

def write (l : Table) (f : Flow) (v : Option MapModel.Model) : Table :=
  match v with
  | none => erase l f
  | some q => (f, q) :: erase l f

theorem removed (l : Table) (f : Flow) : read (erase l f) = put (read l) f none := by
  funext g
  induction l with
  | nil => simp [erase, read, put]
  | cons e l ih =>
    rcases e with ⟨k,v⟩
    unfold erase put at *
    by_cases a : k = f
    · subst k
      by_cases b : g = f <;>
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, ih, read, b]
      simpa only [b, ↓reduceIte] using ih
    · have yes : decide (k ≠ f) = true := decide_eq_true a
      by_cases b : g = k
      · subst g
        simp only [List.filter_cons, yes, ↓reduceIte, read, a]
      · simp only [List.filter_cons, yes, ↓reduceIte, read, b, ih]

theorem written (l : Table) (f : Flow) (v : Option MapModel.Model) :
    read (write l f v) = put (read l) f v := by
  cases v with
  | none => exact removed l f
  | some q =>
    funext g
    by_cases eq : g = f <;> simp [write, read, removed, put, eq]

def ops : tcp_ledger.Flows Table MapModel.Model where
  SegmentsInst := MapModel.ops
  new := ok []
  is_empty l := ok l.isEmpty
  queue l f := ok (read l f)
  queue_mut l f := ok (read l f, write l f)
  queue_or_default l f := ok ((read l f).getD MapModel.empty, fun v => write l f (some v))
  remove_flow l f := ok (erase l f)

theorem contract : Contract ops MapModel.view read where
  inner := MapModel.contract
  new := ⟨[], rfl, fun _ => rfl⟩
  is_empty l := by
    refine ⟨_, rfl, ?_⟩
    cases l with
    | nil => simp [read]
    | cons e l =>
      have ex : read (e :: l) e.1 = some e.2 := by simp [read]
      simp [show ¬∀ f, read (e :: l) f = none from fun h => by simpa [ex] using h e.1]
  get _ _ := rfl
  borrow l f := ⟨_, rfl, fun v _ => written l f v⟩
  create l f := by
    refine ⟨_, _, rfl, ?_, fun v => written l f (some v)⟩
    simp only [content]
    cases read l f <;> rfl
  erase l f := ⟨_, rfl, removed l f⟩

def iterator (α : Type) : Next (List α) α where
  FnOnceInst := ⟨fun l _ => ok l.head?⟩
  call_mut l _ := ok (l.head?, l.tail)

theorem reads {α : Type} (xs : List α) : Reads (iterator α) xs xs := by
  induction xs with
  | nil => exact Reads.nil rfl
  | cons x xs ih => exact Reads.cons rfl ih

/-- A whole image in packet-table and owner/generator order. No premises
about conflicts, admission or nonempty flows. -/
theorem seed (ps : List D) (owners : List (List Generator)) :
    ∃ r, tcp_ledger.seed ops (iterator D) (iterator Generator) ps owners.flatten = ok r ∧
      seeded ps owners.flatten = imported MapModel.view read r :=
  seed_image contract (reads _) (reads _)

end TcpProof.Bank.Model
