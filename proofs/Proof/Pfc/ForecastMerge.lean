import Proof.Pfc.ForecastContribution

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.validate.pfc.forecast

/-- All directed opportunities selected by the unfiltered ordinary
route index. No counting order or merge algorithm enters this view. -/
def Motion.traffic (v : Motion) (link : LinkId) (data replies : List Usize) : List Traffic :=
  (data.flatMap fun i => v.rows link i true) ++
  (replies.flatMap fun i => v.rows link i false)

def Motion.pair (v : Motion) (link : LinkId) (key : Usize) (f r : Bool) : List Traffic :=
  (if f then v.rows link key true else []) ++ (if r then v.rows link key false else [])

variable {xs ys : Slice Usize} {i j key : Usize} {f r : Bool}

theorem exhausted (run : entering xs ys i j = ok none) :
    i.val = xs.val.length ∧ j.val = ys.val.length := by
  simp only [entering, UScalar.eq_equiv, Slice.len_val, Slice.length] at run
  split at run
  · split at run
    · exact ⟨by assumption, by assumption⟩
    obtain ⟨_, _, rest⟩ := bound run
    simp at rest
  · split at run
    · obtain ⟨_, _, rest⟩ := bound run
      simp at rest
    · obtain ⟨_, _, rest⟩ := bound run
      obtain ⟨_, _, rest⟩ := bound rest
      simp [lift] at rest

theorem selected (run : entering xs ys i j = ok (some (key, f, r))) :
    (f ∨ r) ∧ (f → xs.val[i.val]? = some key) ∧ (r → ys.val[j.val]? = some key) := by
  simp only [entering] at run
  split at run
  · split at run
    · simp at run
    obtain ⟨k, index, rest⟩ := bound run
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at rest
    rw [← rest.1, ← rest.2.1, ← rest.2.2]
    simp [read index]
  · split at run
    · obtain ⟨k, index, rest⟩ := bound run
      simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at rest
      rw [← rest.1, ← rest.2.1, ← rest.2.2]
      simp [read index]
    · obtain ⟨a, left, rest⟩ := bound run
      obtain ⟨b, right, rest⟩ := bound rest
      simp only [lift, bind_ok, ok.injEq, Option.some.injEq, Prod.mk.injEq] at rest
      rw [← rest.1, ← rest.2.1, ← rest.2.2, read left, read right]
      simp only [Option.some.injEq, UScalar.le_equiv, decide_eq_true_eq, UScalar.eq_equiv,
        core.cmp.impls.OrdUsize.min_val]
      omega

def advance (i : Usize) (use : Bool) (next : Usize) : Prop :=
  next.val = if use then i.val + 1 else i.val

theorem partition {next : Usize} (yes : f → xs.val[i.val]? = some key)
    (step : advance i f next) :
    xs.val.drop i.val = (if f then [key] else []) ++ xs.val.drop next.val ∧
    xs.val.length - next.val + (if f then 1 else 0) = xs.val.length - i.val := by
  rw [step]
  cases f
  · simp
  · obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp (yes rfl)
    rw [List.drop_eq_getElem_cons h, eq]
    simp
    omega

@[simp] theorem touches_nil (p : Nat) : ¬touches [] p := by simp [touches]

theorem touches_append (xs ys : List Traffic) (p : Nat) :
    touches (xs ++ ys) p ↔ touches xs p ∨ touches ys p := by
  simp only [touches, List.mem_append, or_and_right, exists_or]

/-- The two lists are merged for the Rust overflow diagnostics. Charge
and membership are independent of that order, even for equal indices. -/
theorem separated {left right : Usize} (v : Motion) (link : LinkId) (x : Admission.Counters)
    (takeData : f → xs.val[i.val]? = some key) (takeReply : r → ys.val[j.val]? = some key)
    (forward : advance i f left) (reverse : advance j r right) :
    let all := v.traffic link (xs.val.drop i.val) (ys.val.drop j.val)
    let head := v.pair link key f r
    let tail := v.traffic link (xs.val.drop left.val) (ys.val.drop right.val)
    charge x all = charge x head + charge x tail ∧
    ∀ p, touches all p ↔ touches head p ∨ touches tail p := by
  dsimp only
  rw [(partition takeData forward).1, (partition takeReply reverse).1]
  cases f <;> cases r <;>
    simp [Motion.traffic, Motion.pair, touches_append, or_assoc, or_comm, or_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end PfcControl.Validated.Forecast
