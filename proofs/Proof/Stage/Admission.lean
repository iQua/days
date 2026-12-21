import Proof.Stage.Feed

/-! The table search uses `find` on the hosts. For the stream iterator the
second field of each read is the ordered set's membership result. The host
index need not be dense and operation ids need not be consecutive. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.image

def operation : StageOperation → StageSpec.Operation
  | .Collective id => .collective id.val
  | .Compute id => .compute id.val

def group : StageRole → StageSpec.Operation
  | .Collective id => .collective id.collective_id.val
  | .Compute c => .compute c.compute_id.val

theorem group_key (role : StageRole) :
    ∃ key, validate.stages.operation role = ok key ∧ operation key = group role := by
  cases role <;> exact ⟨_, rfl, rfl⟩

private theorem before_trans {x y z : StageSpec.Operation}
    (a : StageSpec.Before x y) (b : StageSpec.Before y z) : StageSpec.Before x z := by
  cases x <;> cases y <;> cases z <;> simp_all [StageSpec.Before] <;> omega

def binding (x : StageStream × Bool) := (operation x.1.operation, x.1.stream.val)

def Keyed (known : StageSpec.Operation → Prop) (x : StageStream × Bool) : Prop :=
  x.2 = true ↔ known (operation x.1.operation)

private def Follows (prev : Option StageOperation) (xs : List (StageStream × Bool)) : Prop :=
  ∀ p, prev = some p → ∀ x ∈ xs, StageSpec.Before (operation p) (binding x).1

private theorem prepend {known : StageSpec.Operation → Prop} {p : Option StageOperation}
    {x : StageStream × Bool} {xs : List (StageStream × Bool)}
    (key : Keyed known x) (nonzero : x.1.stream.val ≠ 0) (existsKey : x.2 = true)
    (lt : ∀ a, p = some a → StageSpec.Before (operation a) (binding x).1)
    (tail : StageSpec.Bindings known (xs.map binding))
    (after : Follows (some x.1.operation) xs) :
    StageSpec.Bindings known ((x :: xs).map binding) ∧ Follows p (x :: xs) := by
  simp only [StageSpec.Bindings, List.map_cons, List.pairwise_cons, List.forall_mem_cons]
  refine ⟨⟨⟨?_, tail.1⟩, ⟨nonzero, key.mp existsKey⟩, tail.2⟩, ?_⟩
  · intro y mem
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
    exact after _ rfl z hz
  · intro a eq y mem
    rcases List.mem_cons.mp mem with rfl | hs
    · exact lt a eq
    · exact before_trans (lt a eq) (after _ rfl y hs)

/-- Index access after validation. The omitted table has no occupied
position, so a successful stage lookup always names a generator. -/
theorem stage_slot {α : Type} {slots : List (Option α)} {n i : Nat} {x : α}
    (shape : StageSpec.TableShape n slots.length (slots.any Option.isSome))
    (atSlot : slots[i]? = some (some x)) :
    i < n ∧ slots.length = n ∧ ∃ a, some a ∈ slots := by
  have bound := List.getElem?_eq_some_iff.mp atSlot
  obtain ⟨lt, _⟩ := bound
  rcases shape with absent | ⟨aligned, _⟩
  · omega
  exact ⟨aligned ▸ lt, aligned, x, List.mem_of_getElem? atSlot⟩

/-- The callback is the existential scan of the options. It need not run
for empty tables or when lengths disagree. -/
theorem canonical_table {S : Type} (scan : core.ops.function.FnOnce S Unit Bool)
    (n k : Usize) (s : S) (occupied : Bool) (read : scan.call_once s () = ok occupied) :
    image.canonical_stages scan n k s = ok true ↔
      StageSpec.TableShape n.val k.val occupied := by
  simp only [image.canonical_stages, UScalar.eq_equiv, show (0#usize).val = 0 from rfl,
    StageSpec.TableShape, read]
  split_ifs <;> simp_all

/-- A successful `find`-based rejection scan has no malformed host.
The predicate for each host is the live test above. -/
theorem stage_tables {H S : Type} (hosts : List H) (n k : H → Usize)
    (test occupied : H → Bool) (scan : core.ops.function.FnOnce S Unit Bool) (state : H → S)
    (read : ∀ h ∈ hosts, scan.call_once (state h) () = ok (occupied h))
    (ran : ∀ h ∈ hosts, image.canonical_stages scan (n h) (k h) (state h) = ok (test h))
    (accepted : hosts.find? (fun h => !test h) = none) :
    ∀ h ∈ hosts, StageSpec.TableShape (n h).val (k h).val (occupied h) := by
  intro h mem
  apply (canonical_table scan _ _ (state h) _ (read h mem)).mp
  rw [ran h mem]
  have good := List.find?_eq_none.mp accepted h mem
  simpa using good

private theorem before_ok (a b : StageOperation) (v : Bool)
    (ran : validate.stages.before a b = ok v) (yes : v = true) :
    StageSpec.Before (operation a) (operation b) := by
  subst v
  cases a <;> cases b <;>
    simp_all [operation, StageSpec.Before, validate.stages.before, UScalar.lt_equiv]

private theorem streams_loop {S : Type} (read : Feed S (StageStream × Bool))
    (known : StageSpec.Operation → Prop) (s : S) (prev : Option StageOperation)
    (xs : List (StageStream × Bool)) (feed : Reads read s xs)
    (lookup : ∀ x ∈ xs, Keyed known x)
    (ran : validate.stages.streams_loop read s prev = ok true) :
    StageSpec.Bindings known (xs.map binding) ∧ Follows prev xs := by
  induction xs generalizing s prev with
  | nil => simp [StageSpec.Bindings, Follows]
  | cons x xs ih =>
    obtain ⟨t, step, rest⟩ := feed
    obtain ⟨key, keys⟩ := List.forall_mem_cons.mp lookup
    rw [validate.stages.streams_loop.eq_def] at ran
    simp only [step, bind_ok, uncurry] at ran
    split at ran
    · simp at ran
    rename_i nonzero
    split at ran
    case isFalse => simp at ran
    rename_i yes
    have nz : x.1.stream.val ≠ 0 := fun h => nonzero ((UScalar.eq_equiv _ _).mpr h)
    cases prev with
    | none =>
      obtain ⟨tail, lt⟩ := ih t (some x.1.operation) rest keys ran
      exact prepend key nz yes (by simp) tail lt
    | some p =>
      obtain ⟨v, eq⟩ : ∃ v, validate.stages.before p x.1.operation = ok v := by
        cases p <;> cases a : x.1.operation <;> exact ⟨_, rfl⟩
      simp only [eq, bind_ok] at ran
      split at ran
      case isFalse => simp at ran
      rename_i lt
      obtain ⟨tail, after⟩ := ih t (some x.1.operation) rest keys ran
      refine prepend key nz yes ?_ tail after
      intro a same
      cases same
      exact before_ok _ _ _ eq lt

/-- All explicit streams are nonzero, refer to existing operations and
form a strict partial map, including across the collective/compute boundary. -/
theorem stage_streams {S : Type} (read : Feed S (StageStream × Bool))
    (known : StageSpec.Operation → Prop) (s : S) (xs : List (StageStream × Bool))
    (feed : Reads read s xs) (lookup : ∀ x ∈ xs, Keyed known x)
    (ran : validate.stages.streams read s = ok true) :
    StageSpec.Bindings known (xs.map binding) :=
  (streams_loop read known s none xs feed lookup ran).1

/-- Strict sortedness is the library contract of `is_sorted_by(<)`.
An out-of-bounds join yields an empty run and fails the minimum length. -/
theorem stage_join (n : U32) (len : Usize) (parents : List Nat) (ascending : Bool)
    (length : len.val = parents.length) (order : ascending = true ↔ parents.Pairwise (· < ·))
    (ran : validate.stages.join n len ascending = ok true) : StageSpec.Join n.val parents := by
  have cast : (UScalar.cast .Usize n).val = n.val := by
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt]
    have small := U32.le_max n
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  simp only [validate.stages.join, lift, bind_ok, ge_iff_le, UScalar.le_equiv,
    UScalar.eq_equiv, cast, length, show (2#u32).val = 2 from rfl] at ran
  split at ran
  case isFalse => simp at ran
  split at ran
  case isFalse => simp at ran
  exact ⟨by assumption, by assumption, order.mp (by simpa only [ok.injEq] using ran)⟩

end StageProof
