import Proof.Pfc.ScopeStrip
import Proof.Pfc.ScopeRoute

/-! Compose the extracted calls in the static deadlock scope check. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

variable {A D : Type} {row : Rows A} {edges : Adjacency A} {access : Counts D}
  {value : D → Raw → Nat} {vs : List Raw} {g : Graph} {e : A} {d : D}

/-- Link the two maps in the validator to the specification. Each
step records an actual call with raw descriptors and positions. Paths
are listed most recent first. The union is independent of that order. -/
inductive Declared {A D : Type} (edges : Adjacency A) (access : Counts D)
    (initial : A) (zero : D) : List Path → A → D → Prop where
  | start : Declared edges access initial zero [] initial zero
  | step {I P C : Type} {read : Iter I PacketDescriptor} {location : Position P}
      {ctx : P} {it : I} {packets : List PacketDescriptor} {pos : PayloadId → Usize}
      {lookup : core.ops.function.FnOnce C Unit Usize} {slot : C} {paths : List Path}
      {e e' : A} {d d' : D} {f : FlowDescriptor}
      (prior : Declared edges access initial zero paths e d)
      (scan : Enumerates read it packets)
      (get : ∀ p ∈ packets, location.call ctx p.id = ok (pos p.id))
      (bind : f.priority ≠ f.feedback_priority →
        lookup.call_once slot () = first read location it ctx)
      (run : declare edges access lookup e d f slot = ok (e', d')) :
      Declared edges access initial zero (description f (starts pos packets) :: paths) e' d'

variable {initial : A} {zero : D} {paths : List Path}

theorem Declared.stored (trace : Declared edges access initial zero paths e d)
    (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (blank : ∀ a ∈ vs, ∀ b, ¬row initial a b) (empty : ∀ b ∈ vs, value zero b = 0) :
    Stored vs row value e d (relation paths) := by
  induction trace with
  | start =>
    constructor
    · intro a ha b
      simp [blank a ha, relation]
    · intro b hb
      rw [empty _ hb]
      simp [incoming, relation]
  | @step _ _ _ _ _ _ _ packets pos lookup slot _ _ _ _ _ f prior scan get bind run ih =>
    obtain ⟨j, found, minimum⟩ := first_refines scan get
    obtain ⟨_, _, actual, out⟩ :=
      declare_refines adj cnt distinct fits ih f (read := lookup) (ctx := slot)
        (fun diff => ⟨j, (bind diff).trans found, minimum⟩)
    rw [actual, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact out.congr (fun a _ b _ => by simp [join, relation, Bool.or_comm])

/-- The caller enumerates the degree map and each adjacency set. It
supplies no ready vertices, counts, rankings or residual membership
beyond those reads. The returned boolean is the subset decision. -/
theorem validate_refines {R M I T : Type} {ops : Frontier R} {has : R → Raw → Prop}
    {r : R} {size : Usize} {scan : Iter M (Raw × Usize)} {it : M}
    {rows : List (Raw × Usize)} {read : Iter I Raw} {each : Outgoing T I} {t : T}
    (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs) (lib : SetOps ops has)
    (distinct : vs.Nodup) (length : vs.length = size.val)
    (blank : ∀ a ∈ vs, ∀ b, ¬row initial a b) (empty : ∀ b ∈ vs, value zero b = 0)
    (trace : Declared edges access initial zero paths e d)
    (noneReady : ∀ v, ¬has r v)
    (enumerated : Enumerates scan it rows)
    (present : ∀ v n, (v, n) ∈ rows ↔ v ∈ vs ∧ n.val = value d v)
    (neighbors : ∀ v ∈ vs, ∃ cursor targets, each.call t v = ok cursor ∧
      Enumerates read cursor targets ∧ targets.Nodup ∧ ∀ w, w ∈ targets ↔ row e v w) :
    ∃ start finish final, seed ops scan r it = ok start ∧
      strip read ops access each size start d t =
        ok (accepts (vs.map key) (relation paths), finish, final) ∧
      (accepts (vs.map key) (relation paths) ↔ Ranked (vs.map key) (relation paths)) ∧
      ∀ v ∈ vs, value final v ≠ 0 ↔ Blocked vs (relation paths) v := by
  have bound : vs.length ≤ Usize.max := by rw [length]; scalar_tac
  have stored := trace.stored adj cnt distinct bound blank empty
  have links : Adjacent read each t vs (relation paths) := by
    intro v hv
    obtain ⟨cursor, targets, call, out, once, listed⟩ := neighbors v hv
    exact ⟨cursor, targets, call, out, once, fun w => (listed w).trans (stored.arcs v hv w)⟩
  obtain ⟨start, seeded, available⟩ :=
    seed_refines (g := relation paths) (vs := vs) lib r noneReady enumerated
      (fun v n => (present v n).trans (and_congr_right fun hv => by rw [stored.count v hv]))
  obtain ⟨finish, final, removed, verdict, rejected⟩ :=
    strip_refines lib cnt links distinct stored.count available length
  exact ⟨start, finish, final, seeded, removed, verdict, rejected⟩

end PfcControl.Scope
