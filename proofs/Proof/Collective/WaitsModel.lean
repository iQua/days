import Proof.Collective.DependencySpec

/-! The waits as the shipped walk builds them: a skip set `S` (the dependent's own list), which
the zero-send inheritance does not take again, and insertion folds with and without
deduplication. `local_iff` and `inbound_iff` show that the walk's sets are the specification's. -/

namespace DependencySpec

open CollectiveSpec

/-- `Local` with every group named in `S` left out. -/
inductive LocalS (P : Plan) (S : List String) : Group → Nat → Key → Prop
  | compute {g q h} : ListedAt P g q h → q.name ∉ S → q.kind = .compute →
      LocalS P S g h (.compute q.name (rankOf q h))
  | sent {g q h C k} : ListedAt P g q h → q.name ∉ S → q.kind = .collective C →
      k ∈ sentAt q.name C (rankOf q h) → LocalS P S g h k
  | release {g q h C k} : ListedAt P g q h → q.name ∉ S → q.kind = .collective C →
      silent C (rankOf q h) → LocalS P S q h k → LocalS P S g h k

/-- `Inbound` with every group named in `S` left out. -/
inductive InboundS (P : Plan) (S : List String) : Group → Nat → Key × Nat → Prop
  | received {g q h C m} : ListedAt P g q h → q.name ∉ S → q.kind = .collective C →
      m ∈ receivedAt q.name C (rankOf q h) → InboundS P S g h m
  | release {g q h C m} : ListedAt P g q h → q.name ∉ S → q.kind = .collective C →
      silent C (rankOf q h) → InboundS P S q h m → InboundS P S g h m

/-- What one listed group `q` contributes at `h` to a dependent whose own list is `S`: its own
stage or final sends, and, at a rank that sends nothing, its release without `S`. -/
def ContribL (P : Plan) (S : List String) (q : Group) (h : Nat) (k : Key) : Prop :=
  (q.kind = .compute ∧ k = .compute q.name (rankOf q h)) ∨
  (∃ C, q.kind = .collective C ∧ (k ∈ sentAt q.name C (rankOf q h) ∨
    (silent C (rankOf q h) ∧ LocalS P S q h k)))

def ContribI (P : Plan) (S : List String) (q : Group) (h : Nat) (m : Key × Nat) : Prop :=
  ∃ C, q.kind = .collective C ∧ (m ∈ receivedAt q.name C (rankOf q h) ∨
    (silent C (rankOf q h) ∧ InboundS P S q h m))

theorem localS_local {P : Plan} {S : List String} {g : Group} {h : Nat} {k : Key}
    (hl : LocalS P S g h k) : Local P g h k := by
  induction hl with
  | compute hq _ hc => exact .compute hq hc
  | sent hq _ hc hk => exact .sent hq hc hk
  | release hq _ hc hs _ ih => exact .release hq hc hs ih

theorem inboundS_inbound {P : Plan} {S : List String} {g : Group} {h : Nat} {m : Key × Nat}
    (hl : InboundS P S g h m) : Inbound P g h m := by
  induction hl with
  | received hq _ hc hk => exact .received hq hc hk
  | release hq _ hc hs _ ih => exact .release hq hc hs ih

/-- A key of `g`'s waits at `h` is either outside the groups `g'` lists at `h` that `S` names,
or comes from one of them. -/
theorem local_split {P : Plan} {g0 : Group} {h : Nat} :
    ∀ {g k}, Local P g h k → LocalS P g0.after g h k ∨
      ∃ q, ListedAt P g0 q h ∧ ContribL P g0.after q h k := by
  intro g k hl
  induction hl with
  | @compute g q h hq hc =>
    by_cases hs : q.name ∈ g0.after
    · right; exact ⟨q, ⟨hs, hq.2.1, hq.2.2⟩, Or.inl ⟨hc, rfl⟩⟩
    · left; exact .compute hq hs hc
  | @sent g q h C k hq hc hk =>
    by_cases hs : q.name ∈ g0.after
    · right; exact ⟨q, ⟨hs, hq.2.1, hq.2.2⟩, Or.inr ⟨C, hc, Or.inl hk⟩⟩
    · left; exact .sent hq hs hc hk
  | @release g q h C k hq hc hsil _ ih =>
    by_cases hs : q.name ∈ g0.after
    · rcases ih with ih | ih
      · right; exact ⟨q, ⟨hs, hq.2.1, hq.2.2⟩, Or.inr ⟨C, hc, Or.inr ⟨hsil, ih⟩⟩⟩
      · right; exact ih
    · rcases ih with ih | ih
      · left; exact .release hq hs hc hsil ih
      · right; exact ih

theorem inbound_split {P : Plan} {g0 : Group} {h : Nat} :
    ∀ {g m}, Inbound P g h m → InboundS P g0.after g h m ∨
      ∃ q, ListedAt P g0 q h ∧ ContribI P g0.after q h m := by
  intro g m hl
  induction hl with
  | @received g q h C m hq hc hk =>
    by_cases hs : q.name ∈ g0.after
    · right; exact ⟨q, ⟨hs, hq.2.1, hq.2.2⟩, ⟨C, hc, Or.inl hk⟩⟩
    · left; exact .received hq hs hc hk
  | @release g q h C m hq hc hsil _ ih =>
    by_cases hs : q.name ∈ g0.after
    · rcases ih with ih | ih
      · right; exact ⟨q, ⟨hs, hq.2.1, hq.2.2⟩, ⟨C, hc, Or.inr ⟨hsil, ih⟩⟩⟩
      · right; exact ih
    · rcases ih with ih | ih
      · left; exact .release hq hs hc hsil ih
      · right; exact ih

/-- **The walk's local set is the specification's.** The dependent's waits at `h` are the
contributions of the groups it lists there, each computed without the dependent's own list. -/
theorem local_iff (P : Plan) (g : Group) (h : Nat) (k : Key) :
    Local P g h k ↔ ∃ q, ListedAt P g q h ∧ ContribL P g.after q h k := by
  constructor
  · intro hl
    rcases local_split (g0 := g) hl with hs | hs
    · -- `S` names every group `g` lists, so a restricted derivation from `g` is impossible.
      exfalso
      cases hs with
      | compute hq hn _ => exact hn hq.1
      | sent hq hn _ _ => exact hn hq.1
      | release hq hn _ _ _ => exact hn hq.1
    · exact hs
  · rintro ⟨q, hq, hc⟩
    rcases hc with ⟨hc, rfl⟩ | ⟨C, hc, hk | ⟨hsil, hk⟩⟩
    · exact .compute hq hc
    · exact .sent hq hc hk
    · exact .release hq hc hsil (localS_local hk)

theorem inbound_iff (P : Plan) (g : Group) (h : Nat) (m : Key × Nat) :
    Inbound P g h m ↔ ∃ q, ListedAt P g q h ∧ ContribI P g.after q h m := by
  constructor
  · intro hl
    rcases inbound_split (g0 := g) hl with hs | hs
    · exfalso
      cases hs with
      | received hq hn _ _ => exact hn hq.1
      | release hq hn _ _ _ => exact hn hq.1
    · exact hs
  · rintro ⟨q, hq, C, hc, hk | ⟨hsil, hk⟩⟩
    · exact .received hq hc hk
    · exact .release hq hc hsil (inboundS_inbound hk)

/-- The restricted sets unfold one level: the contributions of the listed groups outside `S`. -/
theorem localS_iff (P : Plan) (S : List String) (g : Group) (h : Nat) (k : Key) :
    LocalS P S g h k ↔ ∃ q, ListedAt P g q h ∧ q.name ∉ S ∧ ContribL P S q h k := by
  constructor
  · intro hl
    cases hl with
    | compute hq hs hc => exact ⟨_, hq, hs, Or.inl ⟨hc, rfl⟩⟩
    | sent hq hs hc hk => exact ⟨_, hq, hs, Or.inr ⟨_, hc, Or.inl hk⟩⟩
    | release hq hs hc hsil hk => exact ⟨_, hq, hs, Or.inr ⟨_, hc, Or.inr ⟨hsil, hk⟩⟩⟩
  · rintro ⟨q, hq, hs, ⟨hc, rfl⟩ | ⟨C, hc, hk | ⟨hsil, hk⟩⟩⟩
    · exact .compute hq hs hc
    · exact .sent hq hs hc hk
    · exact .release hq hs hc hsil hk

theorem inboundS_iff (P : Plan) (S : List String) (g : Group) (h : Nat) (m : Key × Nat) :
    InboundS P S g h m ↔ ∃ q, ListedAt P g q h ∧ q.name ∉ S ∧ ContribI P S q h m := by
  constructor
  · intro hl
    cases hl with
    | received hq hs hc hk => exact ⟨_, hq, hs, _, hc, Or.inl hk⟩
    | release hq hs hc hsil hk => exact ⟨_, hq, hs, _, hc, Or.inr ⟨hsil, hk⟩⟩
  · rintro ⟨q, hq, hs, C, hc, hk | ⟨hsil, hk⟩⟩
    · exact .received hq hs hc hk
    · exact .release hq hs hc hsil hk

end DependencySpec
