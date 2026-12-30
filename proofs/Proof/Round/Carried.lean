import Proof.Round.Whole
import Proof.Local.RowsAhead
import Proof.Local.RowsPart
import Proof.Local.State

/-! # The SACK blocks of one round

The serial engine has the blocks of an ACK at the next LP as soon as the ACK leaves. `Carried` says that the rows on their way are those of the messages that are
sent and not merged yet. `Passed` says what the call itself does: it hands over the blocks of the ACK that one of its events brings to another LP. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.HostArm.SackTable (carries)
open DispatchProof.SwitchArm (packets)

variable {R : Owed} {net : image.SimulationImage} {n t u : Node} {q : event.PayloadId} {o : image.SackReply}

/-- The blocks of one ACK, with its target and its number. -/
abbrev Row := event.NodeId × event.PayloadId × image.SackReply
def Mail.row (f : Mail) : Option Row := f.option.map fun o => (f.event.target, f.event.payload, o)

/-- **The rows on their way are the rows `ms`**, one for each packet. -/
structure Carried (net : image.SimulationImage) (R : Owed) (ms : List Row) : Prop where
  once : ms.Pairwise fun a b => ¬(a.1 = b.1 ∧ a.2.1 = b.2.1)
  due : ∀ a ∈ ms, ∃ t ∈ net.nodes.val, t.id = a.1 ∧ R.at t a.2.1.val = some a.2.2
  host : ∀ i q o, R.host i q = some o → ∃ t ∈ net.nodes.val, t.kind = .Host ∧ (home t).val = i ∧ ∃ p : event.PayloadId, p.val = q ∧ (t.id, p, o) ∈ ms
  port : ∀ i q o, R.port i q = some o → ∃ t ∈ net.nodes.val, t.kind = .Switch ∧ (home t).val = i ∧ ∃ p : event.PayloadId, p.val = q ∧ (t.id, p, o) ∈ ms

theorem Carried.nil : Carried net Owed.none [] := ⟨.nil, fun _ no => absurd no List.not_mem_nil, nofun, nofun⟩

theorem Carried.perm {ms ms' : List Row} (C : Carried net R ms) (same : ms.Perm ms') : Carried net R ms' where
  once := (same.pairwise_iff fun h no => h ⟨no.1.symm, no.2.symm⟩).mp C.once
  due a mem := C.due a (same.mem_iff.mpr mem)
  host i q o is := by obtain ⟨t, mem, kind, at', p, eq, inside⟩ := C.host i q o is; exact ⟨t, mem, kind, at', p, eq, same.mem_iff.mp inside⟩
  port i q o is := by obtain ⟨t, mem, kind, at', p, eq, inside⟩ := C.port i q o is; exact ⟨t, mem, kind, at', p, eq, same.mem_iff.mp inside⟩

/-- Without a message no row is on its way. -/
theorem Carried.over (C : Carried net R []) : R = Owed.none := by
  obtain ⟨host, port⟩ := R
  have one : host = fun _ _ => none := funext fun i => funext fun q => by
    by_contra no
    obtain ⟨o, is⟩ := Option.ne_none_iff_exists'.mp no
    obtain ⟨_, _, _, _, _, _, no⟩ := C.host i q o is
    cases no
  have two : port = fun _ _ => none := funext fun i => funext fun q => by
    by_contra no
    obtain ⟨o, is⟩ := Option.ne_none_iff_exists'.mp no
    obtain ⟨_, _, _, _, _, _, no⟩ := C.port i q o is
    cases no
  rw [one, two]; rfl

theorem set_at {q : Nat} {v : Option image.SackReply} : (R.set t q v).at t q = v := by
  unfold Owed.set Owed.at; cases t.kind <;> simp

/-- The rows of the other packets and of the other LPs stay. -/
theorem set_other {q p : Nat} {v : Option image.SackReply} (other : u ≠ t → Apart t u) (ne : ¬(u = t ∧ p = q)) : (R.set t q v).at u p = R.at u p := by
  by_cases same : u = t
  · subst same
    have ne : p ≠ q := fun eq => ne ⟨rfl, eq⟩
    unfold Owed.set Owed.at; cases u.kind <;> simp [ne]
  · have apart := (other same).2
    unfold Owed.set Owed.at
    cases i : t.kind <;> cases j : u.kind <;> dsimp only
    all_goals
      rw [i, j] at apart
      exact ite_eq_right fun h => apart rfl h.1.symm

/-- **A row leaves an LP.** Its packet had no row on its way to this target. -/
theorem Carried.add {ms : List Row} (C : Carried net R ms) (apart : ∀ u ∈ net.nodes.val, u ≠ t → Apart t u) (mem : t ∈ net.nodes.val) (new : R.at t q.val = none) :
    Carried net (R.set t q.val (some o)) ((t.id, q, o) :: ms) where
  once := by
    refine List.pairwise_cons.mpr ⟨fun a inside same => ?_, C.once⟩
    obtain ⟨u, member, named, there⟩ := C.due a inside
    obtain rfl : u = t := by by_contra ne; exact (apart u member ne).1 (same.1.trans named.symm)
    rw [← same.2, new] at there; cases there
  due a inside := by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨t, mem, rfl, set_at⟩
    · obtain ⟨u, member, named, there⟩ := C.due a inside
      refine ⟨u, member, named, (set_other (apart u member) fun same => ?_).trans there⟩
      rw [same.1, same.2, new] at there; cases there
  host i p v is := by
    unfold Owed.set at is
    cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
    · split at is
      · next at' => cases is; exact ⟨t, mem, kind, at'.1.symm, q, at'.2.symm, .head _⟩
      · obtain ⟨u, one, two, three, p, four, five⟩ := C.host i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩
    · obtain ⟨u, one, two, three, p, four, five⟩ := C.host i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩
  port i p v is := by
    unfold Owed.set at is
    cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
    · obtain ⟨u, one, two, three, p, four, five⟩ := C.port i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩
    · split at is
      · next at' => cases is; exact ⟨t, mem, kind, at'.1.symm, q, at'.2.symm, .head _⟩
      · obtain ⟨u, one, two, three, p, four, five⟩ := C.port i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩

/-- **A row comes in at the merge.** -/
theorem Carried.drop {ms : List Row} (C : Carried net R ((t.id, q, o) :: ms)) (apart : ∀ u ∈ net.nodes.val, u ≠ t → Apart t u) (mem : t ∈ net.nodes.val) :
    R.at t q.val = some o ∧ Carried net (R.set t q.val none) ms := by
  have once := List.pairwise_cons.mp C.once
  refine ⟨?_, once.2, fun a inside => ?_, fun i p v is => ?_, fun i p v is => ?_⟩
  · obtain ⟨u, member, named, there⟩ := C.due _ (.head _)
    obtain rfl : u = t := by by_contra ne; exact (apart u member ne).1 named.symm
    exact there
  · obtain ⟨u, member, named, there⟩ := C.due a (.tail _ inside)
    refine ⟨u, member, named, (set_other (apart u member) fun same => ?_).trans there⟩
    exact once.1 a inside ⟨same.1 ▸ named, UScalar.eq_of_val_eq same.2.symm⟩
  all_goals unfold Owed.set at is
  · have rest : R.host i p = some v ∧ ¬(t.kind = .Host ∧ i = (home t).val ∧ p = q.val) := by
      cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
      · split at is
        · cases is
        · next no => exact ⟨is, fun h => no h.2⟩
      · exact ⟨is, by simp⟩
    obtain ⟨u, one, two, three, p, four, five⟩ := C.host i p v rest.1
    refine ⟨u, one, two, three, p, four, (List.mem_cons.mp five).resolve_left fun eq => rest.2 ?_⟩
    obtain rfl : u = t := by by_contra ne; exact (apart u one ne).1 (congrArg Prod.fst eq).symm
    exact ⟨two, three.symm, four.symm.trans (congrArg (·.2.1.val) eq)⟩
  · have rest : R.port i p = some v ∧ ¬(t.kind = .Switch ∧ i = (home t).val ∧ p = q.val) := by
      cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
      · exact ⟨is, by simp⟩
      · split at is
        · cases is
        · next no => exact ⟨is, fun h => no h.2⟩
    obtain ⟨u, one, two, three, p, four, five⟩ := C.port i p v rest.1
    refine ⟨u, one, two, three, p, four, (List.mem_cons.mp five).resolve_left fun eq => rest.2 ?_⟩
    obtain rfl : u = t := by by_contra ne; exact (apart u one ne).1 (congrArg Prod.fst eq).symm
    exact ⟨two, three.symm, four.symm.trans (congrArg (·.2.1.val) eq)⟩

/-! ## What the call hands over -/

/-- Switch `n` has no table for SACK blocks. -/
def Lacks (n : Node) (z : State) : Prop := n.kind = .Switch ∧ ∀ s, z.switch_states.val[(home n).val]? = some s → ∀ u ∈ s.queues.val, ∀ port, u.pfc ≠ some (.Sack port)

/-- So nobody can take a row there. -/
theorem Lacks.refuses (L : Lacks n z) (whole : z.local_node = none) {q row z₁} : scalar.sack.TransitionState.take_sack z n q ≠ ok (.Ok row, z₁) := fun take => by
  obtain ⟨t, b, u, live, _, _⟩ := take_parts take
  cases live_write whole live u with
  | host kind => rw [L.1] at kind; cases kind
  | port _ _ here first _ _ => exact L.2 _ here _ (List.mem_of_getElem? first) _ rfl

/-- **`y` is the state `z` after the handover of the blocks of an ACK that leaves `n`**, if one of the events `cs` brings such an ACK to another LP. The serial
    engine hands over nothing at a switch without a table, whatever the kind of the packet. Then no worker can take a row there. -/
def Passed (n : Node) (cs : List Raw) (z y : State) : Prop :=
  (y = z ∧ ((∀ e ∈ cs, e.target ≠ n.id → ∀ x, packets z e.payload.val = some x → carries x.descriptor.kind = false) ∨ Lacks n z)) ∨
  ∃ e ∈ cs, ∃ t ∈ z.image.nodes.val, ∃ row z₁ x, e.target ≠ n.id ∧ t.id = e.target ∧ packets z e.payload.val = some x ∧ carries x.descriptor.kind = true ∧
    scalar.sack.TransitionState.take_sack z n e.payload = ok (.Ok row, z₁) ∧ scalar.sack.TransitionState.put_sack z₁ t e.payload row = ok (.Ok (), y) ∧
    ∀ e' ∈ cs, e'.target ≠ n.id → e' ≠ e → ∀ x, packets z e'.payload.val = some x → carries x.descriptor.kind = false

theorem Mail.row_none {f : Mail} (bare : f.option = none) : f.row = none := by rw [Mail.row, bare]; rfl
theorem rows_blocks {fs : List Mail} (own : ∀ f ∈ fs, f.event.target = n.id) : fs.filterMap Mail.row = (fs.filterMap Mail.blocks).map (n.id, ·) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun f mem => ?_
  unfold Mail.row Mail.blocks
  rw [own f mem]; cases f.option <;> rfl

end RoundProof
