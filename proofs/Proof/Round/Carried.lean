import Proof.Round.Whole
import Proof.Local.RowsAhead
import Proof.Local.RowsPart
import Proof.Local.State

/-! # TCP SACK blocks and Falcon bitmaps within a round

The serial engine has the blocks of an ACK at the next LP as soon as the ACK leaves. `Carried` says that the rows on their way are those of the messages that are
sent and not merged yet. `Passed` says what the call itself does: it hands over the blocks of the ACK that one of its events brings to another LP. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.HostArm.SackTable (carries bitmap tagged)
open DispatchProof.SwitchArm (packets)

variable {R : Owed} {net : image.SimulationImage} {n t u : Node} {q : event.PayloadId} {o : image.SackReply}

/-- The blocks of one ACK, with its target and its number. -/
abbrev Row := event.NodeId × event.PayloadId × image.SackReply
def Mail.row (f : Mail) : Option Row := f.option.map fun o => (f.event.target, f.event.payload, o)

/-- **The rows on their way are the rows `ms`**, one for each row of a packet. A switch has one map, and a host has a separate map for each tag. -/
structure Carried (net : image.SimulationImage) (R : Owed) (ms : List Row) : Prop where
  once : ms.Nodup
  due : ∀ a ∈ ms, ∃ t ∈ net.nodes.val, t.id = a.1 ∧ R.table t (tagged a.2.2) a.2.1.val = some a.2.2
  host : ∀ i bit q o, R.host i bit q = some o → bit = tagged o ∧ ∃ t ∈ net.nodes.val, t.kind = .Host ∧ (home t).val = i ∧ ∃ p : event.PayloadId, p.val = q ∧ (t.id, p, o) ∈ ms
  port : ∀ i q o, R.port i q = some o → ∃ t ∈ net.nodes.val, t.kind = .Switch ∧ (home t).val = i ∧ ∃ p : event.PayloadId, p.val = q ∧ (t.id, p, o) ∈ ms

theorem Carried.nil : Carried net Owed.none [] := ⟨.nil, fun _ no => absurd no List.not_mem_nil, nofun, nofun⟩

theorem Carried.perm {ms ms' : List Row} (C : Carried net R ms) (same : ms.Perm ms') : Carried net R ms' where
  once := same.nodup_iff.mp C.once
  due a mem := C.due a (same.mem_iff.mpr mem)
  host i bit q o is := by obtain ⟨tag, t, mem, kind, at', p, eq, inside⟩ := C.host i bit q o is; exact ⟨tag, t, mem, kind, at', p, eq, same.mem_iff.mp inside⟩
  port i q o is := by obtain ⟨t, mem, kind, at', p, eq, inside⟩ := C.port i q o is; exact ⟨t, mem, kind, at', p, eq, same.mem_iff.mp inside⟩

/-- Without a message no row is on its way. -/
theorem Carried.over (C : Carried net R []) : R = Owed.none := by
  obtain ⟨host, port⟩ := R
  have one : host = fun _ _ _ => none := funext fun i => funext fun bit => funext fun q => by
    by_contra no
    obtain ⟨o, is⟩ := Option.ne_none_iff_exists'.mp no
    obtain ⟨_, _, _, _, _, _, _, no⟩ := C.host i bit q o is
    cases no
  have two : port = fun _ _ => none := funext fun i => funext fun q => by
    by_contra no
    obtain ⟨o, is⟩ := Option.ne_none_iff_exists'.mp no
    obtain ⟨_, _, _, _, _, _, no⟩ := C.port i q o is
    cases no
  rw [one, two]; rfl

theorem set_at {q : Nat} {bit : Bool} {v : Option image.SackReply} : (R.set t bit q v).table t bit q = v :=
  (Owed.at_set _ _ _ _ _ _).trans (ite_eq_left rfl)

/-- The rows of the other packets, reply tables and LPs stay. -/
theorem set_other {q p : Nat} {bit b : Bool} {v : Option image.SackReply} (other : u ≠ t → Apart t u)
    (ne : ¬(u = t ∧ p = q ∧ (t.kind = .Host → b = bit))) : (R.set t bit q v).table u b p = R.table u b p := by
  by_cases same : u = t
  · subst u
    cases kind : t.kind <;> simp only [Owed.set, Owed.table, kind]
    · exact ite_eq_right fun h => ne ⟨rfl, h.2.2, fun _ => h.2.1⟩
    · exact ite_eq_right fun h => ne ⟨rfl, h.2, fun bad => by cases kind.symm.trans bad⟩
  · have apart := (other same).2
    unfold Owed.set Owed.table
    cases i : t.kind <;> cases j : u.kind <;> dsimp only
    all_goals
      rw [i, j] at apart
      exact ite_eq_right fun h => apart rfl h.1.symm

private theorem same_table {b bit : Bool} (same : t.kind = .Host → b = bit) :
    R.table t b = R.table t bit := by
  cases h : t.kind <;> simp [Owed.table, h, show t.kind = .Host → b = bit from same]

/-- Adding a row requires a free key in the actual destination table. -/
theorem Carried.add {ms : List Row} (C : Carried net R ms) (apart : ∀ u ∈ net.nodes.val, u ≠ t → Apart t u)
    (mem : t ∈ net.nodes.val) (new : R.table t (tagged o) q.val = none) :
    Carried net (R.add t q.val o) ((t.id, q, o) :: ms) where
  once := by
    refine List.nodup_cons.mpr ⟨fun inside => ?_, C.once⟩
    obtain ⟨u, member, named, there⟩ := C.due _ inside
    obtain rfl : u = t := by by_contra ne; exact (apart u member ne).1 named.symm
    cases new.symm.trans there
  due a inside := by
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨t, mem, rfl, set_at⟩
    · obtain ⟨u, member, named, there⟩ := C.due a inside
      refine ⟨u, member, named, (set_other (apart u member) fun same => ?_).trans there⟩
      rw [same.1, same.2.1, same_table same.2.2, new] at there
      cases there
  host i bit p v is := by
    unfold Owed.add Owed.set at is
    cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
    · split at is
      · next at' => cases is; exact ⟨at'.2.1, t, mem, kind, at'.1.symm, q, at'.2.2.symm, .head _⟩
      · obtain ⟨tag, u, one, two, three, p, four, five⟩ := C.host i bit p v is
        exact ⟨tag, u, one, two, three, p, four, .tail _ five⟩
    · obtain ⟨tag, u, one, two, three, p, four, five⟩ := C.host i bit p v is
      exact ⟨tag, u, one, two, three, p, four, .tail _ five⟩
  port i p v is := by
    unfold Owed.add Owed.set at is
    cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
    · obtain ⟨u, one, two, three, p, four, five⟩ := C.port i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩
    · split at is
      · next at' => cases is; exact ⟨t, mem, kind, at'.1.symm, q, at'.2.symm, .head _⟩
      · obtain ⟨u, one, two, three, p, four, five⟩ := C.port i p v is; exact ⟨u, one, two, three, p, four, .tail _ five⟩

/-- **A row comes in at the merge.** -/
theorem Carried.drop {ms : List Row} (C : Carried net R ((t.id, q, o) :: ms)) (apart : ∀ u ∈ net.nodes.val, u ≠ t → Apart t u) (mem : t ∈ net.nodes.val) :
    R.table t (tagged o) q.val = some o ∧ Carried net (R.drop t q.val o) ms := by
  have once := List.nodup_cons.mp C.once
  obtain ⟨u, member, named, due⟩ := C.due _ (.head _)
  have id : u = t := by by_contra ne; exact (apart u member ne).1 named.symm
  subst u
  have old : R.table t (tagged o) q.val = some o := due
  refine ⟨old, once.2, fun a inside => ?_, fun i bit p v is => ?_, fun i p v is => ?_⟩
  · obtain ⟨u, member, named, there⟩ := C.due a (.tail _ inside)
    refine ⟨u, member, named, (set_other (apart u member) fun same => ?_).trans there⟩
    rw [same.1, same.2.1, same_table same.2.2, old] at there
    have eq : (t.id, q, o) = a :=
      Prod.ext (same.1 ▸ named) (Prod.ext (UScalar.eq_of_val_eq same.2.1.symm) (Option.some.inj there))
    exact once.1 (eq ▸ inside)
  all_goals unfold Owed.drop Owed.set at is
  · have rest : R.host i bit p = some v ∧ ¬(t.kind = .Host ∧ i = (home t).val ∧ bit = tagged o ∧ p = q.val) := by
      cases kind : t.kind <;> rw [kind] at is <;> dsimp only at is
      · split at is
        · cases is
        · next no => exact ⟨is, fun h => no h.2⟩
      · exact ⟨is, by simp⟩
    obtain ⟨tag, u, one, two, three, p, four, five⟩ := C.host i bit p v rest.1
    refine ⟨tag, u, one, two, three, p, four, (List.mem_cons.mp five).resolve_left fun eq => rest.2 ?_⟩
    obtain rfl : u = t := by by_contra ne; exact (apart u one ne).1 (congrArg Prod.fst eq).symm
    exact ⟨two, three.symm, tag.trans (congrArg (fun a : Row => tagged a.2.2) eq), four.symm.trans (congrArg (·.2.1.val) eq)⟩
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
theorem Lacks.refuses (L : Lacks n z) (whole : z.local_node = none) {q bit row z₁} : scalar.sack.TransitionState.take_sack z n q bit ≠ ok (.Ok row, z₁) := fun take => by
  obtain ⟨t, b, u, live, _, _⟩ := take_parts take
  cases live_write whole live u with
  | host kind => rw [L.1] at kind; cases kind
  | port _ _ here first _ _ => exact L.2 _ here _ (List.mem_of_getElem? first) _ rfl

/-- **`y` is the state `z` after the handover of the blocks of an ACK that leaves `n`**, when the flag is on and an event in `cs` brings such an ACK to another LP. The serial
    engine hands over nothing at a switch without a table, whatever the kind of the packet. Then no worker can take a row there. -/
def Passed (PORTS : Bool) (n : Node) (cs : List Raw) (z y : State) : Prop :=
  (y = z ∧ ((∀ e ∈ cs, e.target ≠ n.id → ∀ x, packets z e.payload.val = some x → (PORTS && carries x.descriptor.kind) = false) ∨ Lacks n z)) ∨
  ∃ e ∈ cs, ∃ t ∈ z.image.nodes.val, ∃ row z₁ x, e.target ≠ n.id ∧ t.id = e.target ∧ packets z e.payload.val = some x ∧ (PORTS && carries x.descriptor.kind) = true ∧
    scalar.sack.TransitionState.take_sack z n e.payload (bitmap x.descriptor.kind) = ok (.Ok row, z₁) ∧ scalar.sack.TransitionState.put_sack z₁ t e.payload row = ok (.Ok (), y) ∧
    ∀ e' ∈ cs, e'.target ≠ n.id → e' ≠ e → ∀ x, packets z e'.payload.val = some x → (PORTS && carries x.descriptor.kind) = false

theorem Passed.quiet {PORTS : Bool} {cs : List Raw} {y z : State} (eq : y = z)
    (plain : ∀ e ∈ cs, e.target ≠ n.id → ∀ x, packets z e.payload.val = some x → carries x.descriptor.kind = false) :
    Passed PORTS n cs z y :=
  .inl ⟨eq, .inl fun e mem away x at' => by rw [plain e mem away x at', Bool.and_false]⟩

theorem Mail.row_none {f : Mail} (bare : f.option = none) : f.row = none := by rw [Mail.row, bare]; rfl
theorem rows_blocks {fs : List Mail} (own : ∀ f ∈ fs, f.event.target = n.id) : fs.filterMap Mail.row = (fs.filterMap Mail.blocks).map (n.id, ·) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun f mem => ?_
  unfold Mail.row Mail.blocks
  rw [own f mem]; cases f.option <;> rfl

end RoundProof
