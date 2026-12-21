import Proof.Tcp.Feedback

/-! ACK effects on the sender ledger and the host's two append-only outputs. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 900000

abbrev Cancel := scalar.SupersededTimer

def cancel (node : Node) (t : Timer) : Cancel :=
  ⟨node, t.attempt, t.deadline_ns⟩

def trimmed (q : Bank.Book) (f : Bank.Flow) : Option U64 → Bank.Book
  | none => q
  | some k => Bank.put q f (TcpStream.acknowledge size cut k.val (q f))

/-- With no advance the left edge stays put. With an advance it is
exactly the new edge, even for an ACK beyond the sent prefix. -/
def Retires (s t : Sender) : Option U64 → Prop
  | none => t.highest_ack = s.highest_ack
  | some k => t.highest_ack = k ∧ s.highest_ack.val < k.val

theorem retires {s t : Sender} {a : Action} {now : U64} {h : AckHeader}
    (p : ActionResult s t a now.val (onAck s h now)) :
    Retires s t (through a.input) := by
  have eq := retired s a now.val _ p.row
  have d := p.detail
  unfold onAck TcpHost.feedback at d eq
  dsimp only at d eq
  split_ifs at d eq <;> cases e : through a.input <;>
    simp only [e, response, respond, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, History, Retires] at d eq ⊢
  · exact ⟨UScalar.eq_of_val_eq (d.1.trans eq.symm), by omega⟩
  · exact d.1
  · rw [d]

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Bank.Flow → Option S}

theorem commit (c : Bank.Contract ops view read) (l : L)
    (cs : Vec Cancel) (rs : Vec Record) (node : Node) (f : Bank.Flow)
    (full : Bool) (note : Note) (s t : Sender) (v : Valid t) (next : t.next_sequence = s.next_sequence)
    (ack : Retires s t note.through)
    (adm : Ledger.Admitted s.highest_ack.val s.next_sequence.val (Bank.content view read l f))
    (room : cs.length < Usize.max) (space : rs.length < Usize.max) :
    ∃ l' cs' rs', scalar.tcp.commit ops l cs rs node f full note = ok (.Ok (), l', cs', rs') ∧
      Bank.content view read l' = trimmed (Bank.content view read l) f note.through ∧
      Ledger.Admitted t.highest_ack.val t.next_sequence.val (Bank.content view read l' f) ∧
      cs'.val = cs.val ++ (note.superseded.map (cancel node)).toList ∧
      rs'.val = rs.val ++ (if full then note.transition.toList else []) := by
  obtain ⟨cs', pushed, cv⟩ : ∃ cs',
      (match note.superseded with
       | none => ok cs
       | some timer => Vec.push cs (cancel node timer)) = ok cs' ∧
      cs'.val = cs.val ++ (note.superseded.map (cancel node)).toList := by
    cases note.superseded with
    | none => exact ⟨cs, rfl, by simp⟩
    | some timer => exact Protocols.success (Vec.push_spec cs (cancel node timer) room)
  obtain ⟨l', run, lv, after⟩ : ∃ l',
      (match note.through with
       | none => ok (.Ok (), l)
       | some k => tcp_ledger.acknowledge_segments ops l f k) = ok (.Ok (), l') ∧
      Bank.content view read l' = trimmed (Bank.content view read l) f note.through ∧
      Ledger.Admitted t.highest_ack.val t.next_sequence.val (Bank.content view read l' f) := by
    cases e : note.through with
    | none =>
      rw [e] at ack
      exact ⟨l, rfl, rfl, by rw [show t.highest_ack = s.highest_ack from ack, next]; exact adm⟩
    | some k =>
      rw [e] at ack
      obtain ⟨eq, lt⟩ := ack
      obtain ⟨l', run, val, adm', _⟩ := Bank.acknowledge_segments c l f k adm lt.le
        (by rw [← eq, ← next]; exact v.ack)
      exact ⟨l', run, val, by rw [eq, next]; exact adm'⟩
  obtain ⟨rs', record, rv⟩ : ∃ rs',
      (if full then
        match note.transition with
        | none => ok rs
        | some r => Vec.push rs r
      else ok rs) = ok rs' ∧ rs'.val = rs.val ++ (if full then note.transition.toList else []) := by
    cases full
    · exact ⟨rs, rfl, by simp⟩
    cases note.transition with
    | none => exact ⟨rs, rfl, by simp⟩
    | some r => exact Protocols.success (Vec.push_spec rs r space)
  refine ⟨l', cs', rs', ?_, lv, after, cv, rv⟩
  unfold cancel at pushed
  cases x : note.superseded <;> simp only [x] at pushed <;>
    simp only [scalar.tcp.commit, x, pushed, bind_ok] <;>
    cases y : note.through <;> simp only [y] at run <;>
    simp only [run, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch] <;>
    cases full <;> cases z : note.transition <;>
    simp only [z, Bool.false_eq_true, ↓reduceIte] at record <;>
    simp only [record, bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run record <;>
    simp only [run, record]

end TcpProof.Host
