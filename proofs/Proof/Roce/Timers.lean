import Proof.Roce.Allocate

/-! Host output on an open link. A stateful consumer receives the pacing
request first, even when its timestamp is later or the timestamps tie. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce

def emitted (p : RoceEmission) : Emission :=
  ⟨p.psn.val, p.bytes.val, p.retransmission⟩

theorem data_refines (flow : FlowId) (now : U64) (e : RoceEmission) :
    qp.data flow now e =
      ok ⟨e.payload, flow, e.bytes, false, .RoceData ⟨e.psn, now, e.retransmission⟩⟩ := rfl

def asWord (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem as_word (n : U64) : asWord n.val = n := by
  rw [UScalar.eq_equiv]
  change n.val % 2 ^ 64 = n.val
  exact Nat.mod_eq_of_lt (show n.val < 2 ^ 64 from n.bv.isLt)

def request (node : NodeId) (token : PayloadId) : RoceSpec.Timer → ChildEmission
  | .pace t => ⟨node, .PacingTimer, token, asWord t⟩
  | .timeout t => ⟨node, .RetransmissionTimeout, token, asWord t⟩

abbrev Children := alloc.vec.Vec Event

/-- The requests in order, each sent as a child event at the host's cursor. The first refusal
stops the rest. -/
def emitAll (parent : Event) (node : NodeId) (token : PayloadId) (seq : U64) (out : Children) :
    List RoceSpec.Timer → Result (core.result.Result Unit ExecutionError × U64 × Children)
  | [] => ok (.Ok (), seq, out)
  | req :: rest => do
    let (r, seq, out) ← switch.ChildEmission.emit (request node token req) node seq parent out
    match r with
    | .Ok _ => emitAll parent node token seq out rest
    | .Err e => ok (.Err e, seq, out)

theorem timers_refines (parent : Event) (node : NodeId) (token : PayloadId)
    (tick deadline : Option U64) (seq : U64) (out : Children) :
    qp.timers node parent token tick deadline seq out =
      emitAll parent node token seq out (RoceSpec.children (tick.map UScalar.val)
        (deadline.map UScalar.val)) := by
  have after : ∀ (op : ChildEmission) (seq : U64) (out : Children)
      (k : U64 → Children → Result (core.result.Result Unit ExecutionError × U64 × Children)),
      (do
        let (r, seq, out) ← switch.ChildEmission.emit op node seq parent out
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => k seq out
        | .Break residual => do
          let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame ExecutionError) residual
          ok (r, seq, out)) =
      (do
        let (r, seq, out) ← switch.ChildEmission.emit op node seq parent out
        match r with
        | .Ok _ => k seq out
        | .Err e => ok (.Err e, seq, out)) := by
    intro op seq out k
    congr 1
    funext v
    rcases v with ⟨_ | e, s, o⟩ <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
  unfold qp.timers
  cases tick <;> cases deadline <;>
    simp only [RoceSpec.children, Option.map_some, Option.map_none, Option.toList_some,
      Option.toList_none, List.map_cons, List.map_nil, List.cons_append, List.nil_append, emitAll,
      request, as_word]
  · exact after _ _ _ fun seq out => ok (.Ok (), seq, out)
  · exact after _ _ _ fun seq out => ok (.Ok (), seq, out)
  · rename_i t d
    refine (after _ seq out fun seq out =>
      qp.timers node parent token none (some d) seq out).trans ?_
    congr 1
    funext v
    rcases v with ⟨_ | e, s, o⟩
    · exact after _ s o fun seq out => ok (.Ok (), seq, out)
    · rfl

/-- The cursor and buffer when every request is sent. -/
def accepted (parent : Event) (node : NodeId) (token : PayloadId) (seq : U64) (out : Children)
    (last : U64) (all : Children) : List RoceSpec.Timer → Prop
  | [] => last = seq ∧ all = out
  | r :: rs => ∃ s o, switch.ChildEmission.emit (request node token r) node seq parent out =
      ok (.Ok (), s, o) ∧ accepted parent node token s o last all rs

theorem emit_success (parent : Event) (node : NodeId) (token : PayloadId) (seq last : U64)
    (out all : Children) (rs : List RoceSpec.Timer) :
    emitAll parent node token seq out rs = ok (.Ok (), last, all) ↔
      accepted parent node token seq out last all rs := by
  induction rs generalizing seq out with
  | nil => simp [accepted, emitAll, eq_comm]
  | cons r rs ih =>
    simp only [accepted, emitAll]
    cases h : switch.ChildEmission.emit (request node token r) node seq parent out with
    | ret v => rcases v with ⟨_ | e, s, o⟩ <;> simp [ih]
    | _ => simp

end RoceProof
