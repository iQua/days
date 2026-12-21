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

abbrev Consumer (T : Type) :=
  core.ops.function.FnMut T ChildEmission (core.result.Result Unit ExecutionError)

def emitAll {T : Type} (f : Consumer T) (node : NodeId) (token : PayloadId)
    (ctx : T) : List RoceSpec.Timer → Result (core.result.Result Unit ExecutionError)
  | [] => ok (.Ok ())
  | req :: rest => do
    let (r, state) ← f.call_mut ctx (request node token req)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue _ => emitAll f node token state rest
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame ExecutionError) residual

theorem timers_refines {T : Type} (f : Consumer T) (node : NodeId) (token : PayloadId)
    (tick deadline : Option U64) (ctx : T) :
    qp.timers f node token tick deadline ctx =
      emitAll f node token ctx (RoceSpec.children (tick.map UScalar.val)
        (deadline.map UScalar.val)) := by
  cases tick <;> cases deadline <;> simp [RoceSpec.children, emitAll, request, as_word, qp.timers] <;> rfl

def accepted {T : Type} (f : Consumer T) (node : NodeId) (token : PayloadId)
    (state : T) : List RoceSpec.Timer → Prop
  | [] => True
  | r :: rs => ∃ s, f.call_mut state (request node token r) = ok (.Ok (), s) ∧
      accepted f node token s rs

theorem emit_success {T : Type} (f : Consumer T) (node : NodeId) (token : PayloadId)
    (state : T) (rs : List RoceSpec.Timer) :
    emitAll f node token state rs = ok (.Ok ()) ↔ accepted f node token state rs := by
  induction rs generalizing state with
  | nil => simp [accepted, emitAll]
  | cons r rs ih =>
    simp only [accepted, emitAll]
    cases h : f.call_mut state (request node token r) with
    | ret v =>
      rcases v with ⟨_ | e, s⟩ <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ih]
    | _ => simp

end RoceProof
