module
public import Proof.RoceInit.Types
@[expose] public section

namespace RustRoceInit
open Aeneas.Std Result

/-- rust-src core/src/option.rs:1361. The error closure is lazy. -/
def core.option.Option.ok_or_else {T : Type _} {E : Type _} {F : Type _}
    (fn : core.ops.function.FnOnce F Unit E) (o : Option T) (f : F) :
    Result (core.result.Result T E) := do
  match o with
  | some t => ok (.Ok t)
  | none =>
    let e ← fn.call_once f ()
    ok (.Err e)

/-- rust-src alloc/src/str.rs:260. Copy the bytes of a valid str into
    an owned string. Reject byte sequences violating the UTF-8 invariant. -/
def Str.Insts.AllocBorrowToOwnedString.to_owned (s : Str) : Result String :=
  match String.fromUTF8? ⟨(s.val.map (fun b => UInt8.ofNat b.val)).toArray⟩ with
  | some t => ok t
  | none => fail .undef

/- Aeneas normally erases formatting arguments. Preserve the sole
   instance in this extraction: a u64 rendered by Display after
   a short UTF-8 literal. Unsupported templates fail closed. See rust-src
   core/src/fmt/rt.rs:89 and core/src/fmt/mod.rs:1712–1758. -/
abbrev core.fmt.rt.Argument := U64

def core.fmt.rt.Argument.new_display (_ : core.fmt.Display U64) (x : U64) :
    Result core.fmt.rt.Argument := ok x

abbrev core.fmt.Arguments := List U8 × List U64

def core.fmt.Arguments.new {n m : Usize} (template : Aeneas.Std.Array U8 n)
    (args : Aeneas.Std.Array core.fmt.rt.Argument m) : Result core.fmt.Arguments :=
  ok (template.val, args.val)

def alloc.fmt.format (args : core.fmt.Arguments) : Result String :=
  match args with
  | (n :: rest, [x]) =>
    if 0 < n.val ∧ n.val < 128 ∧ (rest.drop n.val).map UScalar.val = [192, 0] then
      let bytes := (rest.take n.val).map (fun b => UInt8.ofNat b.val)
      match String.fromUTF8? ⟨bytes.toArray⟩ with
      | some s => ok (s ++ toString x.val)
      | none => fail .undef
    else fail .undef
  | _ => fail .undef

/-- The panic path of expect never evaluates a Debug body in Aeneas.
    Refuse to produce a formatting result for such a call. -/
def days_executor.dcqcn.DcqcnArithmeticError.Insts.CoreFmtDebug.fmt
    (_ : days_executor.dcqcn.DcqcnArithmeticError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .undef

end RustRoceInit
