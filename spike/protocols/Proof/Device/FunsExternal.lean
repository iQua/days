module
public import Proof.Device.Types
@[expose] public section

namespace RustDevice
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

end RustDevice
