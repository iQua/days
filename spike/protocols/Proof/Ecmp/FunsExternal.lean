module
public import Proof.Ecmp.Types
@[expose] public section

namespace RustEcmp
open Aeneas.Std Result

/-- rust-src core/src/array/iter.rs:59,245. The only items consumed by
    the hash loops are unborrowed, trivially dropped words. -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T : Type u} {N : Usize} (a : Aeneas.Std.Array T N) :
    Result (core.array.iter.IntoIter T N) := ok ⟨a.val⟩

def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type u} {N : Usize} (it : core.array.iter.IntoIter T N) :
    Result (Option T × core.array.iter.IntoIter T N) :=
  match it.remaining with
  | [] => ok (none, it)
  | x :: xs => ok (some x, ⟨xs⟩)

/-- The extracted u64 → usize conversion is infallible on this 64-bit
    target. Reject any attempt to rely on formatting a conversion error. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  fail .undef

/- Byte iteration is only used in the non-routed ComputeStage branch. -/
def core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next
    (it : core.str.iter.Bytes) : Result (Option U8 × core.str.iter.Bytes) :=
  ok (it.head?, it.tail)

def core.str.Str.bytes (s : Str) : Result core.str.iter.Bytes := ok s.val

def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  if h : s.toByteArray.size ≤ U32.max then ok (toStr s h) else fail .undef

end RustEcmp
