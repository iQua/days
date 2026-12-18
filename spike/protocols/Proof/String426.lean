import Std

/- Restore the String helpers used by the CSV and collective parsers from
   Lean 4.26's Init/Data/String/TakeDrop.lean:50,175,205. The protocol
   arithmetic does not depend on parsing. -/

@[inline] def String.dropRight (s : String) (n : Nat) : String :=
  (s.toRawSubstring.dropRight n).toString

@[inline] def String.trimRight (s : String) : String :=
  s.toRawSubstring.trimRight.toString

@[inline] def String.trim (s : String) : String :=
  s.toRawSubstring.trim.toString

/-- String.drop in Lean 4.36 yields a slice instead of a String. -/
def String.Slice.toList (s : String.Slice) : List Char := s.copy.toList
