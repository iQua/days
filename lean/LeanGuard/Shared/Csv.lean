import Std

namespace LeanGuard.Shared

def stripCR (s : String) : String :=
  if s.endsWith "\r" then
    (s.dropEnd 1).copy
  else
    s

/-- Simple CSV splitter that preserves empty fields. Assumes no quoted commas. -/
def splitCsvLine (s : String) : List String :=
  s.splitOn ","

/-- A name must identify exactly one column, including any extension columns. -/
private def mkIndex (header : String) : Except String (Std.HashMap String Nat) := do
  -- Rust decodes quotes and a leading BOM, then trims Unicode whitespace.
  -- Restrict headers to the syntax our simple splitter and trim interpret identically.
  unless header.all (fun c => c == '\t' || (' ' ≤ c && c ≤ '~' && c != '"')) do
    throw "line 1: unsupported CSV header: use unquoted printable ASCII or tabs"
  let mut idx : Std.HashMap String Nat := ∅
  for column in splitCsvLine header do
    let name := column.trimAscii.copy
    let (duplicate, next) := idx.containsThenInsertIfNew name idx.size
    if duplicate then throw s!"line 1: duplicate column: {name}"
    idx := next
  return idx

/-- Specialize the loop so each checker calls its row parser directly. -/
@[specialize] private def parseDataRows
    (parseRow : Nat → Std.HashMap String Nat → Array String → Except String α)
    (idx : Std.HashMap String Nat) (lineNo : Nat) (data : List String) (rows : List α) :
    Except String (List α) := do
  match data with
  | [] => pure rows.reverse
  | line :: rest =>
      let row ← parseRow lineNo idx (splitCsvLine line).toArray
      parseDataRows parseRow idx (lineNo + 1) rest (row :: rows)

-- Skip empty records without trimming away invalid header characters.
private def skipEmptyLines : List String → List String
  | "" :: rest => skipEmptyLines rest
  | lines => lines

/-- Check the entire header before projecting any fields, even for a companion with no rows.
Required columns may have blank values when the family parser permits them. -/
@[inline] def parseCsvRows (content : String) (required : List String)
    (parseRow : Nat → Std.HashMap String Nat → Array String → Except String α)
    (allowEmpty : Bool := false) (missingMessage : String := "missing required column") :
    Except String (List α) := do
  let lines := content.splitOn "\n" |>.map stripCR
  let header :: data := skipEmptyLines lines | throw "empty CSV"
  let idx ← mkIndex header
  let missing := required.filter (fun name => !idx.contains name)
  unless missing.isEmpty do
    throw s!"line 1: {missingMessage}: {", ".intercalate missing}"
  let data := data.map (·.trimAscii.copy) |>.filter (· != "")
  if data.isEmpty && !allowEmpty then throw "line 1: expected at least one data row"
  parseDataRows parseRow idx 2 data []

def getField (idx : Std.HashMap String Nat) (fields : Array String) (name : String) :
    Except String String := do
  match idx.get? name with
  | none => throw s!"missing required column: {name}"
  | some i =>
      match fields[i]? with
      | none => throw s!"row has no column index {i} for {name}"
      | some v => pure v.trimAscii.copy

def getOptionalField (idx : Std.HashMap String Nat) (fields : Array String) (name : String) :
    Except String String := do
  match idx.get? name with
  | none => pure ""
  | some i =>
      match fields[i]? with
      | none => throw s!"row has no column index {i} for {name}"
      | some v => pure v.trimAscii.copy

/-- Trace fields and numeric options use decimal digits without Lean's digit separators. -/
def parseDecimal? (s : String) : Option Nat := do
  guard (!s.isEmpty)
  let mut n := 0
  for c in s do
    guard c.isDigit
    n := n * 10 + (c.toNat - '0'.toNat)
  return n

def parseNat (s : String) : Except String Nat :=
  match parseDecimal? s with
  | some n => pure n
  | none => throw s!"invalid Nat: '{s}'"

def parseBool (s : String) : Except String Bool :=
  match s with
  | "true" => pure true
  | "false" => pure false
  | other => throw s!"invalid Bool: '{other}'"

def parseOpt {α : Type} (p : String → Except String α) (s : String) : Except String (Option α) :=
  if s.isEmpty then
    pure none
  else
    some <$> p s

end LeanGuard.Shared
