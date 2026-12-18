import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Each extraction has a separate import graph. Charon can emit the same
   anonymous instance names for distinct Rust types in different graphs. -/

open Lean in
elab "audit_protocols" : command => do
  let env ← getEnv
  let allowed := NameSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Proof, `LeanGuard, `DaysExecutor].contains mod.getRoot then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{mod}: {decl} depends on unexpected axiom {ax}"
        count := count + 1
  logInfo m!"Checked all {count} local declarations and their transitive dependencies"
