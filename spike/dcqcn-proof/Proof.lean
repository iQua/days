import Proof.Composition
import Lean.Util.CollectAxioms

open DcqcnProof

#print axioms new_refines
#print axioms on_feedback_refines
#print axioms materialize_refines
#print axioms settle_refines
#print axioms due_ns_refines
#print axioms skip_materialize
#print axioms same_bound
#print axioms calls_agree
#print axioms pristine_valid
#print axioms successors_valid
#print axioms image_accepted_iff
#print axioms fixed_rate_valid
#print axioms applied_rate_change_refines
#print axioms try_from_saturates

-- Reject hidden dependencies on sorryAx, postulated external functions or
-- native evaluation, even in helpers outside the printed statements.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := NameSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `Proof then
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on unexpected axiom {ax}"
