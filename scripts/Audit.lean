import Lean
import Atlas

/- Based on the declaration audit in redzwn/bang-lean, modified for
the Atlas module tree. Keep the module test separate from name prefixes. -/
open Lean Elab Command

elab "#atlas_audit" : command => do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless m.getRoot == `Atlas do continue
    modules := modules.insert m
    count := count + 1
    if info matches .thmInfo _ then proofs := proofs + 1
    for ax in ← liftCoreM (collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} used by {name} in {m}"
      axioms := axioms.insert ax
  if proofs == 0 then throwError "No proofs were audited"
  logInfo m!"Checked {count} declarations including {proofs} theorems across {modules.toList.length} modules"
  logInfo m!"Axioms used: {axioms.toList}"

#atlas_audit
#print axioms Atlas.Blue.maximum_volume
#print axioms Atlas.Blue.unique_maximum
#print axioms Atlas.Blue.full_signature
#print axioms Atlas.Blue.positive_root_unique
#print axioms Atlas.Blue.root_signature
#print axioms Atlas.Blue.repeated_iff
#print axioms Atlas.Blue.positive_iff
#print axioms Atlas.Five.five_areas
#print axioms Atlas.Examples.twins
#print axioms Atlas.klain
#print axioms Atlas.six_areas
#print axioms Atlas.regge_with_angles
