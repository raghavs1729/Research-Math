import P.Main
import Lean

#print axioms CirclePlan.Assemble.circle_final
#print axioms CirclePlan.Assemble.quarter_final
#print axioms BridgePlan.Assemble.theoremC_final
#print axioms BridgePlan.Assemble.largePrimeTheorem_final
#print axioms BridgePlan.Assemble.corollaryAA_final
#print axioms CirclePlan.equalMass
#print axioms CirclePlan.jingMeng
#print axioms Audit.largePrimes_proof
#print axioms Audit.doubling_proof
#print axioms Audit.equalMass_proof
#print axioms Audit.jingMeng_proof

open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[``CirclePlan.Assemble.circle_final, ``CirclePlan.Assemble.quarter_final,
    ``BridgePlan.Assemble.theoremC_final, ``BridgePlan.Assemble.largePrimeTheorem_final,
    ``BridgePlan.Assemble.corollaryAA_final, ``CirclePlan.equalMass, ``CirclePlan.jingMeng,
    ``Audit.largePrimes_proof, ``Audit.doubling_proof, ``Audit.equalMass_proof, ``Audit.jingMeng_proof]
  for n in targets do
    let axs ← collectAxioms n
    unless axs.size == allowed.size && allowed.all (axs.contains ·) do
      throwError "wrong axiom set for {n}: {axs}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`P).isPrefixOf mod || (`LowDensity).isPrefixOf mod then
      modules := modules + 1
      for n in data.constNames do
        count := count + 1
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError "unexpected axiom dependency in {mod}, {n}: {axs}"
  unless modules == 2736 && count != 0 do throwError "unexpected module count {modules} or empty scan"
  logInfo m!"Checked {count} declarations in {modules} project modules."
