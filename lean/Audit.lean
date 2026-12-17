import ForwardDissipation
import Lean

/-!
Audit dependencies of every declaration emitted by the imported project modules,
including compiler-generated declarations. Only the standard Lean axioms listed
below are accepted. Checked separately from the mathematical development.
-/

open Lean

set_option warningAsError true
set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames do
    unless (`ForwardDissipation).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let data := env.header.moduleData[idx.toNat]!
    if mod != `ForwardDissipation then modules := modules + 1
    for decl in data.constants do
      if decl.isAxiom then throwError "Project axiom {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl.name}"
      checked := checked + 1
  if modules < 8 ∨ checked = 0 then throwError "Incomplete project imports"
  logInfo m!"Dependency audit passed for {checked} declarations in {modules} proof modules."

open ForwardDissipation
#print axioms Eight.eight_moments
#print axioms Chain.witness
#print axioms Opening.cubic_unique
#print axioms Elimination.fixed_list
#print axioms Observations.side_states
#print axioms Observations.fixed_design
#print axioms Tail.ceiling
#print axioms Tail.one_leaf_iff
#print axioms Sampling.upper_infinite
#print axioms Sampling.pilot_rule
#print axioms Networks.shortcut_gap
#print axioms Networks.diagonal
#print axioms Networks.flux
#print axioms Networks.mixture
#print axioms Networks.growth_gap
#print axioms Networks.leaf_factor
#print axioms Networks.seed_bracket
#print axioms Networks.seed_slope
#print axioms Networks.seed_negative
#print axioms Networks.seed_rank
#print axioms Networks.two_turn_gap
