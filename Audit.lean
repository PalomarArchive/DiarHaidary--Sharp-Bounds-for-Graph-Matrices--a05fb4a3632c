import GraphMatrices
import Lean.Util.CollectAxioms

open Lean Elab Command

/-! Check the transitive axiom dependencies of every public project theorem. -/
elab "#audit_graph_matrices" : command => do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (n, ci) =>
    if n.toString.startsWith "GraphMatrices." && ci.isTheorem then some n else none
  let names := names.toArray.qsort Name.quickLt
  let allowed : Array String := #["propext", "Classical.choice", "Quot.sound"]
  for n in names do
    let axioms ← collectAxioms n
    logInfo m!"AXIOM_AUDIT {n}: {axioms}"
    let unexpected := axioms.filter fun a => !allowed.contains a.toString
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {n}: {unexpected}"
  logInfo m!"AXIOM_AUDIT_OK: {names.size} project theorems; only standard Lean axioms allowed."

#audit_graph_matrices
