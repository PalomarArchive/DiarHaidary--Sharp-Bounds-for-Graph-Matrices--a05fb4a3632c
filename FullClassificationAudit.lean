import GraphMatrices
import GraphMatrices.ClassificationTarget
import Lean.Util.CollectAxioms

open Lean Elab Command

/-! This endpoint gate passes only after the actual unconditional theorem exists. -/
elab "#audit_full_classification" : command => do
  let theoremName := `GraphMatrices.Classification.full_dense_sign_classification
  let env ← getEnv
  let some info := env.find? theoremName
    | throwError "FULL_CLASSIFICATION_INCOMPLETE: the unconditional main theorem has not been proved."
  unless info.isTheorem do
    throwError "The completion endpoint must be a theorem declaration."
  let expected := mkConst ``GraphMatrices.Classification.FullClassificationStatement
  let typeMatches ← liftTermElabM <| Meta.isDefEq info.type expected
  unless typeMatches do
    throwError "The endpoint has the wrong statement or additional hypotheses."
  let axioms ← collectAxioms theoremName
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axioms.filter fun a => !allowed.contains a
  unless unexpected.isEmpty do
    throwError "The endpoint has unapproved transitive axioms: {unexpected}"
  logInfo m!"FULL_CLASSIFICATION_VERIFIED: {theoremName}; transitive axioms {axioms}"

#audit_full_classification
