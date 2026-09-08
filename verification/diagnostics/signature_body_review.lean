import Lean
/-! Local diagnostic only: inspection of two compiled environments, not an
independent proof checker or a replacement for Comparator. Every declaration
signature is checked. The only omitted bodies are the three advertised theorem
stubs; helper theorem and opaque bodies are compared without proof reduction. -/

open Lean
partial def reviewEraseBinderNames : Expr → Expr
  | .forallE _ d b bi => .forallE .anonymous (reviewEraseBinderNames d) (reviewEraseBinderNames b) bi
  | .lam _ d b bi => .lam .anonymous (reviewEraseBinderNames d) (reviewEraseBinderNames b) bi
  | .letE _ t v b nd => .letE .anonymous (reviewEraseBinderNames t) (reviewEraseBinderNames v) (reviewEraseBinderNames b) nd
  | .app f a => .app (reviewEraseBinderNames f) (reviewEraseBinderNames a)
  | .mdata _ e => reviewEraseBinderNames e
  | .proj t i e => .proj t i (reviewEraseBinderNames e)
  | e => e
#eval do
  let challenge ← importModules #[{module := `Challenge}] {}
  let solution ← importModules #[{module := `Solution}] {}
  let mut count := 0
  let mut mismatches := 0
  let mut bodies := 0
  let mut bodyMismatches := 0
  -- These are the exact advertised theorem holes, not a namespace exclusion.
  let headlineTheorems := [
    `GraphMatrices.Classification.full_dense_sign_classification,
    `GraphMatrices.Classification.expected_dense_sign_classification,
    `GraphMatrices.Classification.classification_logarithmic_exponent]
  for nm in headlineTheorems do
    if (challenge.find? nm).isNone || (solution.find? nm).isNone then
      throw (IO.userError s!"Missing advertised theorem: {nm}")
  for (nm, ca) in challenge.constants.toList do
    if "GraphMatrices.".isPrefixOf nm.toString then
      let some cb := solution.find? nm | throw (IO.userError s!"Missing solution declaration: {nm}")
      -- Literal universe parameter names matter to the actual exporter/Comparator.
      -- Do not rename them to manufacture equality between separate modules.
      let normA := reviewEraseBinderNames
      let normB := reviewEraseBinderNames
      if ca.levelParams != cb.levelParams || !((normA ca.type).equal (normB cb.type)) then
        IO.println s!"TYPE MISMATCH {nm}"
        mismatches := mismatches + 1
      count := count + 1
      if !headlineTheorems.contains nm then
        match ca.value? (allowOpaque := true), cb.value? (allowOpaque := true) with
        | some va, some vb =>
          bodies := bodies + 1
          if !((normA va).equal (normB vb)) then
            IO.println s!"BODY DIFFERENCE {nm}"
            bodyMismatches := bodyMismatches + 1
        | none, none => pure ()
        | _, _ =>
          IO.println s!"MISSING BODY {nm}"
          bodyMismatches := bodyMismatches + 1
  IO.println s!"Compared {count} signatures; mismatches={mismatches}. Compared {bodies} non-headline declaration bodies; structural differences={bodyMismatches}."
  if mismatches != 0 || bodyMismatches != 0 then
    throw (IO.userError "Challenge/Solution structural comparison failed")
