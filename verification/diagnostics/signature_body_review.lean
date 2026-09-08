import Lean
/-! Local diagnostic only: inspection of two compiled environments, not an
independent proof checker or a replacement for Comparator. -/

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
  for (nm, ca) in challenge.constants.toList do
    if "GraphMatrices.".isPrefixOf nm.toString then
      let some cb := solution.find? nm | throw (IO.userError s!"Missing solution declaration: {nm}")
      let ls := ca.levelParams.mapIdx (fun i _ => Level.param (Name.num `reviewLevel i))
      let normA := fun (e : Expr) => reviewEraseBinderNames (e.instantiateLevelParams ca.levelParams ls)
      let normB := fun (e : Expr) => reviewEraseBinderNames (e.instantiateLevelParams cb.levelParams ls)
      if ca.levelParams.length != cb.levelParams.length || !((normA ca.type).equal (normB cb.type)) then
        IO.println s!"TYPE MISMATCH {nm}"
        mismatches := mismatches + 1
      count := count + 1
      if let .defnInfo da := ca then
        if let some vb := cb.value? then
          bodies := bodies + 1
          if !((normA da.value).equal (normB vb)) then
            IO.println s!"BODY DIFFERENCE {nm}"
            bodyMismatches := bodyMismatches + 1
  IO.println s!"Compared {count} signatures; mismatches={mismatches}. Compared {bodies} definition bodies; structural differences={bodyMismatches}."
