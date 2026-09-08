import GraphMatrices.ScopeEdgeFamilies

/-! Literal critical-pattern matrix factorization with the separator label
register, actual disjoint pools, and exact embedding multiplicities. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def scopeLabel (tag : α → Fin 4) (k : Fin 4) (boundary : Fin r ↪ α)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (χ : Fin n → Option α) (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    Fin r → Fin n :=
  fun i => joinPoolScope χ tag k a b (scopeBoundary tag k boundary hb i)

theorem scopeLabel_one (tag : α → Fin 4) (boundary : Fin r ↪ α)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = 1)
    (χ : Fin n → Option α) (a : PoolParts χ tag) :
    scopeLabel tag 1 boundary hb χ a.1 a.2.1 = fun i => joinPoolParts χ tag a (boundary i) := by
  funext i
  exact congrFun (joinPoolParts_scope_one χ tag a).symm (scopeBoundary tag 1 boundary hb i)

theorem scopeLabel_two (tag : α → Fin 4) (boundary : Fin s ↪ α)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = 2)
    (χ : Fin n → Option α) (a : PoolParts χ tag) :
    scopeLabel tag 2 boundary hb χ a.1 a.2.2.1 = fun i => joinPoolParts χ tag a (boundary i) := by
  funext i
  exact congrFun (joinPoolParts_scope_two χ tag a).symm (scopeBoundary tag 2 boundary hb i)

theorem signature_left_boundary_scope (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (left : Fin r ↪ α) (hl : ∀ i, left i ∈ U) :
    ∀ i, separatorTag G U V (signatureS G U V F) (left i) = 0 ∨
      separatorTag G U V (signatureS G U V F) (left i) = 1 := by
  intro i
  have h := boundary_mem_sideVertices (G := G) (S := signatureS G U V F) (hl i)
  exact (Finset.mem_union.1 h).imp
    ((separatorTag_zero G U V (signatureS G U V F) (left i)).2)
    ((separatorTag_one (left i)).2)

theorem signature_right_boundary_scope (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (right : Fin s ↪ α) (hr : ∀ i, right i ∈ V) :
    ∀ i, separatorTag G U V (signatureS G U V F) (right i) = 0 ∨
      separatorTag G U V (signatureS G U V F) (right i) = 2 := by
  intro i
  have h := boundary_mem_sideVertices (G := G) (S := signatureS G U V F) (hr i)
  exact (Finset.mem_union.1 h).imp
    ((separatorTag_zero G U V (signatureS G U V F) (right i)).2)
    ((separatorTag_two (signature_separator G U V F) (right i)).2)

/-- A fixed abstract occupied-edge pattern in the forward U-to-V direction,
on the exact global colored embeddings and original off-diagonal edge space. -/
def poolPatternOperator (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (F : Finset (Sym2 α)) :
    Matrix ((Fin s → Fin n) × State (OffDiagonalModel.EdgeCoordinate n))
      ((Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) ℝ :=
  ∑ φ : PoolAssignment χ, registerAtom (fun i => φ.val (right i)) (fun i => φ.val (left i))
    (patternAtom (GraphWalshTransitions.assignmentEdges G φ.val)
      (actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property)
        (abstractPattern G F)))

theorem tuple_signature_atom_factor (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PoolParts χ (separatorTag G U V (signatureS G U V F))) :
    let tag := separatorTag G U V (signatureS G U V F)
    creationAtom (sideEdges G tag 2 χ a.1 a.2.2.1) *
      patternAtom (middleEdges G tag χ a.1 a.2.2.2)
        (filterPattern χ F (middleEdges G tag χ a.1 a.2.2.2)) *
      annihilationAtom (sideEdges G tag 1 χ a.1 a.2.1) =
    patternAtom (GraphWalshTransitions.assignmentEdges G (joinPoolParts χ tag a))
      (actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (abstractPattern G F)) := by
  dsimp only
  have ha := separatorTag_aligned (signature_separator G U V F)
  rw [sideEdges_two G _ ha χ a, sideEdges_one G _ ha χ a,
    middleEdges_tuple G _ ha χ a,
    filterPattern_actualEdges G χ _ (joinPoolParts_colored χ _ a), actualEdges_inter]
  exact signature_atom_factor G U V F (joinPoolParts χ _ a)
    (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ _ a))

/-- The exact occupied-pattern factorization. The middle factor still contains
all floating components together; their component product can now be inserted
without changing this identity. -/
theorem poolPatternOperator_factorization (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ i, right i ∈ V) (χ : Fin n → Option α) :
    let tag := separatorTag G U V (signatureS G U V F)
    let leftLabel := scopeLabel tag 1 left (signature_left_boundary_scope G U V F left hl) χ
    let rightLabel := scopeLabel tag 2 right (signature_right_boundary_scope G U V F right hr) χ
    poolPatternOperator G left right χ F =
      registerSide rightLabel (sideEdges G tag 2 χ) *
        registerMiddle (fun a => ∑ d : PartAssignment χ tag 3,
          patternAtom (middleEdges G tag χ a d) (filterPattern χ F (middleEdges G tag χ a d))) *
        (registerSide leftLabel (sideEdges G tag 1 χ)).transpose := by
  dsimp only
  symm
  rw [register_critical_contraction]
  simp only [Matrix.mul_sum, Matrix.sum_mul, registerAtom_sum]
  unfold poolPatternOperator
  rw [sum_poolAssignmentParts χ (separatorTag G U V (signatureS G U V F))]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  have hatom := tuple_signature_atom_factor G U V F χ (a, b, c, d)
  dsimp only at hatom
  rw [hatom, scopeLabel_one _ _ _ χ (a, b, c, d), scopeLabel_two _ _ _ χ (a, b, c, d)]

end
end GraphMatrices.GraphCriticalPatterns
