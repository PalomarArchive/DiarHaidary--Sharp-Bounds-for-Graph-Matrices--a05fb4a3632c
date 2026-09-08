import GraphMatrices.RectangularWalshLift
import GraphMatrices.ColorProjectionNorm
import GraphMatrices.WalshLocalDegree

set_option backward.isDefEq.respectTransparency false

namespace GraphMatrices.Walsh

noncomputable section
open scoped BigOperators symmDiff

variable {E A B J : Type*} [Fintype E] [DecidableEq E]
  [Fintype A] [Fintype B] [Fintype J]

theorem coeff_weightedONBasis (S : Finset E) (f : (E → Bool) → ℝ) :
    (weightedONBasis (E := E)).coeff S f = expectation (fun σ => character S σ * f σ) := by
  rw [expectation_eq_weighted_sum]
  unfold FiniteL2.WeightedONBasis.coeff weightedONBasis
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem coeff_character_mul (T S Q : Finset E) :
    (weightedONBasis (E := E)).coeff T (fun σ => character Q σ * character S σ) =
      if T = Q ∆ S then 1 else 0 := by
  rw [coeff_weightedONBasis]
  simp_rw [character_mul Q S]
  exact character_orthogonality T (Q ∆ S)

/-- The finite Walsh lift of every monomial flips exactly its occupied edge set. -/
theorem rectangular_lift_sum_characters (c : J → Matrix A B ℝ) (edges : J → Finset E)
    (out : A × Finset E) (inp : B × Finset E) :
    (weightedONBasis (E := E)).rectangularMulOp
      (fun σ => ∑ j, character (edges j) σ • c j) out inp =
      ∑ j, if out.2 = edges j ∆ inp.2 then c j out.1 inp.1 else 0 := by
  unfold FiniteL2.WeightedONBasis.rectangularMulOp
  rw [coeff_weightedONBasis]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [expectation_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  have heq (σ : E → Bool) :
      character out.2 σ * (character (edges j) σ * c j out.1 inp.1 *
        (weightedONBasis (E := E)).basis inp.2 σ) =
      c j out.1 inp.1 * (character out.2 σ *
        (character (edges j) σ * character inp.2 σ)) := by
    change _ * (_ * _ * character inp.2 σ) = _
    ring
  simp_rw [heq, expectation_const_mul, character_mul (edges j) inp.2,
    character_orthogonality]
  split_ifs <;> simp

end
end GraphMatrices.Walsh

namespace GraphMatrices.GraphWalshTransitions

noncomputable section
open scoped BigOperators symmDiff Classical
open ColorProjectionNorm OffDiagonalModel

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def embeddedEdges (G : SimpleGraph α) (φ : α → Fin n) (hφ : Function.Injective φ) :
    Finset (EdgeCoordinate n) := Finset.univ.map (embeddingEdge G φ hφ)

def assignmentEdges (G : SimpleGraph α) (φ : α → Fin n) : Finset (EdgeCoordinate n) :=
  if hφ : Function.Injective φ then embeddedEdges G φ hφ else ∅

theorem embeddedEdges_card (G : SimpleGraph α) (φ : α → Fin n) (hφ : Function.Injective φ) :
    (embeddedEdges G φ hφ).card = shapeEdgeCount G := by
  simp only [embeddedEdges, Finset.card_map, Finset.card_univ, shapeEdgeCount]
  exact SimpleGraph.card_edgeSet (G := G)

theorem assignmentEdges_card_le (G : SimpleGraph α) (φ : α → Fin n) :
    (assignmentEdges G φ).card ≤ shapeEdgeCount G := by
  by_cases hφ : Function.Injective φ
  · simp [assignmentEdges, hφ, embeddedEdges_card]
  · simp [assignmentEdges, hφ]

theorem shapeMonomial_eq_character (G : SimpleGraph α) (φ : α → Fin n)
    (hφ : Function.Injective φ) (σ : EdgeCoordinate n → Bool) :
    shapeMonomial G (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric φ =
      Walsh.character (assignmentEdges G φ) σ := by
  rw [shapeMonomial_offDiagonal_eq G φ hφ, Walsh.character_eq_prod]
  simp [assignmentEdges, hφ, embeddedEdges]

def boundaryCoefficient (left : Fin r ↪ α) (right : Fin s ↪ α)
    (φ : α → Fin n) : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  fun row col => if Compatible left right row col φ then 1 else 0

theorem graphMatrix_walsh_expansion (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (σ : EdgeCoordinate n → Bool) :
    offDiagonalGraphMatrix G left right σ =
      ∑ φ : α → Fin n, Walsh.character (assignmentEdges G φ) σ • boundaryCoefficient left right φ := by
  ext row col
  simp only [offDiagonalGraphMatrix, signGraphMatrix, graphMatrix,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, boundaryCoefficient, Compatible]
  apply Finset.sum_congr rfl
  intro φ _
  split_ifs with h₁
  · simp only [mul_one]
    exact shapeMonomial_eq_character G φ h₁.1 σ
  · simp

theorem graphMatrix_lift_entry (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (out : (Fin r → Fin n) × Finset (EdgeCoordinate n))
    (inp : (Fin s → Fin n) × Finset (EdgeCoordinate n)) :
    (Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
      (offDiagonalGraphMatrix (n := n) G left right) out inp =
      ∑ φ : α → Fin n, if Compatible left right out.1 inp.1 φ ∧
        out.2 = assignmentEdges G φ ∆ inp.2 then 1 else 0 := by
  have hfun : offDiagonalGraphMatrix (n := n) G left right =
      (fun σ => ∑ φ : α → Fin n, Walsh.character (assignmentEdges G φ) σ •
        boundaryCoefficient left right φ) := funext (graphMatrix_walsh_expansion G left right)
  rw [hfun]
  rw [Walsh.rectangular_lift_sum_characters]
  apply Finset.sum_congr rfl
  intro φ _
  unfold boundaryCoefficient
  split_ifs <;> simp_all

theorem graphMatrix_gram_vacuum_moment (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (q : ℕ) :
    (∑ row, (((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
      (offDiagonalGraphMatrix (n := n) G left right) *
      ((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
        (offDiagonalGraphMatrix (n := n) G left right)).transpose)^q) (row,∅) (row,∅)) =
      independentSignLaw.expect (offDiagonalGraphMoment (n := n) G left right q) :=
  Walsh.rectangular_gram_vacuum_moment_independent _ q

end
end GraphMatrices.GraphWalshTransitions
