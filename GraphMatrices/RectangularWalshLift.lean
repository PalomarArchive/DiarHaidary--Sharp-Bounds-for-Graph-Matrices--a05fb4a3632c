import GraphMatrices.WalshFiniteL2
import GraphMatrices.OffDiagonalModel

namespace GraphMatrices.FiniteL2.WeightedONBasis

noncomputable section
open scoped BigOperators

variable {Ω I A B C : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [Fintype C]
variable (W : FiniteL2.WeightedONBasis Ω I)

/-- Multiplication by a rectangular random matrix in a complete finite basis. -/
def rectangularMulOp (M : Ω → Matrix A B ℝ) : Matrix (A × I) (B × I) ℝ :=
  fun out inp => W.coeff out.2 (fun x => M x out.1 inp.1 * W.basis inp.2 x)

theorem rectangularMulOp_eq_matrixMulOp (M : Ω → Matrix A A ℝ) [DecidableEq A] :
    W.rectangularMulOp M = W.matrixMulOp M := rfl

theorem rectangularMulOp_transpose (M : Ω → Matrix A B ℝ) :
    (W.rectangularMulOp M).transpose = W.rectangularMulOp (fun x => (M x).transpose) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [rectangularMulOp, Matrix.transpose_apply, coeff]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem rectangularMulOp_mul (M : Ω → Matrix A B ℝ) (N : Ω → Matrix B C ℝ) :
    W.rectangularMulOp M * W.rectangularMulOp N =
      W.rectangularMulOp (fun x => M x * N x) := by
  classical
  ext ⟨a, i⟩ ⟨c, j⟩
  rw [Matrix.mul_apply]
  simp only [rectangularMulOp, Fintype.sum_prod_type, Matrix.mul_apply]
  change (∑ b, ∑ k,
      W.coeff i (fun x => M x a b * W.basis k x) *
        W.coeff k (fun x => N x b c * W.basis j x)) =
    W.coeff i (fun x => (∑ b, M x a b * N x b c) * W.basis j x)
  have hfun :
      (fun x => (∑ b, M x a b * N x b c) * W.basis j x) =
        (fun x => ∑ b, (M x a b * N x b c) * W.basis j x) := by
    funext x
    rw [Finset.sum_mul]
  rw [hfun, W.coeff_sum]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ k, W.coeff i (fun x => M x a b * W.basis k x) *
        W.coeff k (fun x => N x b c * W.basis j x)) =
        ∑ k, W.coeff k (fun x => N x b c * W.basis j x) *
          W.coeff i (fun x => M x a b * W.basis k x) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
    _ = W.coeff i (fun x => M x a b *
          ∑ k, W.coeff k (fun y => N y b c * W.basis j y) * W.basis k x) := by
            symm
            exact W.coeff_mul_sum i (fun x => M x a b)
              (fun k => W.coeff k (fun y => N y b c * W.basis j y))
    _ = W.coeff i (fun x => M x a b * (N x b c * W.basis j x)) := by
            congr 1
            funext x
            rw [← W.reconstruct (fun y => N y b c * W.basis j y) x]
    _ = W.coeff i (fun x => (M x a b * N x b c) * W.basis j x) := by
            congr 2
            funext x
            ring

theorem rectangular_gram_vacuum_moment [DecidableEq A]
    (M : Ω → Matrix A B ℝ) (q : ℕ) :
    (∑ a, ((W.rectangularMulOp M * (W.rectangularMulOp M).transpose) ^ q)
      (a, W.vacuum) (a, W.vacuum)) =
      W.expect (fun x => Matrix.trace ((M x * (M x).transpose) ^ q)) := by
  rw [W.rectangularMulOp_transpose, W.rectangularMulOp_mul,
    W.rectangularMulOp_eq_matrixMulOp]
  exact W.matrix_vacuum_moment _ q

end
end GraphMatrices.FiniteL2.WeightedONBasis

namespace GraphMatrices.Walsh

noncomputable section
open scoped BigOperators

variable {E A B : Type*} [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B]

theorem rectangular_gram_vacuum_moment_independent
    (M : (E → Bool) → Matrix A B ℝ) (q : ℕ) :
    (∑ a, (((weightedONBasis (E := E)).rectangularMulOp M *
      ((weightedONBasis (E := E)).rectangularMulOp M).transpose) ^ q)
      (a, ∅) (a, ∅)) =
      independentSignLaw.expect (fun σ => Matrix.trace ((M σ * (M σ).transpose) ^ q)) := by
  rw [← weightedONBasis_expect]
  exact (weightedONBasis (E := E)).rectangular_gram_vacuum_moment M q

end
end GraphMatrices.Walsh
