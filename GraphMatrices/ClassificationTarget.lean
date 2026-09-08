import GraphMatrices.FloatingComponents
import GraphMatrices.OffDiagonalModel
import GraphMatrices.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The exact, unconditional formalization target for report 96.
This file defines the proposition proved unconditionally in FullClassification.lean.
-/

namespace GraphMatrices.Classification

noncomputable section

/-- A fixed finite simple graph with two ordered, possibly overlapping boundaries. -/
structure Shape where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  leftSize : ℕ
  rightSize : ℕ
  left : Fin leftSize ↪ Fin vertexCount
  right : Fin rightSize ↪ Fin vertexCount

def Shape.leftVertices (H : Shape) : Finset (Fin H.vertexCount) :=
  Finset.univ.image H.left

def Shape.rightVertices (H : Shape) : Finset (Fin H.vertexCount) :=
  Finset.univ.image H.right

def Shape.f (H : Shape) : ℝ :=
  polynomialExponent H.graph H.leftVertices H.rightVertices

def Shape.g (H : Shape) : ℝ :=
  logarithmicExponent H.graph H.leftVertices H.rightVertices

/-- The rate uses real powers; the half-integer exponents are not rounded. -/
def Shape.rate (H : Shape) (n : ℕ) : ℝ :=
  (n : ℝ) ^ H.f * (Real.log (2 * (n : ℝ))) ^ H.g

/-- Actual Euclidean operator norm of the injective sign graph matrix.
The function-indexed matrix includes zero rows and columns for noninjective
boundary tuples, as proved in GraphMatrix.lean. -/
def Shape.randomNorm (H : Shape) (n : ℕ)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : ℝ :=
  spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix H.graph H.left H.right σ)

/-- A literal finite expectation under the constructed independent fair-bit law. -/
def Shape.expectedNorm (H : Shape) (n : ℕ) : ℝ :=
  independentSignLaw.expect (H.randomNorm n)

/-- The positive-p size of the actual norm, not its unrooted p-th moment. -/
def Shape.normMoment (H : Shape) (p : ℝ) (n : ℕ) : ℝ :=
  (independentSignLaw.expect (fun σ => (H.randomNorm n σ) ^ p)) ^ (1 / p)

theorem Shape.randomNorm_nonneg (H : Shape) (n : ℕ)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : 0 ≤ H.randomNorm n σ :=
  spectralNorm_nonneg _

theorem Shape.expectedNorm_nonneg (H : Shape) (n : ℕ) : 0 ≤ H.expectedNorm n :=
  independentSignLaw.expect_nonneg (H.randomNorm_nonneg n)

theorem Shape.normMoment_nonneg (H : Shape) (p : ℝ) (n : ℕ) :
    0 ≤ H.normMoment p n :=
  Real.rpow_nonneg
    (independentSignLaw.expect_nonneg
      (fun σ => Real.rpow_nonneg (H.randomNorm_nonneg n σ) p)) _

@[simp] theorem Shape.normMoment_one (H : Shape) (n : ℕ) :
    H.normMoment 1 n = H.expectedNorm n := by
  simp [normMoment, expectedNorm]

theorem Shape.rate_pos (H : Shape) {n : ℕ} (hn : 0 < n) : 0 < H.rate n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (Real.rpow_pos_of_pos hn' _)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)

theorem Shape.exponents_nonneg (H : Shape) : 0 ≤ H.f ∧ 0 ≤ H.g :=
  ⟨polynomialExponent_nonneg _ _ _, logarithmicExponent_nonneg _ _ _⟩

/-- Report 96, Theorem 1, with every quantifier and both constants explicit.
There are no analytic estimates among its hypotheses. -/
def FullClassificationStatement : Prop :=
  ∀ (H : Shape) (p : ℝ), 0 < p →
    ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * H.rate n ≤ H.normMoment p n ∧
          H.normMoment p n ≤ C * H.rate n

/-- The expected-norm specialization, proved in FullClassification.lean. -/
def ExpectedClassificationStatement : Prop :=
  ∀ H : Shape, ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * H.rate n ≤ H.expectedNorm n ∧ H.expectedNorm n ≤ C * H.rate n

theorem expected_of_full (h : FullClassificationStatement) :
    ExpectedClassificationStatement := by
  intro H
  simpa only [Shape.normMoment_one] using h H 1 zero_lt_one

end
end GraphMatrices.Classification
