import GraphMatrices.GraphMatrix
import GraphMatrices.SpectralNorm

/-! Removing the zero rows and columns indexed by noninjective boundary maps
preserves the Euclidean operator norm exactly. This reconciles the finite-function
matrix representation with the injective boundary tuples in report 96. -/

namespace GraphMatrices

noncomputable section

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-- A matrix supported on chosen rows and columns is exactly its zero-padded compression. -/
theorem matrix_eq_zeroPadded_submatrix (A : Matrix m n ℝ) (e : p ↪ m) (f : q ↪ n)
    (hrow : ∀ i, i ∉ Set.range e → ∀ j, A i j = 0)
    (hcol : ∀ j, j ∉ Set.range f → ∀ i, A i j = 0) :
    A = (restrictionMatrix e).transpose * A.submatrix e f * restrictionMatrix f := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range f
    · obtain ⟨b, rfl⟩ := hj
      simp [Matrix.mul_apply, restrictionMatrix, Matrix.transpose_apply,
        Matrix.submatrix_apply, ite_mul, mul_ite, e.injective.eq_iff, f.injective.eq_iff]
    · have hfj (b : q) : f b ≠ j := fun h => hj ⟨b, h⟩
      rw [hcol j hj]
      simp [Matrix.mul_apply, restrictionMatrix, Matrix.transpose_apply,
        Matrix.submatrix_apply, hfj]
  · have hei (a : p) : e a ≠ i := fun h => hi ⟨a, h⟩
    rw [hrow i hi]
    simp [Matrix.mul_apply, restrictionMatrix, Matrix.transpose_apply,
      Matrix.submatrix_apply, hei]

/-- Removing identically zero rows and columns changes no Euclidean operator norm. -/
theorem spectralNorm_submatrix_eq_of_support (A : Matrix m n ℝ) (e : p ↪ m) (f : q ↪ n)
    (hrow : ∀ i, i ∉ Set.range e → ∀ j, A i j = 0)
    (hcol : ∀ j, j ∉ Set.range f → ∀ i, A i j = 0) :
    spectralNorm (A.submatrix e f) = spectralNorm A := by
  apply le_antisymm (spectralNorm_submatrix_le A e f)
  calc
    spectralNorm A = spectralNorm
        ((restrictionMatrix e).transpose * A.submatrix e f * restrictionMatrix f) :=
      congrArg spectralNorm (matrix_eq_zeroPadded_submatrix A e f hrow hcol)
    _ ≤ spectralNorm ((restrictionMatrix e).transpose * A.submatrix e f) *
        spectralNorm (restrictionMatrix f) := spectralNorm_mul _ _
    _ ≤ (spectralNorm (restrictionMatrix e).transpose * spectralNorm (A.submatrix e f)) *
        spectralNorm (restrictionMatrix f) :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul _ _) (spectralNorm_nonneg _)
    _ ≤ (1 * spectralNorm (A.submatrix e f)) * 1 := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_right _ (spectralNorm_nonneg _)
        rw [spectralNorm_transpose]
        exact restrictionMatrix_spectralNorm_le e
      · exact restrictionMatrix_spectralNorm_le f
      · exact spectralNorm_nonneg _
      · exact mul_nonneg zero_le_one (spectralNorm_nonneg _)
    _ = _ := by ring

/-- Injective tuples viewed as a subset of all tuples. -/
def boundaryIndexEmbedding (r n : ℕ) : (Fin r ↪ Fin n) ↪ (Fin r → Fin n) where
  toFun e := e
  inj' _ _ h := DFunLike.coe_injective h

variable {α : Type*} [Fintype α] [DecidableEq α] {N r s : ℕ}

/-- The graph matrix indexed by exactly the injective boundary assignments of report 96. -/
def injectiveBoundaryGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : ∀ i j, W i j = W j i) :
    Matrix (Fin r ↪ Fin N) (Fin s ↪ Fin N) ℝ :=
  (graphMatrix G left right W hW).submatrix
    (boundaryIndexEmbedding r N) (boundaryIndexEmbedding s N)

/-- The actual graph-matrix norm agrees exactly with the injective-tuple convention. -/
theorem spectralNorm_injectiveBoundaryGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : ∀ i j, W i j = W j i) :
    spectralNorm (injectiveBoundaryGraphMatrix G left right W hW) =
      spectralNorm (graphMatrix G left right W hW) := by
  apply spectralNorm_submatrix_eq_of_support
  · intro row hrow col
    apply graphMatrix_zero_of_row_not_injective G left right W hW row col
    intro hinj
    exact hrow ⟨⟨row, hinj⟩, rfl⟩
  · intro col hcol row
    apply graphMatrix_zero_of_col_not_injective G left right W hW row col
    intro hinj
    exact hcol ⟨⟨col, hinj⟩, rfl⟩

end

end GraphMatrices
