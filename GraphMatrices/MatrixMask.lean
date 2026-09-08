import GraphMatrices.InjectiveBoundaryNorm

/-! Separable row and column masks are genuine operator compressions. -/

namespace GraphMatrices

noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def maskMatrix (A : Matrix ι κ ℝ) (rowPred : ι → Prop) (colPred : κ → Prop) :
    Matrix ι κ ℝ := by
  classical
  exact fun i j => if rowPred i ∧ colPred j then A i j else 0

theorem spectralNorm_maskMatrix_le (A : Matrix ι κ ℝ)
    (rowPred : ι → Prop) (colPred : κ → Prop) :
    spectralNorm (maskMatrix A rowPred colPred) ≤ spectralNorm A := by
  classical
  let e : {i // rowPred i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let f : {j // colPred j} ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
  have hrow : ∀ i, i ∉ Set.range e → ∀ j, maskMatrix A rowPred colPred i j = 0 := by
    intro i hi j
    have h : ¬rowPred i := fun hp => hi ⟨⟨i, hp⟩, rfl⟩
    simp [maskMatrix, h]
  have hcol : ∀ j, j ∉ Set.range f → ∀ i, maskMatrix A rowPred colPred i j = 0 := by
    intro j hj i
    have h : ¬colPred j := fun hp => hj ⟨⟨j, hp⟩, rfl⟩
    simp [maskMatrix, h]
  have hsub : (maskMatrix A rowPred colPred).submatrix e f = A.submatrix e f := by
    ext i j
    simp [maskMatrix, e, f, i.property, j.property]
  rw [← spectralNorm_submatrix_eq_of_support _ e f hrow hcol, hsub]
  exact spectralNorm_submatrix_le A e f

end
end GraphMatrices
