import GraphMatrices.ColorProjectionNorm
import GraphMatrices.FloatingComponents

namespace GraphMatrices

noncomputable section

theorem poolSignGraphMatrix_instances {α : Type*} (F₁ F₂ : Fintype α) (d₁ d₂ : DecidableEq α)
    {n r s : ℕ} (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    @ColorProjectionNorm.poolSignGraphMatrix α F₁ d₁ n r s G left right χ σ =
      @ColorProjectionNorm.poolSignGraphMatrix α F₂ d₂ n r s G left right χ σ := by
  cases Subsingleton.elim F₁ F₂
  cases Subsingleton.elim d₁ d₂
  rfl

theorem polynomialExponent_instances {α : Type*} (F₁ F₂ : Fintype α) (d₁ d₂ : DecidableEq α)
    (G : SimpleGraph α) (U V : Finset α) :
    @polynomialExponent α F₁ d₁ G U V = @polynomialExponent α F₂ d₂ G U V := by
  cases Subsingleton.elim F₁ F₂
  cases Subsingleton.elim d₁ d₂
  rfl

theorem logarithmicExponent_instances {α : Type*} (F₁ F₂ : Fintype α) (d₁ d₂ : DecidableEq α)
    (G : SimpleGraph α) (U V : Finset α) :
    @logarithmicExponent α F₁ d₁ G U V = @logarithmicExponent α F₂ d₂ G U V := by
  cases Subsingleton.elim F₁ F₂
  cases Subsingleton.elim d₁ d₂
  rfl

end
end GraphMatrices
