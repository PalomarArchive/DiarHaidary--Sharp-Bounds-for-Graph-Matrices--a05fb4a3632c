import GraphMatrices.ClassificationTarget
import GraphMatrices.SchurBound
import GraphMatrices.GradedVacuumBound

namespace GraphMatrices

noncomputable section
open scoped Classical BigOperators

theorem spectralNorm_const_one_unique {I J : Type*} [Fintype I] [Fintype J]
    [Unique I] [Unique J] [DecidableEq I] [DecidableEq J] :
    spectralNorm (fun (_ : I) (_ : J) => (1 : ℝ)) = 1 := by
  apply le_antisymm
  · have h := spectralNorm_schur (fun (_ : I) (_ : J) => (1 : ℝ))
      (R := 1) (C := 1) (by norm_num) (by norm_num)
      (by intro i; simp) (by intro j; simp)
    simpa using h
  · simpa using abs_entry_le_spectralNorm (fun (_ : I) (_ : J) => (1 : ℝ)) default default

theorem graphMatrix_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    {r s n : ℕ} (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) :
    graphMatrix G left right W hW = fun _ _ => 1 := by
  letI : IsEmpty (Fin r) := ⟨fun i => isEmptyElim (left i)⟩
  letI : IsEmpty (Fin s) := ⟨fun i => isEmptyElim (right i)⟩
  have hG : G=⊥ := by ext x y; exact isEmptyElim x
  subst G
  ext row col
  simp [graphMatrix,Function.Injective]
  apply Finset.prod_eq_one
  intro e he
  induction e using Sym2.ind with
  | _ a b => exact isEmptyElim a

theorem exponents_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (G : SimpleGraph α) (U V : Finset α) :
    polynomialExponent G U V=0 ∧ logarithmicExponent G U V=0 := by
  have hc : Fintype.card α=0 := Fintype.card_eq_zero
  have hs : minimumSeparatorSize G U V=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ minimumSeparatorSize_le_card _ _ _)
  have hi : isolatedInteriorCount G U V=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ isolatedInteriorCount_le_card _ _ _)
  have hb : maximumAttachedFloatingCount G U V=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ maximumAttachedFloatingCount_le_card _ _ _)
  simp [polynomialExponent,logarithmicExponent,hs,hi,hb,hc]

theorem graphNorm_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    {r s n : ℕ} (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ)=1 := by
  letI : IsEmpty (Fin r) := ⟨fun i => isEmptyElim (left i)⟩
  letI : IsEmpty (Fin s) := ⟨fun i => isEmptyElim (right i)⟩
  unfold OffDiagonalModel.offDiagonalGraphMatrix signGraphMatrix
  rw [graphMatrix_of_isEmpty]
  exact spectralNorm_const_one_unique

namespace Classification

theorem Shape.exponents_zero_of_empty (H : Shape) (hh : H.vertexCount=0) :
    H.f=0 ∧ H.g=0 := by
  have hc : Fintype.card (Fin H.vertexCount)=0 := by simp [hh]
  have hs : minimumSeparatorSize H.graph H.leftVertices H.rightVertices=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ minimumSeparatorSize_le_card _ _ _)
  have hi : isolatedInteriorCount H.graph H.leftVertices H.rightVertices=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ isolatedInteriorCount_le_card _ _ _)
  have hb : maximumAttachedFloatingCount H.graph H.leftVertices H.rightVertices=0 :=
    Nat.eq_zero_of_le_zero (hc ▸ maximumAttachedFloatingCount_le_card _ _ _)
  simp [Shape.f,Shape.g,polynomialExponent,logarithmicExponent,hs,hi,hb,hc]

theorem Shape.rate_of_empty (H : Shape) (hh : H.vertexCount=0) (n : ℕ) : H.rate n=1 := by
  obtain ⟨hf,hg⟩ := H.exponents_zero_of_empty hh
  simp [Shape.rate,hf,hg]

theorem Shape.randomNorm_of_empty (H : Shape) (hh : H.vertexCount=0) (n : ℕ)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : H.randomNorm n σ=1 := by
  letI : IsEmpty (Fin H.vertexCount) := hh ▸ inferInstance
  letI : IsEmpty (Fin H.leftSize) := ⟨fun i => isEmptyElim (H.left i)⟩
  letI : IsEmpty (Fin H.rightSize) := ⟨fun i => isEmptyElim (H.right i)⟩
  unfold Shape.randomNorm OffDiagonalModel.offDiagonalGraphMatrix signGraphMatrix
  rw [graphMatrix_of_isEmpty]
  exact spectralNorm_const_one_unique

theorem Shape.normMoment_of_empty (H : Shape) (hh : H.vertexCount=0) (p : ℝ) (n : ℕ) :
    H.normMoment p n=1 := by
  unfold Shape.normMoment
  simp_rw [H.randomNorm_of_empty hh n]
  simp

theorem empty_shape_classification (H : Shape) (hh : H.vertexCount=0) (p : ℝ) :
    ∃ c C : ℝ, 0<c ∧ c≤C ∧ ∃N : ℕ, ∀n : ℕ,N≤n →
      c*H.rate n≤H.normMoment p n ∧ H.normMoment p n≤C*H.rate n := by
  refine ⟨1,1,by norm_num,le_refl _,0,?_⟩
  intro n hn
  simp [H.rate_of_empty hh,H.normMoment_of_empty hh]

end Classification
end
end GraphMatrices
