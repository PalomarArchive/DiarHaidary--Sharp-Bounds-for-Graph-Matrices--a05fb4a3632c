import GraphMatrices.SeparatorSideBounds
import GraphMatrices.SeparatorBlocks
import GraphMatrices.IndependentSandwich

/-! The actual graph-matrix norm preserves a separator diagonal extreme in expectation. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColorProjectionNorm SeparatorGauge ColoredSecondMoment IndependentSandwich OffDiagonalModel

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

theorem exists_valid_maximizer (χ : Fin n → Option α) (tag : α → Fin 4)
    (hv : ∃ a, ValidSeparator χ tag a) (D : (Part tag 0 → Fin n) → ℝ) :
    ∃ a, ValidSeparator χ tag a ∧ ∀ b, ValidSeparator χ tag b → |D b| ≤ |D a| := by
  have hn : (Finset.univ.filter (ValidSeparator χ tag)).Nonempty := by
    obtain ⟨a, ha⟩ := hv
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (ValidSeparator χ tag))
    (fun a => |D a|) hn
  exact ⟨a, (Finset.mem_filter.mp ha).2,
    fun b hb => hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩

def validMaximizer (χ : Fin n → Option α) (tag : α → Fin 4)
    (hv : ∃ a, ValidSeparator χ tag a) (D : (Part tag 0 → Fin n) → ℝ) : Part tag 0 → Fin n :=
  Classical.choose (exists_valid_maximizer χ tag hv D)

theorem validMaximizer_valid (χ : Fin n → Option α) (tag : α → Fin 4)
    (hv : ∃ a, ValidSeparator χ tag a) (D : (Part tag 0 → Fin n) → ℝ) :
    ValidSeparator χ tag (validMaximizer χ tag hv D) :=
  (Classical.choose_spec (exists_valid_maximizer χ tag hv D)).1

def maximumDiagonal (χ : Fin n → Option α) (tag : α → Fin 4)
    (hv : ∃ a, ValidSeparator χ tag a) (D : (Part tag 0 → Fin n) → ℝ) : ℝ :=
  |D (validMaximizer χ tag hv D)|

theorem le_maximumDiagonal (χ : Fin n → Option α) (tag : α → Fin 4)
    (hv : ∃ a, ValidSeparator χ tag a) (D : (Part tag 0 → Fin n) → ℝ)
    (a : Part tag 0 → Fin n) (ha : ValidSeparator χ tag a) :
    |D a| ≤ maximumDiagonal χ tag hv D :=
  (Classical.choose_spec (exists_valid_maximizer χ tag hv D)).2 a ha

/-- Report 98 (4.4)--(5.3), with the actual independent sign law, actual graph factors,
and the explicit positive side-column constants already derived from their moments. -/
theorem expected_pool_norm_ge_separator_maximum
    (G : SimpleGraph α) (U V S : Finset α) (hS : IsMinimumSeparator G U V S)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ j, right j ∈ V)
    (hUl : ∀ x ∈ U, ∃ i, left i = x) (hVr : ∀ x ∈ V, ∃ j, right j = x)
    (χ : Fin n → Option α) (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    sideLowerConstant G (separatorTag G U V S) 1 m *
      sideLowerConstant G (separatorTag G U V S) 2 m *
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        maximumDiagonal χ (separatorTag G U V S) (exists_validSeparator χ _ m hm0 hm)
          (diagonalFactor G (separatorTag G U V S) χ (offDiagonalInput σ)
            (offDiagonalInput_isSignMatrix σ).symmetric)) ≤
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
  let tag := separatorTag G U V S
  let L := fun σ : EdgeCoordinate n → Bool => leftFactor G tag left
    (separatorTag_left_boundary left hl) χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric
  let R := fun σ : EdgeCoordinate n → Bool => rightFactor G tag right
    (separatorTag_right_boundary hS.1 right hr) χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric
  let D := fun σ : EdgeCoordinate n → Bool => diagonalFactor G tag χ
    (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric
  let hv := exists_validSeparator χ tag m hm0 hm
  let sel := fun σ => validMaximizer χ tag hv (D σ)
  have hL : DependsOnValue (primitivePart χ tag 1) L :=
    leftFactor_eq_of_signs_eq G tag left _ χ
  have hR : DependsOnValue (primitivePart χ tag 2) R :=
    rightFactor_eq_of_signs_eq G tag right _ χ
  have hD : DependsOnValue (primitivePart χ tag 0 ∪ primitivePart χ tag 3) D :=
    diagonalFactor_eq_of_signs_eq G tag χ
  have hs : DependsOnValue (primitivePart χ tag 0 ∪ primitivePart χ tag 3) sel := by
    intro σ τ h
    exact congrArg (validMaximizer χ tag hv) (hD σ τ h)
  have hDL : Disjoint (primitivePart χ tag 0 ∪ primitivePart χ tag 3) (primitivePart χ tag 1) :=
    Finset.disjoint_union_left.mpr ⟨primitivePart_disjoint χ tag _ _ (by decide),
      primitivePart_disjoint χ tag _ _ (by decide)⟩
  have hDR : Disjoint (primitivePart χ tag 0 ∪ primitivePart χ tag 3) (primitivePart χ tag 2) :=
    Finset.disjoint_union_left.mpr ⟨primitivePart_disjoint χ tag _ _ (by decide),
      primitivePart_disjoint χ tag _ _ (by decide)⟩
  have hLR : Disjoint (primitivePart χ tag 1) (primitivePart χ tag 2) :=
    primitivePart_disjoint χ tag _ _ (by decide)
  have hgL := leftFactor_gauge hS left hl hUl χ
  have hgR := rightFactor_gauge hS right hr hVr χ
  have hmeanL (σ : EdgeCoordinate n → Bool) :
      sideLowerConstant G tag 1 m ≤ independentSignLaw.expect (fun τ => ‖column (L τ) (sel σ)‖) :=
    leftFactor_mean_lower hS left hl hUl χ (sel σ) (validMaximizer_valid χ tag hv (D σ)) m hm0 hm
  have hmeanR (σ : EdgeCoordinate n → Bool) :
      sideLowerConstant G tag 2 m ≤ independentSignLaw.expect (fun τ => ‖column (R τ).transpose (sel σ)‖) :=
    rightFactor_mean_lower hS right hr hVr χ (sel σ) (validMaximizer_valid χ tag hv (D σ)) m hm0 hm
  have h := selected_sandwich_lower L D R _ _ _ hL hD hR hDL hDR hLR sel hs hgL hgR
    (sideLowerConstant G tag 1 m) (sideLowerConstant G tag 2 m)
    (sideLowerConstant_pos G tag 1 m hm0).le (sideLowerConstant_pos G tag 2 m hm0).le hmeanL hmeanR
  have heq (σ : EdgeCoordinate n → Bool) :
      L σ * (Matrix.diagonal (D σ) * R σ) = poolSignGraphMatrix G left right χ σ :=
    (separator_poolGraphMatrix_eq_LDR G U V S hS.1 left right hl hr χ _ _).symm
  simp_rw [heq] at h
  exact h

/-- The separator-extreme lower estimate transferred to the original uncolored
graph matrix, with the exact boundary-fixing automorphism factor. -/
theorem expected_graph_norm_ge_separator_maximum
    (G : SimpleGraph α) (U V S : Finset α) (hS : IsMinimumSeparator G U V S)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ j, right j ∈ V)
    (hUl : ∀ x ∈ U, ∃ i, left i = x) (hVr : ∀ x ∈ V, ∃ j, right j = x)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) *
      (sideLowerConstant G (separatorTag G U V S) 1 m *
        sideLowerConstant G (separatorTag G U V S) 2 m *
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          maximumDiagonal χ (separatorTag G U V S) (exists_validSeparator χ _ m hm0 hm)
            (diagonalFactor G (separatorTag G U V S) χ (offDiagonalInput σ)
              (offDiagonalInput_isSignMatrix σ).symmetric))) ≤
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (offDiagonalGraphMatrix G left right σ)) :=
  (mul_le_mul_of_nonneg_left
    (expected_pool_norm_ge_separator_maximum G U V S hS left right hl hr hUl hVr χ m hm0 hm)
    (Nat.cast_nonneg _)).trans (expected_norm_pool_lower_comparison G left right hcovered χ)

end
end GraphMatrices.SeparatorFactorization
