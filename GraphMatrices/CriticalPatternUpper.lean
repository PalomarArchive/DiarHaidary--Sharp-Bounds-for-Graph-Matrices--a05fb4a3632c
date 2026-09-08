import GraphMatrices.CriticalRoleCounts
import GraphMatrices.FloatingOccupationNorm
import GraphMatrices.FloatingOccupationDegree
import GraphMatrices.RegisterProductBounds

/-! The concrete finite cutoff bound for every minimum-separator occupation pattern. -/

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open FloatingComponentScalar GradedVacuumBound GradedProductBounds
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def connectedCreatorBudget (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (n T : ℕ) : ℝ :=
  Real.sqrt (((T + 1) * (n ^ Fintype.card (Interior G U V S C) +
    (2 * Fintype.card (Interior G U V S C)) * n ^ (Fintype.card (Interior G U V S C) - 1) *
      (1 + 2 * T) ^ (Fintype.card (Interior G U V S C) + 1)) : ℕ) : ℝ)

def floatingCreatorBudget (G : SimpleGraph α) (U V S : Finset α) (n T : ℕ) : ℝ :=
  ∏ C : FloatingComponent G U V S, connectedCreatorBudget G U V S C n T

def criticalCreatorBudget (G : SimpleGraph α) (U V S : Finset α) (n L T : ℕ) : ℝ :=
  sideCreatorBound G V S n L * floatingCreatorBudget G U V S n T * sideCreatorBound G U S n L

theorem floatingCreatorBudget_nonneg (G : SimpleGraph α) (U V S : Finset α) (n T : ℕ) :
    0 ≤ floatingCreatorBudget G U V S n T :=
  Finset.prod_nonneg (fun C _ => Real.sqrt_nonneg _)

theorem actual_critical_middle_banded (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α) :
    Banded (criticalMiddleBlock G U V F χ) (fun x => x.2.card) (fun x => x.2.card)
      (shapeEdgeCount G + ∑ _C : FloatingComponent G U V (signatureS G U V F), shapeEdgeCount G) :=
  criticalMiddleBlock_banded_of_components G U V F χ (fun _ => shapeEdgeCount G)
    (fun a C => componentFactor_banded G U V F C χ a)

theorem criticalMiddleBlock_mask_norm_le (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (hno : NoIsolatedInterior G U V) (χ : Fin n → Option α)
    (L T : ℕ)
    (hT : L + (shapeEdgeCount G +
      ∑ _C : FloatingComponent G U V (signatureS G U V F), shapeEdgeCount G) ≤ T) :
    spectralNorm (maskMatrix (criticalMiddleBlock G U V F χ)
      (fun x => x.2.card ≤ L) (fun x => x.2.card ≤ L)) ≤
        floatingCreatorBudget G U V (signatureS G U V F) n T := by
  rw [criticalMiddleBlock_eq_components]
  apply RegisterProductBounds.registerMiddle_mask_norm_le _ L L
    (floatingCreatorBudget_nonneg _ _ _ _ _ _)
  intro a
  apply critical_gate_product_cutoff_bound G U V F χ a (fun _ => shapeEdgeCount G)
    (fun C => connectedCreatorBudget G U V (signatureS G U V F) C n T) L L T
    (fun C => componentFactor_banded G U V F C χ a) _ hT
  intro C
  exact componentFactor_cutoff_norm_le G U V F C hno χ a T

/-- Every minimum-separator occupation pattern satisfies the complete finite
cutoff estimate, with all side, scalar, and block bounds proved for the actual model. -/
theorem critical_pattern_cutoff_bound (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (hno : NoIsolatedInterior G U V)
    (hS : IsMinimumSeparator G U V (signatureS G U V F))
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ i, right i ∈ V)
    (hUl : ∀ x ∈ U, ∃ i, left i = x) (hVr : ∀ x ∈ V, ∃ i, right i = x)
    (χ : Fin n → Option α) (Kout Kin L T : ℕ)
    (hL : Kin + (shapeEdgeCount G + (shapeEdgeCount G +
      ∑ _C : FloatingComponent G U V (signatureS G U V F), shapeEdgeCount G) + 0) ≤ L)
    (hT : L + (shapeEdgeCount G +
      ∑ _C : FloatingComponent G U V (signatureS G U V F), shapeEdgeCount G) ≤ T) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun x => x.2.card ≤ Kout) (fun x => x.2.card ≤ Kin)) ≤
        criticalCreatorBudget G U V (signatureS G U V F) n L T :=
  critical_pattern_sandwich_bound G U V F hS left right hl hr hUl hVr χ _ Kout Kin L _
    (actual_critical_middle_banded G U V F χ)
    (criticalMiddleBlock_mask_norm_le G U V F hno χ L T hT) hL

/-- A single cutoff choice works for all patterns, using only the shape's
vertex and edge counts; there is no component-count-dependent asymptotic choice. -/
theorem critical_pattern_cutoff_bound_uniform (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (hno : NoIsolatedInterior G U V)
    (hS : IsMinimumSeparator G U V (signatureS G U V F))
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ i, right i ∈ V)
    (hUl : ∀ x ∈ U, ∃ i, left i = x) (hVr : ∀ x ∈ V, ∃ i, right i = x)
    (χ : Fin n → Option α) (Kout Kin : ℕ) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun x => x.2.card ≤ Kout) (fun x => x.2.card ≤ Kin)) ≤
      criticalCreatorBudget G U V (signatureS G U V F) n
        (Kin + (Fintype.card α + 2) * shapeEdgeCount G)
        (Kin + (2 * Fintype.card α + 3) * shapeEdgeCount G) := by
  apply critical_pattern_cutoff_bound G U V F hno hS left right hl hr hUl hVr χ Kout Kin
  all_goals
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hc := floating_card_le_roles G U V (signatureS G U V F)
    have hm := Nat.mul_le_mul_right (shapeEdgeCount G) hc
    nlinarith

end
end GraphMatrices.GraphCriticalPatterns
