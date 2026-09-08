import GraphMatrices.CriticalOccupationDegree
import GraphMatrices.GradedProductBounds

/-! Assembly of the literal critical separator factors under occupation cutoffs. -/

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open GradedVacuumBound GradedProductBounds
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def criticalMiddleBlock (G : SimpleGraph α) (U V : Finset α) (F : Finset (Sym2 α))
    (χ : Fin n → Option α) :=
  registerMiddle (fun a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0 =>
    ∑ b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3,
      patternAtom (middleEdges G (separatorTag G U V (signatureS G U V F)) χ a b)
        (filterPattern χ F (middleEdges G (separatorTag G U V (signatureS G U V F)) χ a b)))

theorem criticalMiddleBlock_eq_components (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α) :
    criticalMiddleBlock G U V F χ = registerMiddle (fun a =>
      separatorGate G U V F χ a * finiteProduct (fun C => componentFactor G U V F C χ a)) := by
  unfold criticalMiddleBlock
  congr 1
  funext a
  exact middle_sum_component_factorization G U V F χ a

theorem criticalMiddleBlock_banded_of_components (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (d : FloatingComponent G U V (signatureS G U V F) → ℕ)
    (hC : ∀ a C, Banded (componentFactor G U V F C χ a) Finset.card Finset.card (d C)) :
    Banded (criticalMiddleBlock G U V F χ) (fun x => x.2.card) (fun x => x.2.card)
      (shapeEdgeCount G + ∑ C, d C) := by
  rw [criticalMiddleBlock_eq_components]
  apply registerMiddle_banded
  intro a
  exact banded_mul _ _ Finset.card Finset.card Finset.card _ _
    (separatorGate_banded G U V F χ a)
    (finite_product_banded (fun C => componentFactor G U V F C χ a) Finset.card d (hC a))

theorem critical_gate_product_cutoff_bound (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0)
    (d : FloatingComponent G U V (signatureS G U V F) → ℕ)
    (B : FloatingComponent G U V (signatureS G U V F) → ℝ) (Kout Kin T : ℕ)
    (hBand : ∀ C, Banded (componentFactor G U V F C χ a) Finset.card Finset.card (d C))
    (hNorm : ∀ C, spectralNorm (cutoff (componentFactor G U V F C χ a) Finset.card T) ≤ B C)
    (hT : Kin + (shapeEdgeCount G + ∑ C, d C) ≤ T) :
    spectralNorm (maskMatrix
      (separatorGate G U V F χ a * finiteProduct (fun C => componentFactor G U V F C χ a))
      (fun Ω => Ω.card ≤ Kout) (fun Ω => Ω.card ≤ Kin)) ≤ ∏ C, B C := by
  have h := spectralNorm_mask_gate_product_le (separatorGate G U V F χ a)
    (fun C => componentFactor G U V F C χ a) Finset.card (shapeEdgeCount G) d Kout Kin T
    (separatorGate_banded G U V F χ a) hBand hT
  have hg : spectralNorm (cutoff (separatorGate G U V F χ a) Finset.card T) ≤ 1 :=
    (spectralNorm_maskMatrix_le _ _ _).trans (separatorGate_norm_le_one G U V F χ a)
  have hp : (∏ C, spectralNorm (cutoff (componentFactor G U V F C χ a) Finset.card T)) ≤ ∏ C, B C :=
    Finset.prod_le_prod (fun C _ => spectralNorm_nonneg _) (fun C _ => hNorm C)
  have hm := mul_le_mul hg hp
    (Finset.prod_nonneg (fun C _ => spectralNorm_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1)
  exact h.trans (by simpa only [one_mul] using hm)

/-- The rectangular sandwich step uses the already proved actual side norms.
Its middle hypotheses are discharged by the connected-component product estimate. -/
theorem critical_pattern_sandwich_bound (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (hS : IsMinimumSeparator G U V (signatureS G U V F))
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ i, right i ∈ V)
    (hUl : ∀ x ∈ U, ∃ i, left i = x) (hVr : ∀ x ∈ V, ∃ i, right i = x)
    (χ : Fin n → Option α) (m Kout Kin L : ℕ) (B : ℝ)
    (hBand : Banded (criticalMiddleBlock G U V F χ)
      (fun x => x.2.card) (fun x => x.2.card) m)
    (hMid : spectralNorm (maskMatrix (criticalMiddleBlock G U V F χ)
      (fun x => x.2.card ≤ L) (fun x => x.2.card ≤ L)) ≤ B)
    (hL : Kin + (shapeEdgeCount G + m + 0) ≤ L) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun x => x.2.card ≤ Kout) (fun x => x.2.card ≤ Kin)) ≤
      sideCreatorBound G V (signatureS G U V F) n L * B *
        sideCreatorBound G U (signatureS G U V F) n L := by
  let tag := separatorTag G U V (signatureS G U V F)
  let leftLabel := scopeLabel tag 1 left (signature_left_boundary_scope G U V F left hl) χ
  let rightLabel := scopeLabel tag 2 right (signature_right_boundary_scope G U V F right hr) χ
  let A := registerSide rightLabel (sideEdges G tag 2 χ)
  let C := registerSide leftLabel (sideEdges G tag 1 χ)
  have hA : Banded A (fun x => x.2.card) (fun x => x.2.card) (shapeEdgeCount G) :=
    registerSide_banded _ _ _ (fun a b => sideEdges_card_le G tag 2 χ a b)
  have hC : Banded C.transpose (fun x => x.2.card) (fun x => x.2.card) 0 :=
    registerSide_transpose_banded _ _ _ (fun a b => sideEdges_card_le G tag 1 χ a b)
  have heq : poolPatternOperator G left right χ F = A * criticalMiddleBlock G U V F χ * C.transpose :=
    poolPatternOperator_factorization G U V F left right hl hr χ
  rw [heq]
  have hprod := spectralNorm_mask_triple_le A (criticalMiddleBlock G U V F χ) C.transpose
    (fun x => x.2.card) (fun x => x.2.card) (fun x => x.2.card) (fun x => x.2.card)
    (shapeEdgeCount G) m 0 Kout Kin L hA hBand hC hL
  have hright := actual_registerSide_mask_norm_le G V U (signatureS G U V F) hS.symm
    tag 2 (by decide) (separatorTag_zero G U V _) (separatorTag_two hS.1)
    right hr hVr (signature_right_boundary_scope G U V F right hr) χ (fun x => x.2.card ≤ L) L
  have hleft := actual_registerSide_mask_norm_le G U V (signatureS G U V F) hS
    tag 1 (by decide) (separatorTag_zero G U V _) separatorTag_one
    left hl hUl (signature_left_boundary_scope G U V F left hl) χ (fun x => x.2.card ≤ L) L
  have hleftT : spectralNorm (maskMatrix C.transpose (fun x => x.2.card ≤ L) (fun x => x.2.card ≤ L)) ≤
      sideCreatorBound G U (signatureS G U V F) n L := by
    rw [maskMatrix_transpose, spectralNorm_transpose]
    exact hleft
  exact hprod.trans (mul_le_mul
    (mul_le_mul hright hMid (spectralNorm_nonneg _) (sideCreatorBound_nonneg _ _ _ _ _)) hleftT
    (spectralNorm_nonneg _) (mul_nonneg (sideCreatorBound_nonneg _ _ _ _ _)
      ((spectralNorm_nonneg _).trans hMid)))

end
end GraphMatrices.GraphCriticalPatterns
