import GraphMatrices.FloatingOccupationFactors
import GraphMatrices.CriticalOccupationDegree

/-! Actual edge count and occupation grade propagation for floating factors. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization OccupationCreation OccupationCreation.Colored
open FloatingComponentScalar RootedComponentPrimitive GradedVacuumBound
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem componentEdges_card_le (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (χ : Fin n → Option α)
    (ρ : RootLabels (n := n) S) (hρ : ∀ z, χ (ρ z)=some z.val)
    (ψ : ComponentAssignment G U V S C χ) :
    (componentEdges G U V S C χ ρ hρ ψ).card ≤ shapeEdgeCount G := by
  unfold componentEdges edges
  rw [GhostEmbedding.realEdges_image _ _ _
    (fun d => primitive_good_of_pool_labels G U V S C χ
      (fun _ => Function.Embedding.refl _) ψ.val ψ.property d)]
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  exact (Fintype.card_le_of_injective
    (Subtype.val : EdgeRole G U V S C → G.edgeSet) Subtype.val_injective).trans_eq
      (SimpleGraph.card_edgeSet (G := G))

theorem componentFactor_banded (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    Banded (componentFactor G U V F C χ a) Finset.card Finset.card (shapeEdgeCount G) := by
  intro target source h
  simp only [componentFactor,Matrix.sum_apply] at h
  obtain ⟨ψ,_,hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hrem : ComponentRemoved G U V F C
  · simp only [hrem,if_true] at hψ
    have hc : creationAtom
        (componentEdges G U V (signatureS G U V F) C χ
          (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
          (fun z => a.property ⟨z.val,(separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩) ψ)
        source target ≠ 0 := by
      simpa only [←creationAtom_transpose,Matrix.transpose_apply] using hψ
    exact (creationAtom_grades _ _ _ hc).2.trans (Nat.le_add_right _ _)
  · simp only [hrem,if_false] at hψ
    exact (creationAtom_grades _ _ _ hψ).1.trans
      (Nat.add_le_add_left (componentEdges_card_le G U V _ C χ _ _ ψ) _)

end
end GraphMatrices.GraphCriticalPatterns
