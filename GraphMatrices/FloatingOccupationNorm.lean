import GraphMatrices.FloatingOccupationDegree
import GraphMatrices.RootedScalarCreation

/-! The scalar creation estimate instantiated to every actual floating factor,
including its annihilation orientation and both occupation cutoffs. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization OccupationCreation OccupationCreation.Colored
open FloatingComponentScalar RootedComponentPrimitive RootedScalarCreation GradedVacuumBound
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def componentCreatorBound (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (n T : ℕ) : ℝ :=
  Real.sqrt (((T+1)*(n^Fintype.card (Interior G U V S C)+
    (2*Fintype.card (Interior G U V S C))*n^(Fintype.card (Interior G U V S C)-1)*
      (1+2*T)^(Fintype.card (Interior G U V S C)+1)) : ℕ) : ℝ)

theorem componentCreatorBound_nonneg (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (n T : ℕ) :
    0≤componentCreatorBound G U V S C n T := Real.sqrt_nonneg _

/-- The component factor is literally the rooted creator or its transpose;
the actual sum retains every valid-pool assignment and its multiplicity. -/
theorem componentFactor_eq_rootedCreator (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    componentFactor G U V F C χ a =
      let A := rootedCreator G U V (signatureS G U V F) C χ
        (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
        (fun z => a.property ⟨z.val,(separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩)
      if ComponentRemoved G U V F C then A.transpose else A := by
  dsimp only
  by_cases hrem : ComponentRemoved G U V F C
  · simp only [componentFactor,hrem,if_true,rootedCreator,scalarRealCreator,
      creation_transpose,annihilation,componentEdges]
    apply Finset.sum_congr (by ext; simp)
    intro ψ _
    rfl
  · simp only [componentFactor,hrem,if_false,rootedCreator,scalarRealCreator,
      creation,componentEdges]
    apply Finset.sum_congr (by ext; simp)
    intro ψ _
    rfl

theorem rootedCreator_cutoff_norm_le (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (hno : NoIsolatedInterior G U V)
    (χ : Fin n → Option α) (ρ : RootLabels (n := n) S)
    (hρ : ∀z,χ (ρ z)=some z.val) (T : ℕ) :
    spectralNorm (cutoff (rootedCreator G U V S C χ ρ hρ) Finset.card T) ≤
      componentCreatorBound G U V S C n T := by
  exact (spectralNorm_mask_le_inputSlice _ _ _).trans
    (rootedCreator_norm_le G U V S C hno χ ρ hρ T)

theorem componentFactor_cutoff_norm_le (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (hno : NoIsolatedInterior G U V) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) (T : ℕ) :
    spectralNorm (cutoff (componentFactor G U V F C χ a) Finset.card T) ≤
      componentCreatorBound G U V (signatureS G U V F) C n T := by
  rw [componentFactor_eq_rootedCreator G U V F C χ a]
  dsimp only
  by_cases hrem : ComponentRemoved G U V F C
  · rw [if_pos hrem]
    unfold cutoff
    rw [maskMatrix_transpose,spectralNorm_transpose]
    exact rootedCreator_cutoff_norm_le G U V _ C hno χ _ _ T
  · rw [if_neg hrem]
    exact rootedCreator_cutoff_norm_le G U V _ C hno χ _ _ T

end
end GraphMatrices.GraphCriticalPatterns
