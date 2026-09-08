import GraphMatrices.IndependentBlocks
import GraphMatrices.PositiveMoments

namespace GraphMatrices.FiniteLocalMoments

noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem lpSize_product_of_disjoint {S T : Finset E} {f g : (E → Bool) → ℝ}
    (hf : DependsOn S f) (hg : DependsOn T g) (hST : Disjoint S T)
    (hf0 : ∀σ,0≤f σ) (hg0 : ∀σ,0≤g σ) (p : ℝ) :
    independentSignLaw.lpSize (fun σ => f σ*g σ) p =
      independentSignLaw.lpSize f p*independentSignLaw.lpSize g p := by
  have hfp : DependsOn S (fun σ => f σ^p) := by
    intro σ τ h
    change f σ^p=f τ^p
    rw [hf σ τ h]
  have hgp : DependsOn T (fun σ => g σ^p) := by
    intro σ τ h
    change g σ^p=g τ^p
    rw [hg σ τ h]
  unfold FiniteLaw.lpSize
  simp_rw [Real.mul_rpow (hf0 _) (hg0 _)]
  rw [expect_mul_of_disjoint hfp hgp hST,Real.mul_rpow
    (FiniteLaw.expect_nonneg independentSignLaw (fun σ => Real.rpow_nonneg (hf0 σ) _))
    (FiniteLaw.expect_nonneg independentSignLaw (fun σ => Real.rpow_nonneg (hg0 σ) _))]

end
end GraphMatrices.FiniteLocalMoments
