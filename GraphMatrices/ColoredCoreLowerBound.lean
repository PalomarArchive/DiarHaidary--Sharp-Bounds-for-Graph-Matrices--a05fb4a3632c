import GraphMatrices.FloatingMaximumLower

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open Filter FloatingProductMax ColoredSecondMoment OffDiagonalModel ColorProjectionNorm
open LogarithmicOrders
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α)

def coloredCoreLowerConstant : ℝ :=
  sideRateConstant G (separatorTag G U V S) 1*
    sideRateConstant G (separatorTag G U V S) 2*floatingRateConstant G U V S

theorem coloredCoreLowerConstant_pos : 0<coloredCoreLowerConstant G U V S :=
  mul_pos (mul_pos (sideRateConstant_pos _ _ _) (sideRateConstant_pos _ _ _))
    (floatingRateConstant_pos _ _ _ _)

theorem eventually_expected_pool_norm_lower_equal_pools
    (hS : IsMinimumSeparator G U V S) (hcore : BoundaryCore G U V)
    {r s : ℕ} (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∀ᶠ m : ℕ in atTop, ∀(n : ℕ) (χ : Fin n → Option α) (hm : ∀x,poolSize χ x=m),
      coloredCoreLowerConstant G U V S*
        ((m : ℝ)^(((Fintype.card α-S.card : ℕ) : ℝ)/2)*
          (logSize m)^((componentCount G U V S : ℝ)/2)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
  filter_upwards [eventually_product_conditions G U V S] with m hmcond
  intro n χ hm
  obtain ⟨hm0,hq,hqlower,hmq,hsmall,hs,hsamples⟩ := hmcond
  have hmax := expected_diagonalMaximum_lower_of_conditions G U V S hS.1 hcore χ hm hm0
    (productOrder G U V S m) hq hmq hqlower hsmall hs hsamples
  have hgraph := expected_pool_norm_ge_separator_maximum G U V S hS left right hl hr hUl hVr χ m hm0 hm
  have hside0 : 0≤sideLowerConstant G (separatorTag G U V S) 1 m*
      sideLowerConstant G (separatorTag G U V S) 2 m :=
    mul_nonneg (sideLowerConstant_pos _ _ _ _ hm0).le (sideLowerConstant_pos _ _ _ _ hm0).le
  have hmul := mul_le_mul_of_nonneg_left hmax hside0
  have hright :
      (sideLowerConstant G (separatorTag G U V S) 1 m*sideLowerConstant G (separatorTag G U V S) 2 m)*
        independentSignLaw.expect (diagonalMaximum G U V S χ hm hm0) ≤
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
    unfold diagonalMaximum
    exact hgraph
  refine le_trans ?_ (hmul.trans hright)
  apply le_of_eq
  unfold coloredCoreLowerConstant
  have hrate := side_floating_rate G U V S m hm0
  calc
    _ = floatingRateConstant G U V S*
        ((sideRateConstant G (separatorTag G U V S) 1*sideRateConstant G (separatorTag G U V S) 2)*
          (m : ℝ)^(((Fintype.card α-S.card : ℕ) : ℝ)/2))*
        (logSize m)^((componentCount G U V S : ℝ)/2) := by ring
    _ = _ := by rw [←hrate]; ring

/-- Equal-pool colored core lower estimate at the actual maximizing separator exponents. -/
theorem colored_core_expected_lower
    (hcore : BoundaryCore G U V) {r s : ℕ} (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ m : ℕ in atTop, ∀(n : ℕ) (χ : Fin n → Option α)
      (hm : ∀x,poolSize χ x=m),
      a*((m : ℝ)^(polynomialExponent G U V)*(logSize m)^(logarithmicExponent G U V)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
  obtain ⟨T,hT,hmax⟩ := maximumAttachedFloatingCount_attained G U V
  refine ⟨coloredCoreLowerConstant G U V T,coloredCoreLowerConstant_pos G U V T,?_⟩
  have hg : logarithmicExponent G U V=((componentCount G U V T : ℝ)/2) := by
    unfold logarithmicExponent
    rw [←hmax,←componentCount_eq_attachedFloatingCount hcore T]
  simpa only [core_polynomialExponent_eq hcore hT,hg] using
    eventually_expected_pool_norm_lower_equal_pools G U V T hT hcore left right hl hr hUl hVr

end
end GraphMatrices.SeparatorFactorization
