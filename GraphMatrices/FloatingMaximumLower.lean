import GraphMatrices.ActualFloatingExcursions
import GraphMatrices.ComponentFieldScalarIdentity
import GraphMatrices.SeparatorNormLower
import GraphMatrices.FloatingLogOrder
import GraphMatrices.SeparatorRateIdentities

/-! The actual separator maximum has the predicted power and logarithmic mean lower bound. -/

namespace GraphMatrices.SeparatorFactorization
noncomputable section
open ColorProjectionNorm OffDiagonalModel ColoredSecondMoment FloatingComponentScalar
open RootedComponentPrimitive ComponentFieldScalarIdentity FloatingProductMax LogarithmicOrders
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}
variable (G : SimpleGraph α) (U V S : Finset α)

theorem actualPackedPower_eq_diagonal_pow (hS : Separates G U V S) (q : ℕ)
    (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m) (hm0 : 0<m)
    (σ : EdgeCoordinate n → Bool) (i : Fin m) :
    actualPackedPower G U V S m q χ hm σ i =
      |diagonalFactor G (separatorTag G U V S) χ (offDiagonalInput σ)
        (offDiagonalInput_isSignMatrix σ).symmetric (packedSeparator χ hm _ i)|^(2*q) := by
  let base : Part (separatorTag G U V S) 3 → Fin n :=
    fun x => poolLabel χ hm x.val ⟨0,hm0⟩
  rw [abs_diagonalFactor_eq_product G U V S χ _ (packedSeparator_valid χ hm _ i) base σ]
  unfold actualPackedPower globalScalarPower
  rw [← Finset.prod_pow]
  apply Finset.prod_congr (by ext; simp)
  intro C _
  rw [floatingComponentField_eq_scalar G U V S C hS χ hm _
    (packedSeparator_valid χ hm _ i) base σ]
  have hinj : fieldInjection G U V S C χ hm (packedSeparator χ hm _ i)
      (packedSeparator_valid χ hm _ i) =
      uniformEmbedding G U V S C χ (interiorPoolLabels G U V S χ hm C)
        (interiorPoolLabels_valid G U V S χ hm C) (packedRoot S χ hm i)
        (packedRoot_valid S χ hm i) := rfl
  rw [hinj, pow_mul, pow_mul, sq_abs]

def diagonalMaximum (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m) (hm0 : 0<m)
    (σ : EdgeCoordinate n → Bool) : ℝ :=
  maximumDiagonal χ (separatorTag G U V S) (exists_validSeparator χ _ m hm0 hm)
    (diagonalFactor G (separatorTag G U V S) χ (offDiagonalInput σ)
      (offDiagonalInput_isSignMatrix σ).symmetric)

theorem diagonalMaximum_nonneg (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (hm0 : 0<m) (σ : EdgeCoordinate n → Bool) : 0≤diagonalMaximum G U V S χ hm hm0 σ := abs_nonneg _

def floatingRateConstant : ℝ :=
  (1/(16*((2 : ℝ)^componentCount G U V S)^3)) *
    Real.sqrt (((samplingRate (samplingBase G U V S)/(2*Real.exp 1))^componentCount G U V S)/
      (4*2^componentCount G U V S))

theorem floatingRateConstant_pos : 0<floatingRateConstant G U V S := by
  have hd := samplingRate_pos (samplingBase_gt_one G U V S)
  unfold floatingRateConstant
  positivity

theorem threshold_probability_mean {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (X : Ω→ℝ) (hX : ∀ω,0≤X ω) (A p : ℝ) (hA : 0≤A)
    (hp : p≤μ.prob {ω | A≤X ω}) : p*A≤μ.expect X := by
  have hpoint (ω : Ω) : A*FiniteLaw.indicator {ω | A≤X ω} ω≤X ω := by
    unfold FiniteLaw.indicator
    split_ifs with h
    · simpa using h
    · simpa using hX ω
  have he := μ.expect_mono hpoint
  rw [μ.expect_smul] at he
  exact (mul_le_mul_of_nonneg_right hp hA).trans (by simpa [FiniteLaw.prob,mul_comm] using he)

theorem expected_diagonalMaximum_lower_of_conditions (hS : Separates G U V S)
    (hcore : BoundaryCore G U V) (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (hm0 : 0<m) (q : ℕ) (hq : 0<q) (hmq : q≤m)
    (hqlower : samplingRate (samplingBase G U V S)/2*logSize m≤(q : ℝ))
    (hsmall : ∀ C : FloatingComponent G U V S, 2*Fintype.card (Interior G U V S C)*q*q≤m)
    (hs : ∀ C : FloatingComponent G U V S, 2*(4*q+1)^(6*Fintype.card (Interior G U V S C)+8)≤m)
    (hsamples : 128*((2 : ℝ)^componentCount G U V S)^6 *
      (momentGrowth^componentCount G U V S)^q≤(m : ℝ)) :
    floatingRateConstant G U V S *
      ((m : ℝ)^((interiorCount G U V S : ℝ)/2) * (logSize m)^((componentCount G U V S : ℝ)/2)) ≤
      independentSignLaw.expect (diagonalMaximum G U V S χ hm hm0) := by
  let A : ℝ := Real.sqrt (((samplingRate (samplingBase G U V S)/(2*Real.exp 1))^componentCount G U V S)/
      (4*2^componentCount G U V S)) *
      ((m : ℝ)^((interiorCount G U V S : ℝ)/2) * (logSize m)^((componentCount G U V S : ℝ)/2))
  have hlog : 0≤logSize m := (logSize_pos hm0).le
  have hA : 0≤A := by dsimp [A]; positivity
  have hp := actual_packed_product_constant_probability G U V S m q χ hm hcore hm0 hmq hsmall hs hsamples
  have hinc : {σ : EdgeCoordinate n → Bool | ∃ i,
      (ConnectedScalarMoments.pairingNumber q : ℝ)^componentCount G U V S *
        (m : ℝ)^(interiorCount G U V S*q)/(4*2^componentCount G U V S)≤
        actualPackedPower G U V S m q χ hm σ i} ⊆
      {σ | A≤diagonalMaximum G U V S χ hm hm0 σ} := by
    rintro σ ⟨i,hi⟩
    rw [actualPackedPower_eq_diagonal_pow G U V S hS q χ hm hm0 σ i] at hi
    have h := product_threshold_log_rate m (interiorCount G U V S) (componentCount G U V S) q hq
      (samplingRate (samplingBase G U V S)) (logSize m) _
      (samplingRate_pos (samplingBase_gt_one G U V S)) (logSize_pos hm0).le hqlower hi
    rw [abs_abs] at h
    exact h.trans (le_maximumDiagonal χ _ _ _ _ (packedSeparator_valid χ hm _ i))
  have h := threshold_probability_mean independentSignLaw (diagonalMaximum G U V S χ hm hm0)
    (diagonalMaximum_nonneg G U V S χ hm hm0) A _ hA (hp.trans (FiniteLaw.prob_mono _ hinc))
  simpa only [floatingRateConstant,A,mul_assoc] using h

def coreSeparatorLowerConstant {r s : ℕ} (left : Fin r ↪ α) (right : Fin s ↪ α) : ℝ :=
  (Nat.card {f : G ≃g G // ∀ x∈boundarySet left right, f x=x} : ℝ) *
    (sideRateConstant G (separatorTag G U V S) 1 * sideRateConstant G (separatorTag G U V S) 2 *
      floatingRateConstant G U V S)

theorem coreSeparatorLowerConstant_pos {r s : ℕ} (left : Fin r ↪ α) (right : Fin s ↪ α) :
    0<coreSeparatorLowerConstant G U V S left right := by
  letI : Nonempty {f : G ≃g G // ∀ x∈boundarySet left right, f x=x} :=
    ⟨⟨RelIso.refl _,fun _ _ => rfl⟩⟩
  letI : Finite {f : G ≃g G // ∀ x∈boundarySet left right, f x=x} :=
    Finite.of_injective (fun f : {f : G ≃g G // ∀ x∈boundarySet left right, f x=x} => (f.val : α→α))
      (by intro f g h; apply Subtype.ext; ext x; exact congrFun h x)
  have ha : 0<(Nat.card {f : G ≃g G // ∀ x∈boundarySet left right, f x=x} : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hL := sideRateConstant_pos G (separatorTag G U V S) 1
  have hR := sideRateConstant_pos G (separatorTag G U V S) 2
  have hF := floatingRateConstant_pos G U V S
  unfold coreSeparatorLowerConstant
  positivity

/-- The complete core lower estimate, uniformly over all equal role pools in any
ambient matrix size. The logarithm and power exponents are actual separator counts. -/
theorem eventually_expected_graph_norm_lower_equal_pools
    (hS : IsMinimumSeparator G U V S) (hcore : BoundaryCore G U V)
    {r s : ℕ} (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ (n : ℕ) (χ : Fin n → Option α)
      (hm : ∀x,poolSize χ x=m),
      coreSeparatorLowerConstant G U V S left right *
        ((m : ℝ)^(((Fintype.card α-S.card : ℕ) : ℝ)/2) *
          (logSize m)^((componentCount G U V S : ℝ)/2)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (offDiagonalGraphMatrix G left right σ)) := by
  have hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right) := by
    intro x
    by_cases hxU : x∈U
    · obtain ⟨i,hi⟩ := hUl x hxU
      exact Or.inl (Or.inl ⟨i,hi⟩)
    by_cases hxV : x∈V
    · obtain ⟨j,hj⟩ := hVr x hxV
      exact Or.inl (Or.inr ⟨j,hj⟩)
    exact Or.inr (boundaryCore_noIsolatedInterior hcore x hxU hxV)
  filter_upwards [eventually_product_conditions G U V S] with m hmcond
  intro n χ hm
  obtain ⟨hm0,hq,hqlower,hmq,hsmall,hs,hsamples⟩ := hmcond
  have hmax := expected_diagonalMaximum_lower_of_conditions G U V S hS.1 hcore χ hm hm0
    (productOrder G U V S m) hq hmq hqlower hsmall hs hsamples
  have hgraph := expected_graph_norm_ge_separator_maximum G U V S hS left right hl hr hUl hVr hcovered χ m hm0 hm
  have hmul := mul_le_mul_of_nonneg_left hmax (show 0≤
      (Nat.card {f : G ≃g G // ∀x∈boundarySet left right,f x=x} : ℝ) *
        (sideLowerConstant G (separatorTag G U V S) 1 m *
          sideLowerConstant G (separatorTag G U V S) 2 m) from
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (sideLowerConstant_pos G _ 1 m hm0).le (sideLowerConstant_pos G _ 2 m hm0).le))
  have hright :
      (Nat.card {f : G ≃g G // ∀x∈boundarySet left right,f x=x} : ℝ) *
        (sideLowerConstant G (separatorTag G U V S) 1 m * sideLowerConstant G (separatorTag G U V S) 2 m) *
        independentSignLaw.expect (diagonalMaximum G U V S χ hm hm0) ≤
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool => spectralNorm (offDiagonalGraphMatrix G left right σ)) := by
    unfold diagonalMaximum
    simpa only [mul_assoc] using hgraph
  refine le_trans ?_ (hmul.trans hright)
  apply le_of_eq
  unfold coreSeparatorLowerConstant
  have hrate := side_floating_rate G U V S m hm0
  calc
    _ = (Nat.card {f : G ≃g G // ∀x∈boundarySet left right,f x=x} : ℝ) *
        floatingRateConstant G U V S *
        ((sideRateConstant G (separatorTag G U V S) 1 * sideRateConstant G (separatorTag G U V S) 2) *
          (m : ℝ)^(((Fintype.card α-S.card : ℕ) : ℝ)/2)) *
        (logSize m)^((componentCount G U V S : ℝ)/2) := by ring
    _ = _ := by rw [←hrate]; ring

end
end GraphMatrices.SeparatorFactorization
