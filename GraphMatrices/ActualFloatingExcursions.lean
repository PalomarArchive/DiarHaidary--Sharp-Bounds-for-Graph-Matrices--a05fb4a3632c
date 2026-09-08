import GraphMatrices.GlobalPackedLaw
import GraphMatrices.FloatingProductMaxBounds

/-! Simultaneous floating-field excursions under the actual single sign-matrix law. -/

namespace GraphMatrices.RootedComponentPrimitive

noncomputable section
open SeparatorFactorization FloatingComponentScalar OccupationCreation.Colored
open ColoredScalarExpectation ConditionalScalarLaw
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (m q : ℕ)

def globalScalarPower (θ : GlobalPrimitive G U V S (m := m) → Bool) : ℝ :=
  ∏ C : FloatingComponent G U V S,
    scalar (edges (incident G U V S C)) (fun p => θ ⟨C, p⟩) ^ (2*q)

theorem jointPower_eq_mixed (η ε : GlobalPrimitive G U V S (m := m) → Bool) :
    FloatingProductMax.jointPower G U V S m q η ε =
      globalScalarPower G U V S m q (fun p => if globalAttached G U V S p then ε p else η p) := by
  unfold FloatingProductMax.jointPower ConditionalProductMoments.productField
    FloatingProductMax.componentPower ConnectedScalarMax.scalarPower globalScalarPower
  apply Finset.prod_congr rfl
  intro C _
  rw [splitScalar_eq_mixed]
  rfl

def actualPackedPower {n : ℕ} (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) (i : Fin m) : ℝ :=
  globalScalarPower G U V S m q (fun p => σ (uniformEmbedding G U V S p.1 χ
    (interiorPoolLabels G U V S χ hm p.1) (interiorPoolLabels_valid G U V S χ hm p.1)
    (packedRoot S χ hm i) (packedRoot_valid S χ hm i) p.2))

theorem actual_packed_product_probability_eq {n : ℕ} (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m) (T : ℝ) :
    independentSignLaw.prob {σ : OffDiagonalModel.EdgeCoordinate n → Bool |
      ∃ i, T ≤ actualPackedPower G U V S m q χ hm σ i} =
      independentSignLaw.expect (fun η : FloatingProductMax.GlobalPrimitive G U V S m → Bool =>
        (FiniteLaw.independentProduct (fun _ : Fin m =>
          (independentSignLaw : FiniteLaw (FloatingProductMax.GlobalPrimitive G U V S m → Bool)))).prob
          {ε | ∃ i, T ≤ FloatingProductMax.jointPower G U V S m q η (ε i)}) := by
  have h := actual_global_packed_family_law G U V S χ hm hm0
    (FiniteLaw.indicator {θ : Fin m → GlobalPrimitive G U V S (m := m) → Bool |
      ∃ i, T ≤ globalScalarPower G U V S m q (θ i)})
  simp only [FiniteLaw.indicator, Set.mem_setOf_eq] at h
  unfold FiniteLaw.prob
  unfold FiniteLaw.indicator
  simpa only [Set.mem_setOf_eq, actualPackedPower, jointPower_eq_mixed] using h

/-- The common-root product excursion now holds for the actual independent
off-diagonal coordinates of the original random matrix. -/
theorem actual_packed_product_constant_probability {n : ℕ}
    (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (hcore : BoundaryCore G U V) (hm0 : 0 < m) (hmq : q ≤ m)
    (hsmall : ∀ C : FloatingComponent G U V S, 2*Fintype.card (Interior G U V S C)*q*q ≤ m)
    (hs : ∀ C : FloatingComponent G U V S, 2*(4*q+1)^(6*Fintype.card (Interior G U V S C)+8) ≤ m)
    (hsamples : 128*((2 : ℝ)^FloatingProductMax.componentCount G U V S)^6 *
      (FloatingProductMax.momentGrowth^FloatingProductMax.componentCount G U V S)^q ≤ (m : ℝ)) :
    1/(16*((2 : ℝ)^FloatingProductMax.componentCount G U V S)^3) ≤
      independentSignLaw.prob {σ : OffDiagonalModel.EdgeCoordinate n → Bool |
        ∃ i, (ConnectedScalarMoments.pairingNumber q : ℝ)^FloatingProductMax.componentCount G U V S *
          (m : ℝ)^(FloatingProductMax.interiorCount G U V S*q) /
            (4*2^FloatingProductMax.componentCount G U V S) ≤ actualPackedPower G U V S m q χ hm σ i} := by
  rw [actual_packed_product_probability_eq G U V S m q χ hm hm0]
  exact FloatingProductMax.floating_product_constant_probability (I := Fin m) G U V S m q
    hcore hm0 hmq hsmall hs (by simpa using hsamples)

end
end GraphMatrices.RootedComponentPrimitive
