import GraphMatrices.FloatingProductMax
import GraphMatrices.ProductMaxBounds
import GraphMatrices.MomentProductBounds
import GraphMatrices.ScalarLogOrder

namespace GraphMatrices.FloatingProductMax

noncomputable section
open SeparatorFactorization FloatingComponentScalar OccupationCreation.Colored
open ConnectedScalarMax ConditionalMaxProbability ConnectedScalarMoments
open ProductMaxBounds MomentProductBounds SampleAmplification
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (m q : ℕ)

def componentCount : ℕ := Fintype.card (FloatingComponent G U V S)
def interiorCount : ℕ := ∑ C : FloatingComponent G U V S, Fintype.card (Interior G U V S C)
def momentGrowth : ℝ := (16*Real.exp 1)^2

theorem momentGrowth_pos : 0<momentGrowth := by unfold momentGrowth; positivity

/-- A uniform positive probability for a large product at one common root index. -/
theorem floating_product_constant_probability {I : Type*} [Fintype I] [DecidableEq I]
    (hcore : BoundaryCore G U V) (hm : 0<m) (hmq : q≤m)
    (hsmall : ∀ C : FloatingComponent G U V S,
      2*Fintype.card (Interior G U V S C)*q*q≤m)
    (hs : ∀ C : FloatingComponent G U V S,
      2*(4*q+1)^(6*Fintype.card (Interior G U V S C)+8)≤m)
    (hsamples : 128*((2 : ℝ)^componentCount G U V S)^6*
      (momentGrowth^componentCount G U V S)^q ≤ (Fintype.card I : ℝ)) :
    1/(16*((2 : ℝ)^componentCount G U V S)^3) ≤
      independentSignLaw.expect (fun η : GlobalPrimitive G U V S m → Bool =>
        (FiniteLaw.independentProduct (fun _ : I =>
          (independentSignLaw : FiniteLaw (GlobalPrimitive G U V S m → Bool)))).prob
          {ε | ∃ i, (pairingNumber q : ℝ)^componentCount G U V S*
            (m : ℝ)^(interiorCount G U V S*q)/(4*2^componentCount G U V S) ≤
              jointPower G U V S m q η (ε i)}) := by
  let b := componentCount G U V S
  let c := interiorCount G U V S
  let P : ℝ := (pairingNumber q : ℝ)^b
  let Q : ℝ := (pairingNumber (2*q) : ℝ)^b
  let N : ℝ := (m : ℝ)^(c*q)
  let H : ℝ := 2^b
  have hP : 0<P := pow_pos (Nat.cast_pos.mpr (pairingNumber_pos q)) _
  have hQ : 0<Q := pow_pos (Nat.cast_pos.mpr (pairingNumber_pos (2*q))) _
  have hN : 0<N := pow_pos (Nat.cast_pos.mpr hm) _
  have hH : 1≤H := one_le_pow₀ (by norm_num)
  have hK : 0<momentGrowth^b := pow_pos momentGrowth_pos _
  have hPQ : P^2≤Q := by
    have hsq : (pairingNumber q : ℝ)^2≤(pairingNumber (2*q) : ℝ) := by
      exact_mod_cast pairingNumber_sq_le_double q
    have h := pow_le_pow_left₀ (sq_nonneg (pairingNumber q : ℝ)) hsq b
    simpa only [P,Q,←pow_mul,Nat.mul_comm 2 b] using h
  have hQK : Q≤(momentGrowth^b)^q*P^2 := by
    have h := pow_le_pow_left₀ (by positivity) (pairingNumber_double_le q) b
    change Q ≤ (momentGrowth^q*(pairingNumber q : ℝ)^2)^b at h
    rw [mul_pow] at h
    have he1 : (momentGrowth^q)^b=(momentGrowth^b)^q := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    have he2 : ((pairingNumber q : ℝ)^2)^b=P^2 := by
      dsimp [P]
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [he1,he2] at h
    exact h
  apply product_sample_max_constant_probability (I := I)
    independentSignLaw independentSignLaw (jointPower G U V S m q)
    (jointPower_nonneg G U V S m q) P Q N H (momentGrowth^b) q
    hP hQ hN hH hK hPQ hQK
  · apply le_trans _ (joint_mean_ge G U V S m q hcore hmq)
    exact product_baseline_ge (fun C : FloatingComponent G U V S =>
      Fintype.card (Interior G U V S C)) m q hm hsmall
  · apply le_trans (joint_conditional_sq_le G U V S m q hcore)
    exact product_replicaBound_le (fun C : FloatingComponent G U V S =>
      Fintype.card (Interior G U V S C)) m q hm hs
  · apply le_trans (joint_fourth_le G U V S m q hcore)
    exact product_fourthBound_le (fun C : FloatingComponent G U V S =>
      Fintype.card (Interior G U V S C)) m q hm hs
  · exact hsamples

end
end GraphMatrices.FloatingProductMax
