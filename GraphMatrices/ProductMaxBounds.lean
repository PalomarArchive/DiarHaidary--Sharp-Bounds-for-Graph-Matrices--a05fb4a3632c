import GraphMatrices.ConditionalMaxProbability
import GraphMatrices.SampleAmplification
import GraphMatrices.ScalarThreshold

namespace GraphMatrices.ProductMaxBounds

noncomputable section
open ConditionalMaxProbability SampleAmplification ConnectedScalarMoments
variable {Ω Θ I : Type*} [Fintype Ω] [Fintype Θ] [Fintype I] [DecidableEq I]

/-- Conditional amplification for a product field, keeping its common sample index. -/
theorem product_sample_max_normalized
    (μ : FiniteLaw Ω) (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ)
    (hf : ∀ η ε, 0≤f η ε) (P Q N H : ℝ)
    (hP : 0<P) (hQ : 0<Q) (hN : 0<N) (hH : 0<H)
    (hfirst : P*N/H ≤ μ.expect (conditionalFirst ν f))
    (hsecond : μ.expect (fun η => conditionalFirst ν f η^2) ≤ H*P^2*N^2)
    (hfourth : μ.expect (conditionalSecond ν f) ≤ H*Q*N^2) :
    (1/(8*H^3))*(1-(1-P^2/(128*H^6*Q))^Fintype.card I) ≤
      μ.expect (fun η => (FiniteLaw.independentProduct (fun _ : I => ν)).prob
        {x | ∃ i, P*N/(4*H) ≤ f η (x i)}) := by
  have h := conditional_sample_max_probability_closed (I := I) μ ν f hf
    (P*N/H) (H*P^2*N^2) (H*Q*N^2)
    (by positivity) (by positivity) (by positivity) hfirst hsecond hfourth
  have hpre : (P*N/H)^2/(8*(H*P^2*N^2)) = 1/(8*H^3) := by
    field_simp
    <;> ring
  have hrate : (P*N/H)^4/(128*(H*P^2*N^2)*(H*Q*N^2)) =
      P^2/(128*H^6*Q) := by
    field_simp
    <;> ring
  have ht : P*N/H/4 = P*N/(4*H) := by ring
  simpa only [hpre,hrate,ht] using h

theorem product_sample_max_constant_probability
    (μ : FiniteLaw Ω) (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ)
    (hf : ∀ η ε, 0≤f η ε) (P Q N H K : ℝ) (q : ℕ)
    (hP : 0<P) (hQ : 0<Q) (hN : 0<N) (hH : 1≤H) (hK : 0<K)
    (hPQ : P^2≤Q) (hQK : Q≤K^q*P^2)
    (hfirst : P*N/H ≤ μ.expect (conditionalFirst ν f))
    (hsecond : μ.expect (fun η => conditionalFirst ν f η^2) ≤ H*P^2*N^2)
    (hfourth : μ.expect (conditionalSecond ν f) ≤ H*Q*N^2)
    (hsamples : 128*H^6*K^q ≤ (Fintype.card I : ℝ)) :
    1/(16*H^3) ≤ μ.expect (fun η =>
      (FiniteLaw.independentProduct (fun _ : I => ν)).prob
        {x | ∃ i, P*N/(4*H) ≤ f η (x i)}) := by
  have hH0 : 0<H := by linarith
  let ρ := P^2/(128*H^6*Q)
  have hρ0 : 0≤ρ := by dsimp [ρ]; positivity
  have hH6 : 1≤H^6 := one_le_pow₀ hH
  have hρ1 : ρ≤1 := by
    dsimp [ρ]
    apply (div_le_one (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hH6 hQ.le]
  have hρlower : 1/(128*H^6*K^q) ≤ ρ := by
    dsimp [ρ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hQK (show 0≤128*H^6 by positivity)
    nlinarith
  have hm : 1≤(Fintype.card I : ℝ)*ρ := by
    have h1 : 1≤(Fintype.card I : ℝ)/(128*H^6*K^q) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa using hsamples)
    have h2 := mul_le_mul_of_nonneg_left hρlower
      (show (0 : ℝ)≤Fintype.card I by positivity)
    simp only [div_eq_mul_inv,one_mul] at h1 h2
    exact h1.trans h2
  have hamp := success_ge_half ρ hρ0 hρ1 (Fintype.card I) hm
  have h := product_sample_max_normalized (I := I) μ ν f hf P Q N H
    hP hQ hN hH0 hfirst hsecond hfourth
  have hmul := mul_le_mul_of_nonneg_left hamp (show 0≤1/(8*H^3) by positivity)
  have he : (1/(8*H^3))*(1/2) = 1/(16*H^3) := by ring
  rw [he] at hmul
  exact hmul.trans h

/-- Taking the even root preserves the full number of logarithmic factors. -/
theorem product_power_threshold_implies_square (n c b q : ℕ) (hq : 0<q) (x : ℝ)
    (hx : (pairingNumber q : ℝ)^b*(n : ℝ)^(c*q)/(4*2^b) ≤ x^(2*q)) :
    ((q : ℝ)/Real.exp 1)^b*(n : ℝ)^c/(4*2^b) ≤ x^2 := by
  have hD := pow_le_pow_left₀ (by positivity)
    (pairingNumber_real_lower q) b
  have hbase : (1 : ℝ)≤4*2^b := by
    have h := one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n := b)
    linarith
  have hden : (4*2^b : ℝ)≤(4*2^b)^q := by
    simpa using pow_le_pow_right₀ hbase (show 1≤q by omega)
  have he : q*b=b*q := Nat.mul_comm _ _
  have hpower :
      (((q : ℝ)/Real.exp 1)^b*(n : ℝ)^c/(4*2^b))^q ≤ (x^2)^q := by
    calc
      _ = ((((q : ℝ)/Real.exp 1)^q)^b*(n : ℝ)^(c*q))/(4*2^b)^q := by
        rw [div_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,he]
      _ ≤ ((((q : ℝ)/Real.exp 1)^q)^b*(n : ℝ)^(c*q))/(4*2^b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ (pairingNumber q : ℝ)^b*(n : ℝ)^(c*q)/(4*2^b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)
      _ ≤ x^(2*q) := hx
      _ = _ := by rw [←pow_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg x) (Nat.ne_of_gt hq)).mp hpower

theorem product_power_threshold_implies_abs (n c b q : ℕ) (hq : 0<q) (x : ℝ)
    (hx : (pairingNumber q : ℝ)^b*(n : ℝ)^(c*q)/(4*2^b) ≤ x^(2*q)) :
    Real.sqrt (((q : ℝ)/Real.exp 1)^b*(n : ℝ)^c/(4*2^b)) ≤ |x| := by
  exact (Real.sqrt_le_sqrt
    (product_power_threshold_implies_square n c b q hq x hx)).trans_eq (Real.sqrt_sq_eq_abs x)

end
end GraphMatrices.ProductMaxBounds
