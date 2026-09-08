import GraphMatrices.PairingGrowth

namespace GraphMatrices.ConnectedScalarMoments

noncomputable section

theorem factorial_ge_power_exp (q : ℕ) :
    ((q : ℝ)/Real.exp 1)^q ≤ (q.factorial : ℝ) := by
  by_cases hq : q = 0
  · subst q
    norm_num
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hs : (1 : ℝ) ≤ Real.sqrt (2*Real.pi*q) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2*Real.pi*q by nlinarith [Real.two_le_pi])
      simpa using h
    calc
      _ ≤ Real.sqrt (2*Real.pi*q) * ((q : ℝ)/Real.exp 1)^q :=
        le_mul_of_one_le_left (by positivity) hs
      _ ≤ _ := Stirling.le_factorial_stirling q

theorem pairingNumber_real_lower (q : ℕ) :
    ((q : ℝ)/Real.exp 1)^q ≤ (pairingNumber q : ℝ) :=
  (factorial_ge_power_exp q).trans (by exact_mod_cast factorial_le_pairingNumber q)

theorem pairingNumber_real_upper (q : ℕ) :
    (pairingNumber q : ℝ) ≤ (8*(q : ℝ))^q := by
  exact_mod_cast pairingNumber_le_eight_pow q

/-- The coarse moment ratio has a constant exponential cost, independent of q. -/
theorem pairingNumber_double_le (q : ℕ) :
    (pairingNumber (2*q) : ℝ) ≤
      ((16*Real.exp 1)^2)^q * (pairingNumber q : ℝ)^2 := by
  have hl := pairingNumber_real_lower q
  have hD : 0 ≤ (pairingNumber q : ℝ) := by positivity
  have hs : (((q : ℝ)/Real.exp 1)^q)^2 ≤ (pairingNumber q : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  calc
    _ ≤ (8*((2*q : ℕ) : ℝ))^(2*q) := pairingNumber_real_upper (2*q)
    _ = ((16*Real.exp 1)^2)^q * (((q : ℝ)/Real.exp 1)^q)^2 := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      have hpow (x : ℝ) : (x^q)^2 = x^(2*q) := by rw [← pow_mul, Nat.mul_comm q 2]
      rw [← pow_mul, hpow, ← mul_pow]
      congr 1
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end
end GraphMatrices.ConnectedScalarMoments
