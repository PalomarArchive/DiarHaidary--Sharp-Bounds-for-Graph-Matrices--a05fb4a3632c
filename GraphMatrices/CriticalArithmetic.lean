import GraphMatrices.HalfPowerRates

namespace GraphMatrices

noncomputable section

theorem occupation_budget_le_twice (n k d K : ℕ) (a : ℝ) (ha : 0≤a)
    (hsmall : a*k*(1+2*(K : ℝ))^(d+1)≤n) :
    (n : ℝ)^k+a*k*(n : ℝ)^(k-1)*(1+2*(K : ℝ))^(d+1) ≤ 2*(n : ℝ)^k := by
  by_cases hk : k=0
  · subst k
    simp
  have hmul := mul_le_mul_of_nonneg_right hsmall (show 0≤(n : ℝ)^(k-1) by positivity)
  have he : (n : ℝ)*(n : ℝ)^(k-1)=(n : ℝ)^k := by
    rw [←pow_succ']
    congr 1
    omega
  rw [he] at hmul
  nlinarith

theorem occupation_budget_uniform (n k d h K : ℕ) (hk : k≤h) (hd : d≤h)
    (a : ℝ) (ha : 0≤a) (ha2 : a≤2)
    (hsmall : 2*(h : ℝ)*(1+2*(K : ℝ))^(h+1)≤n) :
    (n : ℝ)^k+a*k*(n : ℝ)^(k-1)*(1+2*(K : ℝ))^(d+1) ≤ 2*(n : ℝ)^k := by
  apply occupation_budget_le_twice n k d K a ha
  have hkR : (k : ℝ)≤h := by exact_mod_cast hk
  have hac : a*k≤2*(h : ℝ) := mul_le_mul ha2 hkR (by positivity) (by norm_num)
  have hp := pow_le_pow_right₀ (by have hK := Nat.cast_nonneg (α := ℝ) K; linarith :
    (1 : ℝ)≤1+2*(K : ℝ)) (Nat.add_le_add_right hd 1)
  exact (mul_le_mul hac hp (by positivity) (by positivity)).trans hsmall

theorem sqrt_occupation_budget_uniform (n k d h K : ℕ) (hk : k≤h) (hd : d≤h)
    (a : ℝ) (ha : 0≤a) (ha2 : a≤2)
    (hsmall : 2*(h : ℝ)*(1+2*(K : ℝ))^(h+1)≤n) :
    Real.sqrt ((n : ℝ)^k+a*k*(n : ℝ)^(k-1)*(1+2*(K : ℝ))^(d+1)) ≤
      Real.sqrt 2*(n : ℝ)^((k : ℝ)/2) := by
  have hs := Real.sqrt_le_sqrt (occupation_budget_uniform n k d h K hk hd a ha ha2 hsmall)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤2),sqrt_nat_pow (n : ℝ) (by positivity) k] at hs
  exact hs

theorem sqrt_floating_budget_uniform (n c h K : ℕ) (hc : c≤h)
    (hsmall : 2*(h : ℝ)*(1+2*(K : ℝ))^(h+1)≤n) :
    Real.sqrt (((K : ℝ)+1)*((n : ℝ)^c+
      2*c*(n : ℝ)^(c-1)*(1+2*(K : ℝ))^(c+1))) ≤
      Real.sqrt 2*Real.sqrt ((K : ℝ)+1)*(n : ℝ)^((c : ℝ)/2) := by
  have hb := sqrt_occupation_budget_uniform n c c h K hc hc 2 (by norm_num) (le_refl _) hsmall
  rw [Real.sqrt_mul (by positivity : 0≤(K : ℝ)+1)]
  have h := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg ((K : ℝ)+1))
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

end
end GraphMatrices
