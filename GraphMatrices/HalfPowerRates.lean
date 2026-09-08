import GraphMatrices.ProductMaxBounds

namespace GraphMatrices

noncomputable section

theorem sqrt_nat_pow (x : ℝ) (hx : 0≤x) (a : ℕ) :
    Real.sqrt (x^a) = x^((a : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hx]
  congr 1
  ring

theorem half_power_even_power (x : ℝ) (hx : 0≤x) (c q : ℕ) :
    (x^((c : ℝ)/2))^(2*q) = x^(c*q) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul hx]
  have he : (c : ℝ)/2*(2*q : ℕ) = (c*q : ℕ) := by push_cast; ring
  rw [he,Real.rpow_natCast]

theorem sqrt_product_nat_powers (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (a b : ℕ) :
    Real.sqrt (x^a*y^b) = x^((a : ℝ)/2)*y^((b : ℝ)/2) := by
  rw [Real.sqrt_mul (pow_nonneg hx a),sqrt_nat_pow x hx,sqrt_nat_pow y hy]

theorem sqrt_scaled_product_nat_powers (A x y : ℝ) (hA : 0≤A)
    (hx : 0≤x) (hy : 0≤y) (a b : ℕ) :
    Real.sqrt (A*(x^a*y^b)) = Real.sqrt A*(x^((a : ℝ)/2)*y^((b : ℝ)/2)) := by
  rw [Real.sqrt_mul hA,sqrt_product_nat_powers x y hx hy]

theorem product_threshold_log_rate (n c b q : ℕ) (hq : 0<q) (δ L x : ℝ)
    (hδ : 0<δ) (hL : 0≤L) (hqlower : δ/2*L≤q)
    (hx : (ConnectedScalarMoments.pairingNumber q : ℝ)^b*(n : ℝ)^(c*q)/(4*2^b)
      ≤x^(2*q)) :
    Real.sqrt (((δ/(2*Real.exp 1))^b)/(4*2^b))*
      ((n : ℝ)^((c : ℝ)/2)*L^((b : ℝ)/2)) ≤ |x| := by
  have he : 0<Real.exp 1 := Real.exp_pos _
  have hqdiv : δ/(2*Real.exp 1)*L≤(q : ℝ)/Real.exp 1 := by
    have h := div_le_div_of_nonneg_right hqlower he.le
    have heq : δ/(2*Real.exp 1)*L=(δ/2*L)/Real.exp 1 := by ring
    rw [heq]
    exact h
  have hp := pow_le_pow_left₀ (by positivity) hqdiv b
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (show 0≤(n : ℝ)^c by positivity))
    (show 0≤(4*2^b : ℝ) by positivity)
  have hshape :
      ((δ/(2*Real.exp 1)*L)^b*(n : ℝ)^c)/(4*2^b) =
      (((δ/(2*Real.exp 1))^b)/(4*2^b))*((n : ℝ)^c*L^b) := by
    rw [mul_pow]
    ring
  rw [hshape] at hm
  have hs := Real.sqrt_le_sqrt hm
  rw [sqrt_scaled_product_nat_powers _ _ _ (by positivity) (by positivity) hL] at hs
  exact hs.trans (ProductMaxBounds.product_power_threshold_implies_abs n c b q hq x hx)

end
end GraphMatrices
