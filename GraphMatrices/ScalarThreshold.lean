import GraphMatrices.ConnectedScalarMaxBounds
import GraphMatrices.LogarithmicOrders

namespace GraphMatrices.ConnectedScalarMax

noncomputable section
open ConnectedScalarMoments

theorem power_threshold_implies_square (n c q : ℕ) (hq : 0<q) (x : ℝ)
    (hx : (pairingNumber q : ℝ)*(n : ℝ)^(c*q)/8 ≤ x^(2*q)) :
    ((q : ℝ)/(8*Real.exp 1))*(n : ℝ)^c ≤ x^2 := by
  have hqR : (0 : ℝ)≤q := by positivity
  have hnR : (0 : ℝ)≤n := by positivity
  have hD := pairingNumber_real_lower q
  have h8 : (8 : ℝ) ≤ 8^q := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤8) (show 1≤q by omega)
    simpa using hp
  have hpower : ((((q : ℝ)/(8*Real.exp 1))*(n : ℝ)^c)^q) ≤ (x^2)^q := by
    calc
      _ = (((q : ℝ)/Real.exp 1)^q*(n : ℝ)^(c*q))/(8:ℝ)^q := by
        rw [mul_pow,div_pow,←pow_mul]
        rw [mul_pow]
        rw [div_pow]
        field_simp
      _ ≤ (((q : ℝ)/Real.exp 1)^q*(n : ℝ)^(c*q))/8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h8
      _ ≤ (pairingNumber q : ℝ)*(n : ℝ)^(c*q)/8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (by norm_num)
      _ ≤ x^(2*q) := hx
      _ = _ := by rw [← pow_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg x) (Nat.ne_of_gt hq)).mp hpower

theorem power_threshold_implies_abs (n c q : ℕ) (hq : 0<q) (x : ℝ)
    (hx : (pairingNumber q : ℝ)*(n : ℝ)^(c*q)/8 ≤ x^(2*q)) :
    Real.sqrt (((q : ℝ)/(8*Real.exp 1))*(n : ℝ)^c) ≤ |x| := by
  have h := Real.sqrt_le_sqrt (power_threshold_implies_square n c q hq x hx)
  exact h.trans_eq (Real.sqrt_sq_eq_abs x)

end
end GraphMatrices.ConnectedScalarMax
