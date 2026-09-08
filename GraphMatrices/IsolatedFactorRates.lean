import GraphMatrices.ScalarAnalyticHelpers
import GraphMatrices.LogarithmicOrders

namespace GraphMatrices

noncomputable section
open Filter

theorem shifted_descFactorial_bounds (n k d : ℕ) (hn : 2*(k+d)≤n) :
    (1/2 : ℝ)^d*(n : ℝ)^d ≤ ((n-k).descFactorial d : ℝ) ∧
      ((n-k).descFactorial d : ℝ)≤(n : ℝ)^d := by
  have hk : k≤n := by omega
  have hd : d≤n-k := by omega
  have hnr : (2*((k : ℝ)+d) : ℝ)≤n := by exact_mod_cast hn
  have hsub : ((n-k : ℕ) : ℝ)=(n : ℝ)-k := Nat.cast_sub hk
  have hbase : (n : ℝ)/2≤((n-k : ℕ) : ℝ)-d := by rw [hsub]; linarith
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤(n : ℝ)/2) hbase d
    have hlo := ScalarMomentBounds.real_sub_pow_le_descFactorial (n-k) d hd
    have he : (1/2 : ℝ)^d*(n : ℝ)^d=((n : ℝ)/2)^d := by
      rw [←mul_pow]
      congr 1
      ring
    rw [he]
    exact h.trans hlo
  · have hnat := (Nat.descFactorial_le_pow (n-k) d).trans (Nat.pow_le_pow_left (Nat.sub_le n k) d)
    exact_mod_cast hnat

theorem eventually_shifted_descFactorial_bounds (k d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (1/2 : ℝ)^d*(n : ℝ)^d ≤ ((n-k).descFactorial d : ℝ) ∧
        ((n-k).descFactorial d : ℝ)≤(n : ℝ)^d := by
  filter_upwards [eventually_ge_atTop (2*(k+d))] with n hn
  exact shifted_descFactorial_bounds n k d hn

end
end GraphMatrices
