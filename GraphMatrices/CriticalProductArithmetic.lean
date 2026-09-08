import GraphMatrices.CriticalArithmetic

namespace GraphMatrices

noncomputable section
open scoped BigOperators
variable {J : Type*} [Fintype J]

theorem product_half_powers (n : ℝ) (hn : 0<n) (c : J → ℕ) :
    (∏ j, n^((c j : ℝ)/2))=n^(((∑j,c j : ℕ) : ℝ)/2) := by
  rw [←Real.rpow_sum_of_pos hn]
  congr 1
  rw [←Finset.sum_div]
  norm_cast

theorem sqrt_power_nat (x : ℝ) (hx : 0≤x) (b : ℕ) :
    (Real.sqrt x)^b=x^((b : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hx]
  congr 1
  ring

theorem critical_product_rate_identity (n L : ℝ) (hn : 0<n) (hL : 0≤L)
    (a b : ℕ) (c : J → ℕ) :
    (2*n^((a : ℝ)/2))*(∏ j, 2*Real.sqrt L*n^((c j : ℝ)/2))*(2*n^((b : ℝ)/2)) =
      (2 : ℝ)^(Fintype.card J+2)*n^(((a+b+∑j,c j : ℕ) : ℝ)/2)*
        L^((Fintype.card J : ℝ)/2) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    mul_pow,product_half_powers n hn c,sqrt_power_nat L hL]
  have he : (a : ℝ)/2+(b : ℝ)/2+((∑j,c j : ℕ) : ℝ)/2 =
      ((a+b+∑j,c j : ℕ) : ℝ)/2 := by push_cast; ring
  calc
    _ = ((2 : ℝ)^Fintype.card J*4)*
        ((n^((a : ℝ)/2)*n^((b : ℝ)/2))*n^(((∑j,c j : ℕ) : ℝ)/2))*
        L^((Fintype.card J : ℝ)/2) := by ring
    _ = _ := by rw [←Real.rpow_add hn,←Real.rpow_add hn,he,pow_add]; norm_num

theorem critical_product_rate_envelope (n L : ℝ) (hn : 0<n) (hL : 1≤L)
    (a b h : ℕ) (c : J → ℕ) (hc : Fintype.card J≤h) :
    (2*n^((a : ℝ)/2))*(∏ j, 2*Real.sqrt L*n^((c j : ℝ)/2))*(2*n^((b : ℝ)/2)) ≤
      (2 : ℝ)^(h+2)*n^(((a+b+∑j,c j : ℕ) : ℝ)/2)*L^((h : ℝ)/2) := by
  rw [critical_product_rate_identity n L hn (by linarith) a b c]
  have hconst := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (Nat.add_le_add_right hc 2)
  have hexp : (Fintype.card J : ℝ)/2≤(h : ℝ)/2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num : (0 : ℝ)≤2)
  have hlog := Real.rpow_le_rpow_of_exponent_le hL hexp
  exact mul_le_mul (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hn.le _)) hlog
    (Real.rpow_nonneg (by linarith) _) (by positivity)

end
end GraphMatrices
