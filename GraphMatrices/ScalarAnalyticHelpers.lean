import GraphMatrices.ScalarMomentBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.BigOperators

namespace GraphMatrices.ScalarMomentBounds

noncomputable section
open scoped BigOperators

@[simp] theorem defectSeries_zero (B n : ℕ) : defectSeries B n 0 = 1 := by
  simp [defectSeries]

theorem defectSeries_succ (B n t : ℕ) :
    defectSeries B n (t+1) = n^(t+1)+B*defectSeries B n t := by
  unfold defectSeries
  rw [Finset.sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero]
  rw [Finset.mul_sum]
  have hsum : (∑ d ∈ Finset.range (t+1), B^(d+1)*n^(t+1-(d+1))) =
      ∑ d ∈ Finset.range (t+1), B*(B^d*n^(t-d)) := by
    apply Finset.sum_congr rfl
    intro d _
    simp only [Nat.add_sub_add_right,pow_succ]
    ring
  rw [hsum]
  omega

theorem defectSeries_le_twice (B n t : ℕ) (h : 2*B ≤ n) :
    defectSeries B n t ≤ 2*n^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [defectSeries_succ,pow_succ]
    calc
      n^t*n+B*defectSeries B n t ≤ n^t*n+B*(2*n^t) := Nat.add_le_add_left (Nat.mul_le_mul_left B ih) _
      _ ≤ 2*(n^t*n) := by nlinarith [Nat.mul_le_mul_right (n^t) h]

theorem defectSeries_le_main_add_error (B n t : ℕ) (ht : 0 < t) (h : 2*B ≤ n) :
    defectSeries B n t ≤ n^t+2*B*n^(t-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [defectSeries_succ]
  have hle := defectSeries_le_twice B n u h
  simpa only [Nat.succ_sub_one,mul_assoc,mul_left_comm B 2] using
    Nat.add_le_add_left (Nat.mul_le_mul_left B hle) (n^(u+1))

theorem real_sub_pow_le_descFactorial (n q : ℕ) (hq : q ≤ n) :
    ((n : ℝ)-q)^q ≤ (n.descFactorial q : ℝ) := by
  have hnat : (n-q)^q ≤ n.descFactorial q :=
    (Nat.pow_le_pow_left (by omega : n-q ≤ n+1-q) q).trans (Nat.pow_sub_le_descFactorial n q)
  exact_mod_cast hnat

/-- Uniform Gaussian-baseline loss at logarithmic moment orders. -/
theorem descFactorial_pow_ge_half (n q c : ℕ) (hn : 0 < n)
    (hsmall : 2*c*q*q ≤ n) :
    (n : ℝ)^(c*q)/2 ≤ (n.descFactorial q : ℝ)^c := by
  by_cases hc : c=0
  · subst c
    norm_num
  by_cases hq0 : q=0
  · subst q
    norm_num
  have hc1 : 1 ≤ c := by omega
  have hq1 : 1 ≤ q := by omega
  have hqn : q ≤ n := by
    have h1 : 1 ≤ 2*c*q := Nat.succ_le_of_lt
      (Nat.mul_pos (Nat.mul_pos (by decide) (by omega : 0<c)) (by omega : 0<q))
    have h2 : q ≤ 2*c*q*q := by simpa only [one_mul] using Nat.mul_le_mul_right q h1
    exact h2.trans hsmall
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hsmallR : 2*(c : ℝ)*q*q ≤ n := by exact_mod_cast hsmall
  have hratio : (q : ℝ)/n ≤ 1 := (div_le_one hnR).mpr hqR
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(q : ℝ)/n by
    rw [neg_div]
    linarith) (c*q)
  have hhalf : (1/2 : ℝ) ≤ (1-(q : ℝ)/n)^(c*q) := by
    have hprod : (c : ℝ)*q*q/n ≤ 1/2 := by
      apply (div_le_iff₀ hnR).mpr
      nlinarith
    simp only [Nat.cast_mul] at hb
    have hid : (1 : ℝ)+(c : ℝ)*q*(-(q : ℝ)/n) = 1-(c : ℝ)*q*q/n := by ring
    rw [hid] at hb
    simpa only [neg_div,sub_eq_add_neg] using le_trans (by linarith : (1/2 : ℝ) ≤ 1-(c : ℝ)*q*q/n) hb
  have hdesc := real_sub_pow_le_descFactorial n q hqn
  calc
    (n : ℝ)^(c*q)/2 ≤ (n : ℝ)^(c*q)*(1-(q : ℝ)/n)^(c*q) := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (n : ℝ)^(c*q))
    _ = ((n : ℝ)-q)^(c*q) := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ = (((n : ℝ)-q)^q)^c := by rw [← pow_mul,Nat.mul_comm q c]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hqR) q) hdesc c

end
end GraphMatrices.ScalarMomentBounds
