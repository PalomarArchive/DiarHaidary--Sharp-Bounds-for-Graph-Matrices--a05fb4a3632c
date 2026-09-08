import GraphMatrices.LogarithmicOrders
import GraphMatrices.CriticalArithmetic

namespace GraphMatrices.LogarithmicOrders

noncomputable section
open Filter

def upperGrade (A B n : ℕ) : ℕ := A*upperOrder 1 n+B

/-- Every fixed affine grade in the logarithmic order satisfies all operator error bounds. -/
theorem eventually_upper_grade_conditions (A B h : ℕ) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      0<n ∧ 0<upperOrder 1 n ∧ 1≤logSize n ∧
      Real.log (n : ℝ)≤4*(upperOrder 1 n : ℝ) ∧
      p≤4*(upperOrder 1 n : ℝ) ∧
      2*(h : ℝ)*(1+2*(upperGrade A B n : ℝ))^(h+1)≤n ∧
      (1+2*(upperGrade A B n : ℝ))^h≤Real.sqrt (n : ℝ) ∧
      (upperGrade A B n : ℝ)+1≤(2*A+B+1 : ℕ)*logSize n := by
  let M : ℝ := 2*A+2*B+2
  have hM : 0<M := by dsimp [M]; positivity
  let H : ℝ := 2*h+1
  have hH : 0<H := by dsimp [H]; positivity
  have hpoly := eventually_affine_log_pow_le M M (h+1) hM hM.le
    (by norm_num : (0 : ℝ)<1) (show 0<1/H by positivity)
  have herror := eventually_affine_log_pow_le M M h hM hM.le
    (by norm_num : (0 : ℝ)<1/2) (by norm_num : (0 : ℝ)<1)
  filter_upwards [hpoly,herror,tendsto_logSize.eventually_ge_atTop (max 1 p),
    eventually_ge_atTop 1] with n hp he hl hn
  have hn0 : 0<n := by omega
  have hL : 1≤logSize n := (le_max_left 1 p).trans hl
  have hLp : p≤logSize n := (le_max_right 1 p).trans hl
  have hL0 : 0≤logSize n := by linarith
  have hqlo : logSize n≤(upperOrder 1 n : ℝ) := by
    simpa only [upperOrder,one_mul] using Nat.le_ceil (logSize n)
  have hqhi : (upperOrder 1 n : ℝ)≤logSize n+1 := by
    simpa only [upperOrder,one_mul] using (Nat.ceil_lt_add_one hL0).le
  have hq0 : 0<upperOrder 1 n := by
    apply (Nat.cast_pos (α := ℝ)).mp
    linarith
  have hgrade : (upperGrade A B n : ℝ)=A*(upperOrder 1 n : ℝ)+B := by
    simp only [upperGrade,Nat.cast_add,Nat.cast_mul]
  have hbase : 1+2*(upperGrade A B n : ℝ)≤M*logSize n+M := by
    rw [hgrade]
    have h := mul_le_mul_of_nonneg_left hqhi (Nat.cast_nonneg (α := ℝ) A)
    dsimp [M]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hL0]
  have hmain := pow_le_pow_left₀ (by positivity) hbase (h+1)
  rw [Real.rpow_one] at hp
  have hscale := mul_le_mul_of_nonneg_left (hmain.trans hp) hH.le
  have hhcancel : H*(1/H*(n : ℝ))=n := by field_simp
  rw [hhcancel] at hscale
  have hsmall : 2*(h : ℝ)*(1+2*(upperGrade A B n : ℝ))^(h+1)≤n := by
    dsimp [H] at hscale
    nlinarith [pow_nonneg (by positivity : 0≤1+2*(upperGrade A B n : ℝ)) (h+1)]
  have herr := (pow_le_pow_left₀ (by positivity) hbase h).trans he
  rw [one_mul,←Real.sqrt_eq_rpow] at herr
  have hlogn : Real.log (n : ℝ)≤logSize n :=
    Real.log_le_log (Nat.cast_pos.mpr hn0) (by have hnR := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hgradeL : (upperGrade A B n : ℝ)+1≤(2*A+B+1 : ℕ)*logSize n := by
    rw [hgrade]
    push_cast
    have h := mul_le_mul_of_nonneg_left hqhi (Nat.cast_nonneg (α := ℝ) A)
    nlinarith [mul_nonneg (show (0 : ℝ)≤A+B+1 by positivity) (show 0≤logSize n-1 by linarith)]
  exact ⟨hn0,hq0,hL,by linarith,by linarith,hsmall,herr,hgradeL⟩

end
end GraphMatrices.LogarithmicOrders
