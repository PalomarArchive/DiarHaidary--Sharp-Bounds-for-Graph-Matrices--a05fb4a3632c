import GraphMatrices.HalfPowerRates
import GraphMatrices.LogarithmicOrders

namespace GraphMatrices

noncomputable section
open LogarithmicOrders

theorem pool_div_lower (n h : ℕ) (hh : 0<h) (hn : h≤n) :
    (n : ℝ)/(2*h) ≤ (n/h : ℕ) := by
  have hm : 1≤n/h := Nat.div_pos hn hh
  have hr := Nat.mod_lt n hh
  have he := Nat.mod_add_div n h
  have hnat : n≤2*h*(n/h) := by nlinarith
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*h)).mpr
  have hreal : (n : ℝ)≤2*(h : ℝ)*(n/h : ℕ) := by exact_mod_cast hnat
  nlinarith

theorem pool_log_lower (n h : ℕ) (hh : 0<h) (hn : 2*h^2≤n) :
    logSize n/2 ≤ logSize (n/h) := by
  have hhn : h≤n := by nlinarith
  have hm0 : 0<n/h := Nat.div_pos hhn hh
  have hn0 : 0<n := by omega
  have hhR : (0 : ℝ)<h := Nat.cast_pos.mpr hh
  have hnR : 2*(h : ℝ)^2≤n := by exact_mod_cast hn
  have hlo := pool_div_lower n h hh hhn
  have hlo' : (n : ℝ)≤(n/h : ℕ)*(2*h) := (div_le_iff₀ (by positivity)).mp hlo
  have hmh : (h : ℝ)≤(n/h : ℕ) := by nlinarith
  have hs : Real.sqrt (2*(n : ℝ)) ≤ 2*(n/h : ℕ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ)≤(n/h : ℕ)-h by linarith)
      (show (0 : ℝ)≤(n/h : ℕ) by positivity)]
  have hl := Real.log_le_log (by positivity : 0<Real.sqrt (2*(n : ℝ))) hs
  rw [Real.log_sqrt (by positivity)] at hl
  exact hl

theorem pool_rate_lower (n h : ℕ) (hh : 0<h) (hn : 2*h^2≤n)
    (f g : ℝ) (hf : 0≤f) (hg : 0≤g) :
    ((1/(2*h : ℝ))^f*(1/2 : ℝ)^g)*
        ((n : ℝ)^f*(logSize n)^g) ≤
      (n/h : ℕ)^f*(logSize (n/h))^g := by
  have hhn : h≤n := by nlinarith
  have hn0 : 0<n := by omega
  have hlog0 : 0≤logSize n := (logSize_pos hn0).le
  have hbase := Real.rpow_le_rpow (by positivity : (0 : ℝ)≤(n : ℝ)/(2*h))
    (pool_div_lower n h hh hhn) hf
  have hlog := Real.rpow_le_rpow (by positivity : 0≤logSize n/2)
    (pool_log_lower n h hh hn) hg
  have hh' : (0 : ℝ)<h := Nat.cast_pos.mpr hh
  have heq : (n : ℝ)/(2*h) = 1/(2*h : ℝ)*n := by ring
  have hel : logSize n/2 = (1/2 : ℝ)*logSize n := by ring
  rw [heq,Real.mul_rpow (by positivity) (by positivity)] at hbase
  rw [hel,Real.mul_rpow (by norm_num) (logSize_pos hn0).le] at hlog
  have hmul := mul_le_mul hbase hlog
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hlog0 _))
    (Real.rpow_nonneg (by positivity : (0 : ℝ)≤(n/h : ℕ)) f)
  calc
    _ = ((1/(2*h : ℝ))^f*(n : ℝ)^f)*
        ((1/2 : ℝ)^g*(logSize n)^g) := by ring
    _ ≤ _ := hmul

end
end GraphMatrices
