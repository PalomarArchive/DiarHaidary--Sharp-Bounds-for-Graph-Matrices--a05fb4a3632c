import GraphMatrices.LogarithmicOrders
import GraphMatrices.SampleAmplification

namespace GraphMatrices.LogarithmicOrders

noncomputable section
open Filter

def samplingRate (K : ℝ) : ℝ := 1/(2*Real.log K)

theorem samplingRate_pos {K : ℝ} (hK : 1<K) : 0<samplingRate K := by
  unfold samplingRate
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hK))

theorem sampling_power_le_sqrt {K : ℝ} (hK : 1<K) {n : ℕ} (hn : 0<n) :
    K^(lowerOrder (samplingRate K) n) ≤ Real.sqrt (2*(n : ℝ)) := by
  have hK0 : 0<K := by linarith
  have hlK : 0<Real.log K := Real.log_pos hK
  have hn0 : (0 : ℝ)<2*n := by positivity
  have hfloor : (lowerOrder (samplingRate K) n : ℝ) ≤ samplingRate K*logSize n :=
    Nat.floor_le (mul_nonneg (samplingRate_pos hK).le (logSize_pos hn).le)
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hK0,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Real.log K*(samplingRate K*logSize n) := mul_le_mul_of_nonneg_left hfloor hlK.le
    _ = _ := by
      unfold samplingRate logSize
      field_simp
      <;> ring

theorem sampling_count_suffices_general {K : ℝ} (hK : 1<K) {n : ℕ}
    (hn0 : 0<n) (M : ℝ) (hM : 0≤M) (hn : 2*M^2 ≤ (n : ℝ)) :
    M*K^(lowerOrder (samplingRate K) n) ≤ (n : ℝ) := by
  have hroot : M*Real.sqrt (2*(n : ℝ)) ≤ n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0≤(n : ℝ)-2*M^2 by linarith)]
  exact (mul_le_mul_of_nonneg_left (sampling_power_le_sqrt hK hn0) hM).trans hroot

theorem eventually_sampling_count {K : ℝ} (hK : 1<K) (M : ℝ) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, M*K^(lowerOrder (samplingRate K) n) ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2*M^2)))] with n hn
  apply sampling_count_suffices_general hK (by omega) M hM
  exact (Nat.le_ceil (2*M^2)).trans (by exact_mod_cast (show Nat.ceil (2*M^2)≤n by omega))

theorem sampling_count_suffices {K : ℝ} (hK : 1<K) {n : ℕ}
    (hn : 2*8192^2 ≤ n) : 8192*K^(lowerOrder (samplingRate K) n) ≤ (n : ℝ) := by
  have hn0 : 0<n := by omega
  have hnR : (2*8192^2 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : (8192 : ℝ)*Real.sqrt (2*(n : ℝ)) ≤ n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0≤(n : ℝ)-2*8192^2 by linarith)]
  exact (mul_le_mul_of_nonneg_left (sampling_power_le_sqrt hK hn0) (by norm_num)).trans hroot

/-- One logarithmic order simultaneously satisfies every finite scalar counting and sampling condition. -/
theorem eventual_scalar_conditions (c : ℕ) {K : ℝ} (hK : 1<K) :
    ∀ᶠ n : ℕ in atTop,
      0<n ∧ 0<lowerOrder (samplingRate K) n ∧
      samplingRate K/2*logSize n ≤ (lowerOrder (samplingRate K) n : ℝ) ∧
      lowerOrder (samplingRate K) n ≤ n ∧
      2*c*(lowerOrder (samplingRate K) n)*(lowerOrder (samplingRate K) n) ≤ n ∧
      2*((4*lowerOrder (samplingRate K) n+1)^(6*c+8)) ≤ n ∧
      8192*K^(lowerOrder (samplingRate K) n) ≤ (n : ℝ) := by
  let δ := samplingRate K
  have hδ : 0<δ := samplingRate_pos hK
  let b : ℝ := 2*c+1
  have hb : 0<b := by dsimp [b]; positivity
  have hpoly := eventually_affine_log_pow_le δ 1 2 hδ (by norm_num) (by norm_num : (0:ℝ)<1)
    (show 0<1/b by positivity)
  have hdef := eventually_affine_log_pow_le (4*δ) 1 (6*c+8) (by positivity) (by norm_num)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hpoly,hdef,eventual_lowerOrder_bounds hδ,eventually_ge_atTop (2*8192^2)] with n hp hd hq hn
  let q := lowerOrder δ n
  have hn0 : 0<n := by omega
  have hq0 : 0<q := hq.1
  have hqR : (0 : ℝ)≤q := by positivity
  have hq1 : (1 : ℝ)≤q := by exact_mod_cast hq0
  have hupper : (q : ℝ)≤δ*logSize n := hq.2.2
  have hscale : b*(δ*logSize n+1)^2 ≤ (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp hb.le
    rw [Real.rpow_one] at h
    have he : b*(1/b*(n : ℝ)) = n := by field_simp
    rw [he] at h
    exact h
  have hqp : (q : ℝ)^2≤(δ*logSize n+1)^2 :=
    pow_le_pow_left₀ hqR (by linarith) 2
  have hscaled := mul_le_mul_of_nonneg_left hqp hb.le
  have hsmallR : 2*(c : ℝ)*q*q≤n := by dsimp [b] at hscale hscaled; nlinarith [sq_nonneg (q : ℝ)]
  have hqnR : (q : ℝ)≤n := by
    have hb1 : 1≤b := by dsimp [b]; have h := Nat.cast_nonneg (α := ℝ) c; linarith
    nlinarith [sq_nonneg (q : ℝ), mul_nonneg (show 0≤b-1 by linarith) (sq_nonneg (q : ℝ))]
  have hsmall : 2*c*q*q≤n := by exact_mod_cast hsmallR
  have hqn : q≤n := by exact_mod_cast hqnR
  have hd0 : (4*(q : ℝ)+1)^(6*c+8) ≤ (4*δ*logSize n+1)^(6*c+8) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [Real.rpow_one] at hd
  have hdR : 2*(4*(q : ℝ)+1)^(6*c+8)≤n := by linarith
  have hdn : 2*(4*q+1)^(6*c+8)≤n := by exact_mod_cast hdR
  exact ⟨hn0,hq0,hq.2.1,hqn,hsmall,hdn,sampling_count_suffices hK hn⟩

end
end GraphMatrices.LogarithmicOrders
