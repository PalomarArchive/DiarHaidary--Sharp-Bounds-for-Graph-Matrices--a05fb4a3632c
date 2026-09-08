import GraphMatrices.MomentRootBounds
import GraphMatrices.LogarithmicOrders

namespace GraphMatrices

noncomputable section

theorem dimension_root_le_exp (n r k : ℕ) (hn : 0<n) (hk : 0<k)
    (hlog : Real.log (n : ℝ)≤k) :
    ((n : ℝ)^r)^(1/(k : ℝ)) ≤ Real.exp r := by
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ)<k := Nat.cast_pos.mpr hk
  rw [Real.rpow_def_of_pos (pow_pos hnR r),Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h : (r : ℝ)*Real.log n≤(r : ℝ)*k :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have hdiv : (r : ℝ)*Real.log n/(k : ℝ) ≤ r := (div_le_iff₀ hkR).mpr h
  simpa only [div_eq_mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using hdiv

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]

theorem lpSize_upper_of_log_moment (μ : FiniteLaw Ω) (f : Ω → ℝ)
    (hf : ∀ ω,0≤f ω) (n r k : ℕ) (hn : 0<n) (hk : 0<k)
    (hlog : Real.log (n : ℝ)≤k) (B p : ℝ) (hB : 0≤B)
    (hp : 0<p) (hpk : p≤k)
    (h : μ.expect (fun ω => f ω^k) ≤ (n : ℝ)^r*B^k) :
    μ.lpSize f p ≤ Real.exp r*B := by
  exact (μ.lpSize_upper_of_nat_moment_of_le f hf k hk ((n : ℝ)^r) B p
    (by positivity) hB hp hpk h).trans
      (mul_le_mul_of_nonneg_right (dimension_root_le_exp n r k hn hk hlog) hB)

end FiniteLaw
end
end GraphMatrices
