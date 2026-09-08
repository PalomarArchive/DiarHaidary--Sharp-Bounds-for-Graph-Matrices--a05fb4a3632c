import GraphMatrices.PositiveMoments
import GraphMatrices.GradedVacuumBound
import GraphMatrices.MatrixTail

namespace GraphMatrices

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
variable {I J Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω]
  [DecidableEq I] [DecidableEq J]

theorem spectralNorm_gram (A : Matrix I J ℝ) :
    spectralNorm (A*A.transpose) = (spectralNorm A)^2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A.transpose
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,
    ←spectralNorm_eq_l2Operator,spectralNorm_transpose,pow_two] using h

/-- Even Gram trace powers control rectangular norms, including empty index types. -/
theorem spectralNorm_four_mul_pow_le_gramTrace (A : Matrix I J ℝ) (q : ℕ) (hq : 0<q) :
    (spectralNorm A)^(4*q) ≤ Matrix.trace ((A*A.transpose)^(2*q)) := by
  have hHerm : (A*A.transpose).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp
  have h := MatrixTail.opNorm_even_pow_le_trace (A*A.transpose) hHerm q hq
  rw [←spectralNorm_eq_l2Operator,spectralNorm_gram,←pow_mul] at h
  convert h using 1
  congr 1
  omega

namespace FiniteLaw

theorem lpSize_nat_pow (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ω,0≤f ω)
    (k : ℕ) (hk : 0<k) :
    (μ.lpSize f (k : ℝ))^k=μ.expect (fun ω => f ω^k) := by
  have hkR : (0 : ℝ)<k := Nat.cast_pos.mpr hk
  unfold lpSize
  rw [←Real.rpow_natCast,←Real.rpow_mul (μ.expect_nonneg
    (fun ω => Real.rpow_nonneg (hf ω) _))]
  have he : (1/(k : ℝ))*(k : ℝ)=1 := by field_simp
  simp only [he,Real.rpow_one,Real.rpow_natCast]

theorem lpSize_upper_of_nat_moment (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0≤f ω)
    (k : ℕ) (hk : 0<k) (D B : ℝ) (hD : 0≤D) (hB : 0≤B)
    (h : μ.expect (fun ω => f ω^k) ≤ D*B^k) :
    μ.lpSize f (k : ℝ) ≤ D^(1/(k : ℝ))*B := by
  have hkR : (0 : ℝ)<k := by exact_mod_cast hk
  have hr := Real.rpow_le_rpow (μ.expect_nonneg (fun ω => pow_nonneg (hf ω) k)) h
    (le_of_lt (one_div_pos.mpr hkR))
  rw [Real.mul_rpow hD (pow_nonneg hB k)] at hr
  have he : (B^k)^(1/(k : ℝ)) = B := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hB]
    have hx : (k : ℝ)*(1/(k : ℝ))=1 := by field_simp
    rw [hx,Real.rpow_one]
  rw [he] at hr
  simpa only [lpSize,Real.rpow_natCast] using hr

theorem lpSize_upper_of_nat_moment_of_le (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0≤f ω)
    (k : ℕ) (hk : 0<k) (D B p : ℝ) (hD : 0≤D) (hB : 0≤B)
    (hp : 0<p) (hpk : p≤k)
    (h : μ.expect (fun ω => f ω^k) ≤ D*B^k) :
    μ.lpSize f p ≤ D^(1/(k : ℝ))*B :=
  (μ.lpSize_mono_exponent f hf hp hpk).trans
    (μ.lpSize_upper_of_nat_moment f hf k hk D B hD hB h)

end FiniteLaw
end
end GraphMatrices
