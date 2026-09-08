import GraphMatrices.FinitePaleyZygmund
import GraphMatrices.RoleColoring

namespace GraphMatrices.FiniteLaw

noncomputable section
variable {Ω : Type*} [Fintype Ω]

def lpSize (μ : FiniteLaw Ω) (f : Ω → ℝ) (p : ℝ) : ℝ :=
  (μ.expect (fun ω => f ω ^ p)) ^ (1/p)

theorem lpSize_nonneg (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (p : ℝ) :
    0 ≤ μ.lpSize f p := Real.rpow_nonneg (μ.expect_nonneg (fun ω => Real.rpow_nonneg (hf ω) p)) _

@[simp] theorem lpSize_one (μ : FiniteLaw Ω) (f : Ω → ℝ) : μ.lpSize f 1 = μ.expect f := by
  simp [lpSize]

theorem lpSize_rpow (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ω,0≤f ω)
    (p : ℝ) (hp : 0<p) :
    (μ.lpSize f p)^p=μ.expect (fun ω => f ω^p) := by
  unfold lpSize
  rw [←Real.rpow_mul (μ.expect_nonneg (fun ω => Real.rpow_nonneg (hf ω) p))]
  have he : 1/p*p=1 := by field_simp
  rw [he,Real.rpow_one]

theorem lpSize_mono_exponent (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : μ.lpSize f p ≤ μ.lpSize f q := by
  have hq : 0 < q := hp.trans_le hpq
  have hqp : 1 ≤ q/p := (le_div_iff₀ hp).mpr (by simpa using hpq)
  have h := RoleColoring.expect_rpow_le μ (fun ω => f ω^p)
    (fun ω => Real.rpow_nonneg (hf ω) p) (q/p) hqp
  have heq (ω : Ω) : (f ω^p)^(q/p) = f ω^q := by
    rw [← Real.rpow_mul (hf ω)]
    congr 1
    field_simp
  simp_rw [heq] at h
  have hr := Real.rpow_le_rpow
    (Real.rpow_nonneg (μ.expect_nonneg (fun ω => Real.rpow_nonneg (hf ω) p)) _) h
    (le_of_lt (one_div_pos.mpr hq))
  rw [← Real.rpow_mul (μ.expect_nonneg (fun ω => Real.rpow_nonneg (hf ω) p))] at hr
  have he : (q/p)*(1/q) = 1/p := by field_simp
  simpa only [he,lpSize] using hr

theorem lpSize_lower_of_event (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    {p a δ : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hprob : δ ≤ μ.prob {ω | a ≤ f ω}) :
    a * δ^(1/p) ≤ μ.lpSize f p := by
  have hm := μ.rpow_moment_lower_of_event f hf ha hp
  have hlo : a^p*δ ≤ μ.expect (fun ω => f ω^p) :=
    (mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg ha p)).trans hm
  have hroot := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha p) hδ) hlo
    (le_of_lt (one_div_pos.mpr hp))
  rw [Real.mul_rpow (Real.rpow_nonneg ha p) hδ, ← Real.rpow_mul ha] at hroot
  have he : p*(1/p) = 1 := by field_simp
  simpa only [he,Real.rpow_one,lpSize] using hroot

/-- First and second moment estimates at a common scale imply every positive-p lower estimate. -/
theorem lpSize_lower_of_first_second (μ : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    {p α β T : ℝ} (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hfirst : α*T ≤ μ.expect f) (hsecond : μ.expect (fun ω => f ω^2) ≤ β*T^2) :
    (α/2 * (α^2/(4*β))^(1/p)) * T ≤ μ.lpSize f p := by
  have hprob := μ.probability_large_of_moments f hf
    (mul_pos hα hT) (mul_pos hβ (sq_pos_of_pos hT)) hfirst hsecond
  have he : (α*T)^2/(4*(β*T^2)) = α^2/(4*β) := by field_simp
  rw [he] at hprob
  have h := μ.lpSize_lower_of_event f hf hp (a := α*T/2) (δ := α^2/(4*β))
    (by positivity) (by positivity) hprob
  convert h using 1
  ring

theorem lowerConstant_pos {p α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < α/2 * (α^2/(4*β))^(1/p) := by positivity

end
end GraphMatrices.FiniteLaw
