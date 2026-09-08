import GraphMatrices.PositiveMoments
import GraphMatrices.HalfPowerRates

namespace GraphMatrices.FiniteLaw

noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem lpSize_lower_of_second_fourth (μ : FiniteLaw Ω) (f : Ω → ℝ)
    (hf : ∀ ω,0≤f ω) {p α β T : ℝ}
    (hp : 0<p) (hα : 0<α) (hβ : 0<β) (hT : 0<T)
    (hsecond : α*T^2≤μ.expect (fun ω => f ω^2))
    (hfourth : μ.expect (fun ω => f ω^4)≤β*T^4) :
    (Real.sqrt (α/2)*(α^2/(4*β))^(1/p))*T≤μ.lpSize f p := by
  have hfourth' : μ.expect (fun ω => (f ω^2)^2)≤β*T^4 := by
    simpa only [←pow_mul] using hfourth
  have hprob := μ.probability_large_of_moments (fun ω => f ω^2) (fun _ => sq_nonneg _)
    (show 0<α*T^2 by positivity) (show 0<β*T^4 by positivity) hsecond hfourth'
  have he : (α*T^2)^2/(4*(β*T^4))=α^2/(4*β) := by field_simp
  rw [he] at hprob
  have hthreshold : (Real.sqrt (α/2)*T)^2=α*T^2/2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hevent : {ω | α*T^2/2≤f ω^2} = {ω | Real.sqrt (α/2)*T≤f ω} := by
    ext ω
    rw [←hthreshold]
    exact sq_le_sq₀ (by positivity) (hf ω)
  rw [hevent] at hprob
  have h := μ.lpSize_lower_of_event f hf hp (by positivity) (by positivity) hprob
  calc
    _ = (Real.sqrt (α/2)*T)*(α^2/(4*β))^(1/p) := by ring
    _ ≤ _ := h

end
end GraphMatrices.FiniteLaw
