import GraphMatrices.ClassificationTarget
import GraphMatrices.MomentRootBounds

namespace GraphMatrices.Classification

noncomputable section
open Filter

/-- The analytic endgame. The separate graph estimates must still be supplied. -/
theorem full_of_expected_lower_and_moment_upper
    (hlower : ∀H : Shape, ∃a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a*H.rate n≤H.expectedNorm n)
    (hupper : ∀(H : Shape) (p : ℝ), 0<p → ∃B : ℝ, 0<B ∧
      ∀ᶠ n : ℕ in atTop, H.normMoment p n≤B*H.rate n) :
    FullClassificationStatement := by
  intro H p hp
  obtain ⟨a,ha,hfirst⟩ := hlower H
  obtain ⟨B,hB,hsecond⟩ := hupper H 2 (by norm_num)
  obtain ⟨C,hC,hpupper⟩ := hupper H p hp
  let c := a/2*(a^2/(4*B^2))^(1/p)
  have hc : 0<c := FiniteLaw.lowerConstant_pos ha (sq_pos_of_pos hB)
  refine ⟨c,max C c,hc,le_max_right _ _,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hfirst,hsecond,hpupper,eventually_ge_atTop 1] with n h1 h2 hpn hn
  have hT : 0<H.rate n := H.rate_pos (by omega)
  have h2sq := pow_le_pow_left₀ (H.normMoment_nonneg 2 n) h2 2
  have hpow : H.normMoment 2 n^2 =
      independentSignLaw.expect (fun σ => H.randomNorm n σ^2) := by
    exact FiniteLaw.lpSize_nat_pow independentSignLaw (H.randomNorm n) (H.randomNorm_nonneg n) 2 (by norm_num)
  rw [hpow,mul_pow] at h2sq
  have hlo := FiniteLaw.lpSize_lower_of_first_second independentSignLaw
    (H.randomNorm n) (H.randomNorm_nonneg n) hp ha (sq_pos_of_pos hB) hT h1 h2sq
  refine ⟨hlo,?_⟩
  exact hpn.trans (mul_le_mul_of_nonneg_right (le_max_left C c) hT.le)

end
end GraphMatrices.Classification
