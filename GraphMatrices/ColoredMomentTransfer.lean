import GraphMatrices.ColorProjectionNorm
import GraphMatrices.PositiveMoments

namespace GraphMatrices

noncomputable section
open ColorProjectionNorm OffDiagonalModel RoleColoring
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {n r s : ℕ}

theorem coloredGraphMatrix_eq_pool (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) (χ : Fin n → α) :
    coloredGraphMatrix G left right W hW χ =
      poolGraphMatrix G left right (fun i => some (χ i)) W hW := by
  ext row col
  unfold coloredGraphMatrix poolGraphMatrix
  apply Finset.sum_congr rfl
  intro φ _
  simp only [Compatible,PoolColored,Option.some.injEq,shapeMonomial,FiniteLaw.indicator,
    Set.mem_setOf_eq,RespectsColors]
  split_ifs <;> simp_all

theorem lpSize_graph_upper_from_uniform_pools (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (p B : ℝ) (hp : 1≤p) (hB : 0≤B)
    (hpool : ∀χ : Fin n → Option α,
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) p≤B) :
    independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
      spectralNorm (offDiagonalGraphMatrix G left right σ)) p ≤
        (Fintype.card α : ℝ)^Fintype.card α*B := by
  have hp0 : 0<p := by linarith
  have hcol (χ : Fin n → α) :
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (coloredGraphMatrix G left right (offDiagonalInput σ)
          (offDiagonalInput_isSignMatrix σ).symmetric χ)^p) ≤ B^p := by
    have h := Real.rpow_le_rpow (independentSignLaw.lpSize_nonneg _ (fun _ => spectralNorm_nonneg _) p)
      (hpool (fun i => some (χ i))) hp0.le
    rw [independentSignLaw.lpSize_rpow _ (fun _ => spectralNorm_nonneg _) p hp0] at h
    simpa only [coloredGraphMatrix_eq_pool,poolSignGraphMatrix] using h
  have havg := (colorLaw (α := α) (β := Fin n)).expect_mono hcol
  rw [FiniteLaw.expect_const] at havg
  have h := expect_spectralNorm_graphMatrix_rpow_le_colored independentSignLaw G left right
    (fun σ : EdgeCoordinate n → Bool => offDiagonalInput σ)
    (fun σ => (offDiagonalInput_isSignMatrix σ).symmetric) p hp
  have hc0 : 0≤(Fintype.card α : ℝ)^Fintype.card α := by positivity
  have hmoment :
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (offDiagonalGraphMatrix G left right σ)^p) ≤
      ((Fintype.card α : ℝ)^Fintype.card α*B)^p := by
    rw [Real.mul_rpow hc0 hB]
    exact h.trans (mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hc0 p))
  have hroot := Real.rpow_le_rpow (independentSignLaw.expect_nonneg
    (fun σ => Real.rpow_nonneg (spectralNorm_nonneg (offDiagonalGraphMatrix G left right σ)) p))
    hmoment (one_div_pos.mpr hp0).le
  rw [←Real.rpow_mul (mul_nonneg hc0 hB)] at hroot
  have he : p*(1/p)=1 := by field_simp
  simpa only [he,Real.rpow_one,FiniteLaw.lpSize] using hroot

end
end GraphMatrices
