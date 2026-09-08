import GraphMatrices.WalshFourthMoment
import GraphMatrices.FiniteLocalMoments

namespace GraphMatrices.Walsh

noncomputable section
open scoped BigOperators
open MatrixAverageContraction FiniteLocalMoments

variable {E : Type*} [Fintype E] [DecidableEq E]

def fourierCoefficient (S : Finset E) (f : (E → Bool) → ℝ) : ℝ :=
  independentSignLaw.expect (fun σ => character S σ * f σ)

theorem character_flipOne_of_mem (x : E) (S : Finset E) (hx : x ∈ S)
    (σ : E → Bool) : character S (flipOne x σ) = -character S σ := by
  have hS : S = insert x (S.erase x) := (Finset.insert_erase hx).symm
  rw [hS, character_insert x _ (Finset.notMem_erase _ _),
    character_insert x _ (Finset.notMem_erase _ _), sign_flipOne,
    character_flipOne_of_not_mem x _ (Finset.notMem_erase _ _)]
  ring

theorem dependsOn_flipOne {T : Finset E} {f : (E → Bool) → ℝ}
    (hf : DependsOn T f) (x : E) (hx : x ∉ T) (σ : E → Bool) :
    f (flipOne x σ) = f σ := by
  apply hf
  intro y hy
  have hyx : y ≠ x := by intro h; subst y; exact hx hy
  simp [flipOne, xorFlip, hyx]

theorem fourierCoefficient_eq_zero_of_not_subset (S T : Finset E)
    (f : (E → Bool) → ℝ) (hf : DependsOn T f) (hST : ¬ S ⊆ T) :
    fourierCoefficient S f = 0 := by
  obtain ⟨x,hxS,hxT⟩ := Finset.not_subset.mp hST
  have h := independent_expect_xorFlip (fun y => decide (y = x))
    (fun σ => character S σ * f σ)
  change independentSignLaw.expect (fun σ => character S (flipOne x σ) * f (flipOne x σ)) = _ at h
  simp_rw [character_flipOne_of_mem x S hxS, dependsOn_flipOne hf x hxT, neg_mul] at h
  rw [FiniteLaw.expect_neg] at h
  unfold fourierCoefficient
  linarith

theorem fourierCoefficient_eq_zero_of_degree {d : ℕ} {f : (E → Bool) → ℝ}
    (hf : HasLocalDegree d f) (S : Finset E) (hSd : d < S.card) :
    fourierCoefficient S f = 0 := by
  induction hf with
  | atom T f hT hf =>
    apply fourierCoefficient_eq_zero_of_not_subset S T f hf
    intro hST
    have h := Finset.card_le_card hST
    omega
  | zero => simp [fourierCoefficient]
  | @add f g hf hg ihf ihg =>
    simp only [fourierCoefficient, mul_add, FiniteLaw.expect_add] at *
    rw [ihf,ihg,add_zero]
  | @smul c f hf ih =>
    have heq (σ : E → Bool) : character S σ * (c*f σ) = c*(character S σ*f σ) := by ring
    simp_rw [fourierCoefficient, heq, FiniteLaw.expect_smul]
    change c * fourierCoefficient S f = 0
    rw [ih,mul_zero]

theorem series_fourierCoefficient (f : (E → Bool) → ℝ) (σ : E → Bool) :
    series Finset.univ (fun S => fourierCoefficient S f) σ = f σ := by
  simp only [series, polynomial, Finset.powerset_univ, fourierCoefficient,
    independentSignLaw_expect_eq_walsh]
  exact (character_reconstruction f σ).symm

end
end GraphMatrices.Walsh

namespace GraphMatrices.FiniteLocalMoments.HasLocalDegree

noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The Boolean L4/L2 estimate, derived for the project's existing local-degree predicate. -/
theorem fourth_moment_le {d : ℕ} {f : (E → Bool) → ℝ} (hf : HasLocalDegree d f) :
    independentSignLaw.expect (fun σ => (f σ)^4) ≤
      (9 : ℝ)^d * (independentSignLaw.expect (fun σ => (f σ)^2))^2 := by
  have h := Walsh.series_fourth_le_nine_pow Finset.univ
    (fun S => Walsh.fourierCoefficient S f) d (fun S _ hS =>
      Walsh.fourierCoefficient_eq_zero_of_degree hf S hS)
  simpa only [Walsh.series_fourierCoefficient] using h

end
end GraphMatrices.FiniteLocalMoments.HasLocalDegree
