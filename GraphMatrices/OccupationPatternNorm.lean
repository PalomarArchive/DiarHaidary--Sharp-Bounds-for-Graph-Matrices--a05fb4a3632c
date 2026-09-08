import GraphMatrices.CriticalFactorization
import GraphMatrices.SchurBound

/-! Exact unit norm bounds for the separator-internal occupation-pattern gate. -/

namespace GraphMatrices.CriticalFactorization

noncomputable section
open scoped BigOperators Classical symmDiff
open OccupationCreation
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem patternAtom_abs_le_one (A F target source : Finset E) (hF : F ⊆ A) :
    |patternAtom A F target source| ≤ 1 := by
  rw [patternAtom_apply A F target source hF]
  split_ifs <;> norm_num

theorem patternAtom_column_sum_le (A F source : Finset E) (hF : F ⊆ A) :
    (∑ target : State E, |patternAtom A F target source|) ≤ 1 := by
  rw [Finset.sum_eq_single (A ∆ source)]
  · exact patternAtom_abs_le_one A F _ source hF
  · intro target _ htarget
    rw [patternAtom_apply A F target source hF]
    simp [htarget]
  · simp

theorem toggle_eq_iff (A source target : Finset E) :
    target = A ∆ source ↔ source = A ∆ target := by
  constructor <;> intro h <;> subst_vars <;> simp

theorem patternAtom_row_sum_le (A F target : Finset E) (hF : F ⊆ A) :
    (∑ source : State E, |patternAtom A F target source|) ≤ 1 := by
  rw [Finset.sum_eq_single (A ∆ target)]
  · exact patternAtom_abs_le_one A F target _ hF
  · intro source _ hsource
    rw [patternAtom_apply A F target source hF]
    have ht : target ≠ A ∆ source := fun h => hsource ((toggle_eq_iff A source target).1 h)
    simp [ht]
  · simp

theorem patternAtom_norm_le_one (A F : Finset E) (hF : F ⊆ A) :
    spectralNorm (patternAtom A F) ≤ 1 := by
  have h := spectralNorm_schur (patternAtom A F) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (fun target => patternAtom_row_sum_le A F target hF)
    (fun source => patternAtom_column_sum_le A F source hF)
  simpa using h

end
end GraphMatrices.CriticalFactorization
