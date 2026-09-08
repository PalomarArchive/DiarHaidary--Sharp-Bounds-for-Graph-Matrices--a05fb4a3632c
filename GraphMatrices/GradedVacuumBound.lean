import GraphMatrices.GraphWalshTransitions
import GraphMatrices.MatrixMask

namespace GraphMatrices

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem abs_entry_le_spectralNorm (A : Matrix I J ℝ) (i : I) (j : J) :
    |A i j| ≤ spectralNorm A := by
  have h := unit_bilinear_le_spectralNorm A
    (EuclideanSpace.basisFun I ℝ i) (EuclideanSpace.basisFun J ℝ j)
    ((EuclideanSpace.basisFun I ℝ).norm_eq_one i)
    ((EuclideanSpace.basisFun J ℝ).norm_eq_one j)
  simpa [EuclideanSpace.basisFun_apply, euclideanOperator_apply,
    PiLp.inner_apply, Finset.mul_sum] using h

theorem spectralNorm_pow_le (A : Matrix I I ℝ) (q : ℕ) :
    spectralNorm (A^q) ≤ (spectralNorm A)^q := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    haveI := h
    have hz : A^q = 0 := Subsingleton.elim _ _
    rw [hz, spectralNorm_zero]
    exact pow_nonneg (spectralNorm_nonneg A) q
  | inr h =>
    haveI := h
    exact norm_pow_le A q

namespace GradedVacuumBound

def Banded (A : Matrix I J ℝ) (outGrade : I → ℕ) (inGrade : J → ℕ) (d : ℕ) : Prop :=
  ∀ i j, A i j ≠ 0 → outGrade i ≤ inGrade j + d

def cutoff (A : Matrix I I ℝ) (grade : I → ℕ) (K : ℕ) : Matrix I I ℝ :=
  maskMatrix A (fun i => grade i ≤ K) (fun i => grade i ≤ K)

theorem banded_mul (A : Matrix I J ℝ) (B : Matrix J L ℝ)
    (gI : I → ℕ) (gJ : J → ℕ) (gL : L → ℕ) (a b : ℕ)
    (hA : Banded A gI gJ a) (hB : Banded B gJ gL b) :
    Banded (A*B) gI gL (a+b) := by
  intro i k h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hj
  have hI := hA i j h₁
  have hJ := hB j k h₂
  omega

theorem pow_cutoff_apply (A : Matrix I I ℝ) (grade : I → ℕ) (d K q : ℕ)
    (hA : Banded A grade grade d) (i j : I) (hj : grade j + q*d ≤ K) :
    (A^q) i j = ((cutoff A grade K)^q) i j := by
  induction q generalizing i j with
  | zero => rfl
  | succ q ih =>
    rw [Nat.succ_mul] at hj
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : A k j = 0
    · simp [hk, cutoff, maskMatrix]
    · have hband := hA k j hk
      have hgk : grade k ≤ K := by omega
      have hgj : grade j ≤ K := by omega
      have hpath : grade k + q*d ≤ K := by omega
      rw [ih i k hpath]
      simp [cutoff, maskMatrix, hgk, hgj]

theorem vacuum_sum_le_cutoff_norm (A : Matrix I I ℝ) (grade : I → ℕ) (d K q : ℕ)
    (hA : Banded A grade grade d) (vac : L → I) (hgrade : ∀ l, grade (vac l) = 0)
    (hK : q*d ≤ K) :
    (∑ l, (A^q) (vac l) (vac l)) ≤ (Fintype.card L : ℝ) * (spectralNorm (cutoff A grade K))^q := by
  calc
    _ ≤ ∑ l : L, (spectralNorm (cutoff A grade K))^q := by
      apply Finset.sum_le_sum
      intro l _
      rw [pow_cutoff_apply A grade d K q hA (vac l) (vac l) (by simpa [hgrade] using hK)]
      exact (le_abs_self _).trans ((abs_entry_le_spectralNorm _ _ _).trans (spectralNorm_pow_le _ _))
    _ = _ := by simp

theorem cutoff_gram_eq (A : Matrix I J ℝ) (gI : I → ℕ) (gJ : J → ℕ) (d K : ℕ)
    (hAt : Banded A.transpose gJ gI d) :
    cutoff (A*A.transpose) gI K =
      maskMatrix A (fun i => gI i ≤ K) (fun j => gJ j ≤ K+d) *
        (maskMatrix A (fun i => gI i ≤ K) (fun j => gJ j ≤ K+d)).transpose := by
  classical
  ext i j
  by_cases hi : gI i ≤ K <;> by_cases hj : gI j ≤ K
  · simp only [cutoff, maskMatrix, hi, hj, true_and, and_self, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : gJ k ≤ K+d
    · simp [hk]
    · have hz : A i k = 0 := by
        by_contra h
        have hband := hAt k i h
        exact hk (by omega)
      simp [hk,hz]
  all_goals simp [cutoff, maskMatrix, hi, hj, Matrix.mul_apply]

theorem gram_vacuum_sum_le (A : Matrix I J ℝ) (gI : I → ℕ) (gJ : J → ℕ) (d K q : ℕ)
    (hA : Banded A gI gJ d) (hAt : Banded A.transpose gJ gI d)
    (vac : L → I) (hgrade : ∀ l, gI (vac l) = 0) (hK : q*(2*d) ≤ K) :
    (∑ l, ((A*A.transpose)^q) (vac l) (vac l)) ≤
      (Fintype.card L : ℝ) *
        (spectralNorm (maskMatrix A (fun i => gI i ≤ K) (fun j => gJ j ≤ K+d)))^(2*q) := by
  let B := maskMatrix A (fun i => gI i ≤ K) (fun j => gJ j ≤ K+d)
  have hgram : Banded (A*A.transpose) gI gI (2*d) := by
    simpa only [two_mul] using banded_mul A A.transpose gI gJ gI d d hA hAt
  have h := vacuum_sum_le_cutoff_norm (A*A.transpose) gI (2*d) K q hgram vac hgrade hK
  rw [cutoff_gram_eq A gI gJ d K hAt] at h
  have hn : spectralNorm (B*B.transpose) ≤ (spectralNorm B)^2 := by
    simpa only [spectralNorm_transpose, pow_two] using spectralNorm_mul B B.transpose
  calc
    _ ≤ (Fintype.card L : ℝ) * (spectralNorm (B*B.transpose))^q := h
    _ ≤ (Fintype.card L : ℝ) * ((spectralNorm B)^2)^q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (spectralNorm_nonneg _) hn q) (by positivity)
    _ = _ := by rw [← pow_mul]

end GradedVacuumBound
end
end GraphMatrices
