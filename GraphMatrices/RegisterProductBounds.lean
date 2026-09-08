import GraphMatrices.CriticalOccupationDegree

/-! Euclidean block-register bounds, including literal finite occupation masks. -/
namespace GraphMatrices.RegisterProductBounds
noncomputable section
open CriticalFactorization GraphCriticalPatterns OccupationCreation
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
variable {S A B : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The direct sum of rectangular matrices over a finite register. -/
def blockDiagonal (T : S → Matrix A B ℝ) : Matrix (S × A) (S × B) ℝ :=
  fun target source => if target.1=source.1 then T source.1 target.2 source.2 else 0

def fiber (x : EuclideanSpace ℝ (S × B)) (s : S) : EuclideanSpace ℝ B :=
  WithLp.toLp 2 (fun b => x (s,b))

@[simp] theorem fiber_apply (x : EuclideanSpace ℝ (S × B)) (s : S) (b : B) :
    fiber x s b=x (s,b) := rfl

theorem blockDiagonal_apply (T : S → Matrix A B ℝ)
    (x : EuclideanSpace ℝ (S × B)) (s : S) (a : A) :
    euclideanOperator (blockDiagonal T) x (s,a)=euclideanOperator (T s) (fiber x s) a := by
  simp only [euclideanOperator_apply,blockDiagonal,Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,fiber_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single s]
  · exact if_pos rfl
  · intro t _ ht
    exact if_neg (Ne.symm ht)
  · intro h
    exact False.elim (h (Finset.mem_univ s))

/-- The norm of a finite direct sum is at most a uniform bound on its blocks.
The proof uses the actual Euclidean norm, including when the register is empty. -/
theorem blockDiagonal_norm_le (T : S → Matrix A B ℝ) {R : ℝ}
    (hR : 0≤R) (hT : ∀s,spectralNorm (T s)≤R) :
    spectralNorm (blockDiagonal T)≤R := by
  apply (euclideanOperator (blockDiagonal T)).opNorm_le_bound hR
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg x))).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type,blockDiagonal_apply,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have hs : ‖euclideanOperator (T s) (fiber x s)‖ ≤ R*‖fiber x s‖ :=
    (euclideanOperator_le (T s) (fiber x s)).trans
      (mul_le_mul_of_nonneg_right (hT s) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mpr hs
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hsq
  simpa only [fiber_apply,Finset.mul_sum] using hsq

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem registerMiddle_eq_blockDiagonal (T : S → Matrix (State E) (State E) ℝ) :
    registerMiddle T=blockDiagonal T := by
  ext target source
  exact registerMiddle_entry T target source

theorem registerMiddle_norm_le (T : S → Matrix (State E) (State E) ℝ) {R : ℝ}
    (hR : 0≤R) (hT : ∀s,spectralNorm (T s)≤R) : spectralNorm (registerMiddle T)≤R := by
  rw [registerMiddle_eq_blockDiagonal]
  exact blockDiagonal_norm_le T hR hT

/-- Occupation cutoffs act independently within each separator-register block. -/
theorem registerMiddle_mask_norm_le (T : S → Matrix (State E) (State E) ℝ)
    (Kout Kin : ℕ) {R : ℝ} (hR : 0≤R)
    (hT : ∀s,spectralNorm (maskMatrix (T s) (fun x => x.card≤Kout) (fun x => x.card≤Kin))≤R) :
    spectralNorm (maskMatrix (registerMiddle T)
      (fun x => x.2.card≤Kout) (fun x => x.2.card≤Kin))≤R := by
  rw [mask_registerMiddle]
  exact registerMiddle_norm_le _ hR hT

end
end GraphMatrices.RegisterProductBounds
