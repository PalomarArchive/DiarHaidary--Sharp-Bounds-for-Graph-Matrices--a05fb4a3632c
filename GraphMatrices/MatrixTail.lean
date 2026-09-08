/-
Ported on 2026-09-06 from F:/Lean2/SparseFockFormal/MatrixTail.lean.
Original source SHA256: C453C9C177CABFE4202BD51CE9844C8DE03DA0E81FA0EF849DD9D400610C416E
Reused from the user's prior SparseFock formalization. Namespace and imports
are adapted to this project; proof bodies are retained. These are generic
finite-law/moment tools, not a verification of a graph-matrix application.
-/

import GraphMatrices.FiniteProbability
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace GraphMatrices

namespace MatrixTail

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The L2 operator norm of a real symmetric matrix is the sup norm of its
real eigenvalue list.  This is an exact consequence of unitary
diagonalization and invariance of the C-star norm under unitary factors. -/
theorem opNorm_eq_piNorm_eigenvalues (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  calc
    ‖A‖ = ‖Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
        hA.eigenvectorUnitary
        (Matrix.diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : ι → ℝ))‖ :=
      congrArg norm hA.spectral_theorem
    _ = ‖hA.eigenvalues‖ := by
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
        Matrix.l2_opNorm_diagonal]
      rfl

/-- Trace of an arbitrary natural power of a real symmetric matrix, written
as the literal finite sum of the corresponding eigenvalue powers. -/
theorem trace_pow_eq_sum_eigenvalues (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  calc
    (A ^ k).trace =
        ((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
          hA.eigenvectorUnitary
          (Matrix.diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : ι → ℝ))) ^ k).trace :=
      congrArg (fun M : Matrix ι ι ℝ => (M ^ k).trace) hA.spectral_theorem
    _ = (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
          hA.eigenvectorUnitary
          (Matrix.diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : ι → ℝ) ^ k)).trace := by
      rw [map_pow]
    _ = (star (↑hA.eigenvectorUnitary : Matrix ι ι ℝ) *
          ((↑hA.eigenvectorUnitary : Matrix ι ι ℝ) *
            (Matrix.diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : ι → ℝ) ^ k))).trace := by
          rw [Unitary.conjStarAlgAut_apply]
          exact Matrix.trace_mul_comm _ _
    _ = (Matrix.diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : ι → ℝ) ^ k).trace := by
          rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    _ = ∑ i, hA.eigenvalues i ^ k := by
          rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
          rfl

/-- Every even power of a real symmetric matrix has nonnegative trace. -/
theorem trace_even_pow_nonneg (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (q : ℕ) :
    0 ≤ (A ^ (2 * q)).trace := by
  rw [trace_pow_eq_sum_eigenvalues A hA]
  exact Finset.sum_nonneg fun i _hi => (even_two_mul q).pow_nonneg (hA.eigenvalues i)

/-- For a nonempty finite index type, the even power of the L2 operator norm
is bounded by the trace of the corresponding even matrix power. -/
theorem opNorm_even_pow_le_trace_of_nonempty [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (q : ℕ) :
    ‖A‖ ^ (2 * q) ≤ (A ^ (2 * q)).trace := by
  rw [opNorm_eq_piNorm_eigenvalues A hA,
    trace_pow_eq_sum_eigenvalues A hA]
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm hA.eigenvalues).1
  rw [← hi]
  calc
    ‖hA.eigenvalues i‖ ^ (2 * q) = hA.eigenvalues i ^ (2 * q) := by
      rw [Real.norm_eq_abs, ← abs_pow]
      exact abs_of_nonneg ((even_two_mul q).pow_nonneg (hA.eigenvalues i))
    _ ≤ ∑ j, hA.eigenvalues j ^ (2 * q) := by
      exact Finset.single_le_sum
        (fun j _hj => (even_two_mul q).pow_nonneg (hA.eigenvalues j))
        (Finset.mem_univ i)

set_option linter.style.haveILetI false in
/-- The operator-norm/trace bridge also covers the empty matrix index type;
there both sides are definitionally zero. -/
theorem opNorm_even_pow_le_trace (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (q : ℕ) (hq : 0 < q) :
    ‖A‖ ^ (2 * q) ≤ (A ^ (2 * q)).trace := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      haveI : IsEmpty ι := hι
      have hzero : A = 0 := Subsingleton.elim _ _
      subst A
      simp [Nat.ne_of_gt hq]
  | inr hι =>
      haveI : Nonempty ι := hι
      exact opNorm_even_pow_le_trace_of_nonempty A hA q

/-- Finite matrix Markov inequality in the precise form used by the moment
method.  The sample space is literal and finite, and symmetry is assumed
pointwise only to invoke the proved operator-norm/trace inequality above. -/
theorem matrix_markov_tail {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix ι ι ℝ)
    (hA : ∀ ω, (A ω).IsHermitian) (q : ℕ) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    μ.prob {ω | ε ≤ ‖A ω‖} ≤
      μ.expect (fun ω => ((A ω) ^ (2 * q)).trace) / ε ^ (2 * q) := by
  have hpow_ne : 2 * q ≠ 0 := Nat.mul_ne_zero (by norm_num) (Nat.ne_of_gt hq)
  have hevent : {ω | ε ≤ ‖A ω‖} = {ω | ε ^ (2 * q) ≤ ‖A ω‖ ^ (2 * q)} := by
    ext ω
    exact (pow_le_pow_iff_left₀ hε.le (norm_nonneg _) hpow_ne).symm
  rw [hevent]
  calc
    μ.prob {ω | ε ^ (2 * q) ≤ ‖A ω‖ ^ (2 * q)} ≤
        μ.expect (fun ω => ‖A ω‖ ^ (2 * q)) / ε ^ (2 * q) := by
      exact μ.markov
        (fun ω => pow_nonneg (norm_nonneg (A ω)) (2 * q))
        (pow_pos hε (2 * q))
    _ ≤ μ.expect (fun ω => ((A ω) ^ (2 * q)).trace) / ε ^ (2 * q) := by
      exact div_le_div_of_nonneg_right
        (μ.expect_mono (fun ω => opNorm_even_pow_le_trace (A ω) (hA ω) q hq))
        (pow_nonneg hε.le (2 * q))


end

end MatrixTail

end GraphMatrices

#print axioms GraphMatrices.MatrixTail.matrix_markov_tail
