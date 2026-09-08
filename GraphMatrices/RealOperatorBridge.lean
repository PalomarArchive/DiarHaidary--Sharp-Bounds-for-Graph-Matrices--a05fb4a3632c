import GraphMatrices.OperatorCertificates
import GraphMatrices.SpectralNorm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Real matrices and the sharp complex operator inequality

The coefficient embedding into complex matrices preserves the genuine Euclidean
operator norm.  The proof first transports real symmetric diagonalizations and
then applies the C*-identity to the Gram matrix.  This is a finite-dimensional
argument; no general Hilbert-space complexification is assumed.
-/

namespace GraphMatrices.RealOperatorBridge

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- Entrywise inclusion of a real matrix into the complex numbers. -/
def complexify (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofReal

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp] theorem complexify_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    complexify A i j = (A i j : ℂ) := rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp] theorem complexify_zero : complexify (0 : Matrix m n ℝ) = 0 := by
  ext i j
  simp [complexify]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp] theorem complexify_add (A B : Matrix m n ℝ) :
    complexify (A + B) = complexify A + complexify B := by
  ext i j
  simp [complexify]

@[simp] theorem complexify_one : complexify (1 : Matrix n n ℝ) = 1 :=
  (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ).map_one

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
@[simp] theorem complexify_mul (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  ext i j
  simp [complexify, Matrix.mul_apply]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Real transpose becomes complex adjoint, with no reality premise left over. -/
@[simp] theorem complexify_transpose (A : Matrix m n ℝ) :
    complexify A.transpose = (complexify A).conjTranspose := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem complexify_star (A : Matrix n n ℝ) :
    complexify (star A) = star (complexify A) := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using complexify_transpose A

omit [Fintype n] in
@[simp] theorem complexify_diagonal (d : n → ℝ) :
    complexify (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
  exact Matrix.diagonal_map Complex.ofReal_zero

/-- The inclusion as a star-preserving multiplicative map. -/
def complexifyStarMonoidHom : Matrix n n ℝ →⋆* Matrix n n ℂ where
  toFun := complexify
  map_one' := complexify_one
  map_mul' := complexify_mul
  map_star' := complexify_star

/-- A real orthogonal matrix becomes a complex unitary matrix. -/
def complexifyUnitary (U : unitary (Matrix n n ℝ)) : unitary (Matrix n n ℂ) :=
  Unitary.map complexifyStarMonoidHom U

@[simp] theorem coe_complexifyUnitary (U : unitary (Matrix n n ℝ)) :
    (complexifyUnitary U : Matrix n n ℂ) = complexify (U : Matrix n n ℝ) := rfl

theorem complexify_norm_of_hermitian (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    ‖complexify A‖ = ‖A‖ := by
  let U := hA.eigenvectorUnitary
  have hdiag : A = (U : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues * star (U : Matrix n n ℝ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.comp_def, id_eq] using hA.spectral_theorem
  rw [hdiag, complexify_mul, complexify_mul, complexify_star, complexify_diagonal]
  change ‖(complexifyUnitary U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star (complexifyUnitary U : Matrix n n ℂ)‖ =
    ‖(U : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues * star (U : Matrix n n ℝ)‖
  simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg hA.eigenvalues)).2
    intro i
    rw [Complex.norm_real]
    exact norm_le_pi_norm hA.eigenvalues i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => (hA.eigenvalues i : ℂ)))).2
    intro i
    rw [← Complex.norm_real]
    exact norm_le_pi_norm (fun i => (hA.eigenvalues i : ℂ)) i

omit [DecidableEq m] in
/-- Complexification preserves the L2 operator norm even for rectangular matrices. -/
theorem complexify_norm (A : Matrix m n ℝ) : ‖complexify A‖ = ‖A‖ := by
  have hg : (A.transpose * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_self A
  have hh := complexify_norm_of_hermitian (A.transpose * A) hg
  rw [complexify_mul, complexify_transpose,
    Matrix.l2_opNorm_conjTranspose_mul_self] at hh
  have hr : ‖A.transpose * A‖ = ‖A‖ * ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hr] at hh
  nlinarith [norm_nonneg (complexify A), norm_nonneg A]

omit [DecidableEq m] in
/-- Explicit bridge to the graph project's chosen spectral norm. -/
theorem complexify_norm_eq_spectralNorm (A : Matrix m n ℝ) :
    ‖complexify A‖ = GraphMatrices.spectralNorm A := by
  rw [GraphMatrices.spectralNorm_eq_l2Operator]
  exact complexify_norm A

open OperatorCertificates

/-- The real formulation of adjacent range orthogonality. -/
def AdjacentTransposeZero : List (Matrix n n ℝ) → Prop
  | [] => True
  | [_] => True
  | A :: B :: l => A.transpose * B = 0 ∧ AdjacentTransposeZero (B :: l)

theorem adjacentTransposeZero_iff (l : List (Matrix n n ℝ)) :
    AdjacentTransposeZero l ↔ AdjacentOrthogonal l := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    cases l with
    | nil => rfl
    | cons B l =>
      simp only [AdjacentTransposeZero, AdjacentOrthogonal, ih,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem complexify_preserves_adjacency (l : List (Matrix n n ℝ)) :
    AdjacentOrthogonal l → AdjacentOrthogonal (l.map complexify) := by
  induction l with
  | nil => intro _; trivial
  | cons A l ih =>
    intro h
    cases l with
    | nil => trivial
    | cons B l =>
      constructor
      · simpa only [complexify_mul, complexify_star, complexify_zero] using congrArg complexify h.1
      · exact ih h.2

theorem complexify_symmetricProduct (l : List (Matrix n n ℝ)) :
    complexify (symmetricProduct l) = symmetricProduct (l.map complexify) := by
  induction l with
  | nil => exact complexify_one
  | cons A l ih =>
    change complexify ((A + star A) * symmetricProduct l) =
      (complexify A + star (complexify A)) * symmetricProduct (l.map complexify)
    rw [complexify_mul, complexify_add, complexify_star, ih]

/-- The complex finite-matrix consequence of the C*-algebra theorem, including
the empty matrix index type. -/
theorem norm_complex_matrix_chain_sharp (A : Matrix n n ℂ) (l : List (Matrix n n ℂ))
    (h : AdjacentOrthogonal (A :: l)) :
    ‖symmetricProduct (A :: l)‖ ≤ sharpConstant (l.length + 1) * ((A :: l).map norm).prod := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    let : IsEmpty n := hn
    have hA : A = 0 := Subsingleton.elim _ _
    subst A
    simp [symmetricProduct]
  | inr hn =>
    let : Nonempty n := hn
    let : PartialOrder (Matrix n n ℂ) := CStarAlgebra.spectralOrder (Matrix n n ℂ)
    let : StarOrderedRing (Matrix n n ℂ) := CStarAlgebra.spectralOrderedRing (Matrix n n ℂ)
    exact norm_operator_chain_sharp A l h

/-- The universal sharp inequality for literal real finite matrices, with every
norm explicitly the project's Euclidean spectral norm. -/
theorem real_matrix_chain_sharp (A : Matrix n n ℝ) (l : List (Matrix n n ℝ))
    (h : AdjacentTransposeZero (A :: l)) :
    GraphMatrices.spectralNorm (((A :: l).map fun B => B + B.transpose).prod) ≤
      sharpConstant (l.length + 1) * ((A :: l).map GraphMatrices.spectralNorm).prod := by
  have ha := (adjacentTransposeZero_iff (A :: l)).mp h
  have hc := complexify_preserves_adjacency (A :: l) ha
  have hs := norm_complex_matrix_chain_sharp (complexify A) (l.map complexify) hc
  have heq : symmetricProduct (A :: l) = ((A :: l).map fun B => B + B.transpose).prod := by
    simp only [symmetricProduct, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← heq, ← complexify_norm_eq_spectralNorm, complexify_symmetricProduct]
  simpa only [List.map_cons, List.length_map, List.map_map, Function.comp_def,
    complexify_norm_eq_spectralNorm] using hs

end

end GraphMatrices.RealOperatorBridge

#print axioms GraphMatrices.RealOperatorBridge.complexify_norm
#print axioms GraphMatrices.RealOperatorBridge.real_matrix_chain_sharp
