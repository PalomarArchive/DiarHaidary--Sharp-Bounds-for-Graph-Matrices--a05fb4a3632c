import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fixed-shape dense sign graph-matrix classification

For every fixed finite simple graph with two ordered, possibly overlapping or
empty boundaries, the positive-p size of its globally injective graph matrix is
Theta(n^((h+i0-s)/2) * log(2n)^(b/2)), for every fixed real p > 0.
Here s is the minimum vertex-separator size, i0 counts isolated interior roles,
and b is the maximum number of attached boundary-free components after deleting
a minimum separator. Every definition below has its literal mathematical value.

The sign law has one independent fair bit per unordered distinct label pair.
All edges read the same symmetric array; the diagonal is zero. Boundary tuples
are represented by all functions, with noninjective tuples giving zero rows or
columns. Deleting those zero rows and columns preserves the Euclidean operator
norm exactly, as proved in the accompanying substantive development.

This Challenge imports only pinned Mathlib and its dependency closure. Its three
final theorem stubs are intentional; Solution imports the complete proofs. No
definition holes or analytic hypotheses are part of the advertised statement.
The result is the fixed-p classification, not a uniform growing-shape theorem,
sharp leading constant, or a limited-independence lower bound.
-/

namespace GraphMatrices
noncomputable section
open scoped BigOperators

/-- A probability distribution on a finite type, given by its actual masses. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  weight_nonneg : ∀ x, 0 ≤ weight x
  sum_weight : ∑ x, weight x = 1

namespace FiniteLaw
/-- Expectation is the finite weighted sum. -/
def expect {α : Type*} [Fintype α] (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

/-- Joint mass is the product of the individual coordinate masses. -/
def independentProduct.{u_1, u_3} {α : Type u_1} {ι : Type u_3} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  weight_nonneg x := Finset.prod_nonneg fun i _hi => (μ i).weight_nonneg (x i)
  sum_weight := by
    rw [← Fintype.prod_sum]
    simp only [(μ _).sum_weight, Finset.prod_const_one]
end FiniteLaw

/-- Both Boolean outcomes have mass one half. -/
def fairBitLaw : FiniteLaw Bool where
  weight _ := 1 / 2
  weight_nonneg _ := by norm_num
  sum_weight := by norm_num

/-- Independent fair bits on every coordinate of the supplied finite type. -/
def independentSignLaw {E : Type*} [Fintype E] [DecidableEq E] : FiniteLaw (E → Bool) :=
  FiniteLaw.independentProduct (fun _ => fairBitLaw)

namespace Walsh
/-- The two signs are +1 and -1. -/
def sign (b : Bool) : ℝ := if b then 1 else -1
end Walsh

/-- Symmetric signs with a zero diagonal; diagonal bits are ignored. -/
def signInput {n : ℕ} (σ : Sym2 (Fin n) → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i = j then 0 else Walsh.sign (σ s(i, j)))

theorem signInput_symmetric {n : ℕ} (σ : Sym2 (Fin n) → Bool) :
    ∀ i j, signInput σ i j = signInput σ j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [signInput, Matrix.of_apply, if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

/-- The weight of one unordered abstract edge at a given role assignment. -/
def edgeWeight (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (φ : α → Fin n) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun a b => W (φ a) (φ b), fun a b => hW (φ a) (φ b)⟩

/-- Sum once over each globally injective embedding extending both boundaries. -/
def graphMatrix (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i) :
    Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ := by
  classical
  exact fun row col => ∑ φ : α → Fin n,
    if Function.Injective φ ∧ (∀ i, φ (left i) = row i) ∧ (∀ j, φ (right j) = col j)
    then ∏ e ∈ G.edgeFinset, edgeWeight W hW φ e else 0

/-- The graph matrix evaluated at the symmetric sign input. -/
def signGraphMatrix {n r s : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (σ : Sym2 (Fin n) → Bool) : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  graphMatrix G left right (signInput σ) (signInput_symmetric σ)

namespace OffDiagonalModel
/-- Exactly one random coordinate per unordered pair of distinct labels. -/
abbrev EdgeCoordinate (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Extend to all pairs using arbitrary fixed, unused diagonal bits. -/
def extendSigns (σ : EdgeCoordinate n → Bool) : Sym2 (Fin n) → Bool :=
  fun e => if he : e.IsDiag then false else σ ⟨e, he⟩

/-- The actual sign graph matrix, depending only on off-diagonal coordinates. -/
def offDiagonalGraphMatrix {n r s : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (σ : EdgeCoordinate n → Bool) : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  signGraphMatrix G left right (extendSigns σ)
end OffDiagonalModel

/-- The actual linear operator between Euclidean coordinate spaces. -/
def euclideanOperator {m : Type u_1} {n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

/-- Euclidean operator norm, not an entrywise matrix norm. -/
def spectralNorm {m : Type u_1} {n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ := ‖euclideanOperator A‖

/-- The graph induced on roles outside the deleted vertex set. -/
abbrev outsideGraph (G : SimpleGraph α) (S : Finset α) := G.induce {x | x ∉ S}

/-- No surviving boundary vertices are connected, including by a zero-length path. -/
def Separates (G : SimpleGraph α) (U V S : Finset α) : Prop :=
  ∀ (u v : {x : α // x ∉ S}), u.val ∈ U → v.val ∈ V →
    ¬ (outsideGraph G S).Reachable u v

theorem separates_univ (G : SimpleGraph α) (U V : Finset α) :
    Separates G U V Finset.univ := by
  intro u
  exact False.elim (u.property (Finset.mem_univ _))

theorem exists_separator_card (G : SimpleGraph α) (U V : Finset α) :
    ∃ k : ℕ, ∃ S : Finset α, Separates G U V S ∧ S.card = k :=
  ⟨Fintype.card α, Finset.univ, separates_univ G U V, Finset.card_univ⟩

/-- The least size of a separator, with boundary vertices permitted in it. -/
def minimumSeparatorSize (G : SimpleGraph α) (U V : Finset α) : ℕ := by
  classical
  exact Nat.find (exists_separator_card G U V)

/-- A genuine separator of the least possible cardinality. -/
def IsMinimumSeparator (G : SimpleGraph α) (U V S : Finset α) : Prop :=
  Separates G U V S ∧ S.card = minimumSeparatorSize G U V

/-- All minimum separators; the maximum below is over this entire family. -/
def minimumSeparators (G : SimpleGraph α) (U V : Finset α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (IsMinimumSeparator G U V)

/-- A connected component after deletion that misses both boundary sets. -/
def IsFloating (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  ∀ x ∈ C.supp, x.val ∉ U ∧ x.val ∉ V

/-- An original edge joins this deleted-graph component to the separator. -/
def IsAttached (G : SimpleGraph α) (S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.val z

/-- Boundary-free after deletion and actually attached to the separator. -/
def IsAttachedFloating (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  IsFloating G U V S C ∧ IsAttached G S C

/-- Count actual attached floating connected components, not vertices or labels. -/
def attachedFloatingCount (G : SimpleGraph α) (U V S : Finset α) : ℕ :=
  Nat.card {C : (outsideGraph G S).ConnectedComponent // IsAttachedFloating G U V S C}

/-- Maximum of that count over all minimum separators. -/
def maximumAttachedFloatingCount (G : SimpleGraph α) (U V : Finset α) : ℕ :=
  (minimumSeparators G U V).sup (attachedFloatingCount G U V)

/-- Isolated roles lying outside both boundaries. -/
def isolatedInteriors (G : SimpleGraph α) (U V : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => x ∉ U ∧ x ∉ V ∧ ∀ y, ¬ G.Adj x y)

/-- Number of isolated interior roles. -/
def isolatedInteriorCount (G : SimpleGraph α) (U V : Finset α) : ℕ :=
  (isolatedInteriors G U V).card

/- These explicit numeral witnesses preserve the names assigned in the separate
source modules, so the independent Challenge has identical exported definitions. -/
theorem polynomialExponent._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

section
attribute [local instance] polynomialExponent._proof_1

/-- Polynomial exponent (number of roles + isolated interiors - separator size)/2. -/
def polynomialExponent (G : SimpleGraph α) (U V : Finset α) : ℝ :=
  ((Fintype.card α : ℝ) + isolatedInteriorCount G U V - minimumSeparatorSize G U V) / 2

/-- Logarithmic exponent: half the maximum attached floating component count. -/
def logarithmicExponent (G : SimpleGraph α) (U V : Finset α) : ℝ :=
  (maximumAttachedFloatingCount G U V : ℝ) / 2

end

namespace Classification
/-- Fixed finite simple shape with two ordered, possibly overlapping boundaries. -/
structure Shape where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  leftSize : ℕ
  rightSize : ℕ
  left : Fin leftSize ↪ Fin vertexCount
  right : Fin rightSize ↪ Fin vertexCount

/-- Underlying set of the ordered row boundary. -/
def Shape.leftVertices (H : Shape) : Finset (Fin H.vertexCount) := Finset.univ.image H.left
/-- Underlying set of the ordered column boundary. -/
def Shape.rightVertices (H : Shape) : Finset (Fin H.vertexCount) := Finset.univ.image H.right
/-- Polynomial exponent of this shape. -/
def Shape.f (H : Shape) : ℝ := polynomialExponent H.graph H.leftVertices H.rightVertices
/-- Logarithmic exponent of this shape. -/
def Shape.g (H : Shape) : ℝ := logarithmicExponent H.graph H.leftVertices H.rightVertices
theorem Shape.rate._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

section
attribute [local instance] Shape.rate._proof_1

/-- The exact polynomial-times-logarithm scale, using real powers. -/
def Shape.rate (H : Shape) (n : ℕ) : ℝ :=
  (n : ℝ) ^ H.f * (Real.log (2 * (n : ℝ))) ^ H.g

end

/-- Operator norm of the actual globally injective matrix. -/
def Shape.randomNorm (H : Shape) (n : ℕ) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : ℝ :=
  spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix H.graph H.left H.right σ)
/-- Literal finite expectation under fully independent signs. -/
def Shape.expectedNorm (H : Shape) (n : ℕ) : ℝ := independentSignLaw.expect (H.randomNorm n)
/-- Positive-p size: the p-th root of the p-th moment. -/
def Shape.normMoment (H : Shape) (p : ℝ) (n : ℕ) : ℝ :=
  (independentSignLaw.expect (fun σ => (H.randomNorm n σ) ^ p)) ^ (1 / p)

/-- Every shape and every fixed positive real p have two-sided eventual bounds. -/
def FullClassificationStatement : Prop :=
  ∀ (H : Shape) (p : ℝ), 0 < p → ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * H.rate n ≤ H.normMoment p n ∧ H.normMoment p n ≤ C * H.rate n

/-- The same classification specialized to expected operator norm. -/
def ExpectedClassificationStatement : Prop :=
  ∀ H : Shape, ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * H.rate n ≤ H.expectedNorm n ∧ H.expectedNorm n ≤ C * H.rate n

/-- Main fixed-p classification for every finite simple dense sign graph matrix. -/
theorem full_dense_sign_classification : FullClassificationStatement := by sorry

/-- Expected norm has the same explicit polynomial and logarithmic exponents. -/
theorem expected_dense_sign_classification : ExpectedClassificationStatement := by sorry

/-- The logarithmic exponent is always a nonnegative half-integer. -/
theorem classification_logarithmic_exponent (H : Shape) : ∃ b : ℕ, H.g = (b : ℝ) / 2 := by sorry

end Classification
end
end GraphMatrices
