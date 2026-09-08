import GraphMatrices.BoundaryCreation

/-! The side-creation bound in the actual Euclidean matrix norm. -/

namespace GraphMatrices.BoundaryCreation

set_option maxHeartbeats 1000000

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open OccupationCreation
open OccupationCreation.Colored

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def pairEnabled (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (φ ψ : C → Fin n) (source : Index incident S n) : Prop :=
  boundaryLabels S φ = source.1 ∧ boundaryLabels U φ = boundaryLabels U ψ ∧
    Disjoint (edges incident φ) source.2 ∧
    edges incident ψ ⊆ source.2 ∪ edges incident φ

theorem atom_gram_column_sum (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (φ ψ : C → Fin n) (source : Index incident S n) :
    (∑ target, |((atom incident S U ψ).transpose * atom incident S U φ) target source|) =
      if pairEnabled incident S U φ ψ source then 1 else 0 := by
  classical
  have hpoint (target : Index incident S n) :
      |((atom incident S U ψ).transpose * atom incident S U φ) target source| =
        if pairEnabled incident S U φ ψ source then
          if target = (boundaryLabels S ψ, (source.2 ∪ edges incident φ) \ edges incident ψ)
          then 1 else 0
        else 0 := by
    rw [atom_gram_apply]
    simp only [pairEnabled, Prod.ext_iff]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hpoint]
  by_cases h : pairEnabled incident S U φ ψ source <;> simp [h]

private theorem card_subtype_eq_sum_indicator {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (Fintype.card {x // P x} : ℝ) = ∑ x : α, if P x then 1 else 0 := by
  simp [Fintype.card_subtype]

theorem active_card_eq_sum (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (source : Index incident S n) :
    (Fintype.card (ActivePairs incident S U source.1 source.2) : ℝ) =
      ∑ φ : C → Fin n, ∑ ψ : C → Fin n,
        if φ ≠ ψ ∧ pairEnabled incident S U φ ψ source then 1 else 0 := by
  rw [card_subtype_eq_sum_indicator]
  simp only [Fintype.sum_prod_type, pairEnabled]
  apply Finset.sum_congr rfl
  intro φ _
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases h : φ ≠ ψ ∧ pairEnabled incident S U φ ψ source
  · simp only [pairEnabled] at h
    simp only [h, if_true]
  · simp only [pairEnabled] at h
    simp only [h, if_false]

/-- Exact finite Gram mass is controlled by the diagonal embeddings and the
previously counted distinct pairs. -/
theorem creator_gram_column_sum_le (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (source : Index incident S n) :
    (∑ target, |((creator incident S U n).transpose * creator incident S U n) target source|) ≤
      (n ^ (Fintype.card C - S.card) : ℕ) +
        Fintype.card (ActivePairs incident S U source.1 source.2) := by
  classical
  rw [creator_gram_eq_sum_pairs]
  simp only [Matrix.sum_apply]
  calc
    _ ≤ ∑ target, ∑ φ : C → Fin n, ∑ ψ : C → Fin n,
        |((atom incident S U ψ).transpose * atom incident S U φ) target source| := by
      apply Finset.sum_le_sum
      intro target _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun φ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ φ : C → Fin n, ∑ ψ : C → Fin n,
        if pairEnabled incident S U φ ψ source then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro φ _
      rw [Finset.sum_comm]
      simp_rw [atom_gram_column_sum]
    _ ≤ ∑ φ : C → Fin n, ∑ ψ : C → Fin n,
        ((if ψ = φ ∧ boundaryLabels S φ = source.1 then (1 : ℝ) else 0) +
          (if φ ≠ ψ ∧ pairEnabled incident S U φ ψ source then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro φ _
      apply Finset.sum_le_sum
      intro ψ _
      by_cases heq : φ = ψ
      · subst ψ
        by_cases ha : boundaryLabels S φ = source.1 <;>
          simp [pairEnabled, ha]
        split_ifs <;> norm_num
      · simp [heq, Ne.symm heq]
    _ = (n ^ (Fintype.card C - S.card) : ℕ) +
        Fintype.card (ActivePairs incident S U source.1 source.2) := by
      simp only [Finset.sum_add_distrib]
      rw [← active_card_eq_sum]
      congr 1
      rw [← card_assignmentsAt S source.1, card_subtype_eq_sum_indicator]
      apply Finset.sum_congr rfl
      intro φ _
      by_cases ha : boundaryLabels S φ = source.1 <;> simp [ha]

/-- Input grade restriction; the full output space is retained. -/
def boundedCreator (incident : D → Finset C) (S U : Finset C) (n K : ℕ) :
    Matrix (Index incident U n) {source : Index incident S n // source.2.card ≤ K} ℝ :=
  (creator incident S U n).submatrix id Subtype.val

theorem boundedCreator_gram_apply (incident : D → Finset C) (S U : Finset C) (n K : ℕ)
    (target source : {source : Index incident S n // source.2.card ≤ K}) :
    ((boundedCreator incident S U n K).transpose * boundedCreator incident S U n K) target source =
      ((creator incident S U n).transpose * creator incident S U n) target.val source.val := by
  simp only [boundedCreator, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]

private theorem sum_subtype_le {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : {x // p x}, f x.val) ≤ ∑ x, f x := by
  calc
    _ ≤ (∑ x : {x // p x}, f x.val) + ∑ x : {x // ¬p x}, f x.val :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)
    _ = _ := Fintype.sum_subtype_add_sum_subtype p f

theorem boundedCreator_gram_column_sum_le (incident : D → Finset C) (S U : Finset C) (n K : ℕ)
    (source : {source : Index incident S n // source.2.card ≤ K}) :
    (∑ target, |((boundedCreator incident S U n K).transpose *
      boundedCreator incident S U n K) target source|) ≤
      (n ^ (Fintype.card C - S.card) : ℕ) +
        Fintype.card (ActivePairs incident S U source.val.1 source.val.2) := by
  simp_rw [boundedCreator_gram_apply]
  apply le_trans ?_ (creator_gram_column_sum_le incident S U source.val)
  exact sum_subtype_le (fun target : Index incident S n => target.2.card ≤ K)
    (fun target => |((creator incident S U n).transpose * creator incident S U n) target source.val|)
    (fun _ => abs_nonneg _)

private theorem spectralNorm_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (A.transpose * A) = spectralNorm A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
    simpa only [spectralNorm_eq_l2Operator, Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self A

/-- The side pure-creation estimate, derived from literal finite matrix Gram
coefficients, injective pair codes, and the Euclidean Schur bound. -/
theorem boundedCreator_norm_sq_le (G : SimpleGraph C) (incident : D → Finset C)
    (S U : Finset C) (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (hedges : ∀ x y, G.Adj x y → ∃ d, x ∈ incident d ∧ y ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (n K : ℕ) :
    spectralNorm (boundedCreator incident S U n K) ^ 2 ≤
      (n ^ (Fintype.card C - S.card) +
        (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
          (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ) := by
  classical
  let B : ℝ := (n ^ (Fintype.card C - S.card) +
    (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
      (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ)
  let A := boundedCreator incident S U n K
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hcols : ∀ source, ∑ target, |(A.transpose * A) target source| ≤ B := by
    intro source
    apply (boundedCreator_gram_column_sum_le incident S U n K source).trans
    have hcount := card_activePairs_le_grade G incident S U hmin hnf hedges hdegree
      source.val.1 source.val.2
    have hgrade : 1 + 2 * source.val.2.card ≤ 1 + 2 * K := by
      have h := source.property
      omega
    have hpow := Nat.pow_le_pow_left hgrade (Fintype.card C + 1)
    have hcount' := hcount.trans (Nat.mul_le_mul_left
      ((Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1)) hpow)
    dsimp [B]
    exact_mod_cast Nat.add_le_add_left hcount' (n ^ (Fintype.card C - S.card))
  have hrows : ∀ target, ∑ source, |(A.transpose * A) target source| ≤ B := by
    intro target
    have hsym : (A.transpose * A).transpose = A.transpose * A := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = ∑ source, |(A.transpose * A) source target| := by
        apply Finset.sum_congr rfl
        intro source _
        exact congrArg abs (congrArg (fun M => M source target) hsym)
      _ ≤ B := hcols target
  have hschur := spectralNorm_schur (A.transpose * A) hB hB hrows hcols
  rw [spectralNorm_gram, Real.sqrt_mul_self hB] at hschur
  exact hschur

/-- The bound specialized to the actual unordered-edge incidence of a finite
simple graph. There is no abstract incidence representation left to supply. -/
theorem graphCreator_norm_sq_le (G : SimpleGraph C) (S U : Finset C)
    (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U) (n K : ℕ) :
    spectralNorm (boundedCreator (graphIncident G) S U n K) ^ 2 ≤
      (n ^ (Fintype.card C - S.card) +
        (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
          (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ) :=
  boundedCreator_norm_sq_le G (graphIncident G) S U hmin hnf
    (graphIncident_represents G) (graphIncident_degree G) n K

/-- Report 97's side estimate for the literal side induced by any minimum
separator of the original graph, including common boundary roles. -/
theorem minimumSideCreator_norm_sq_le (G : SimpleGraph C) (U V S : Finset C)
    (hS : IsMinimumSeparator G U V S) (n K : ℕ) :
    spectralNorm (boundedCreator (graphIncident (sideGraph G U S))
      (sideBoundary G U S S) (sideBoundary G U S U) n K) ^ 2 ≤
      (n ^ (sideInterior G U S).card +
        (sideInterior G U S).card * n ^ ((sideInterior G U S).card - 1) *
          (1 + 2 * K) ^ ((sideVertices G U S).card + 1) : ℕ) := by
  have h := graphCreator_norm_sq_le (sideGraph G U S) (sideBoundary G U S S)
    (sideBoundary G U S U) (sideGraph_minimum_separator hS).symm
    (sideGraph_no_floating G U S) n K
  have hcardV : Fintype.card {x : C // x ∈ sideVertices G U S} = (sideVertices G U S).card :=
    Fintype.card_of_finset' (sideVertices G U S) (fun _ => Iff.rfl)
  have hcardS : (sideBoundary G U S S).card = S.card :=
    card_restrictBoundary Finset.subset_union_left
  have hell := sideGraph_interior_card G U S
  rw [hcardV, hcardS] at hell
  have hcardV' : Fintype.card (↥({x : C | x ∈ sideVertices G U S} : Set C)) =
      (sideVertices G U S).card :=
    Fintype.card_of_finset' (sideVertices G U S) (fun _ => Iff.rfl)
  rw [hcardV', hcardS, hell] at h
  exact h

end
end GraphMatrices.BoundaryCreation
