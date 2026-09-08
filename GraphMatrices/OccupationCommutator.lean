import GraphMatrices.OccupationCreation
import GraphMatrices.SchurBound

/-!
# Exact finite occupation commutator

This file proves the cancellation step underlying the connected-component
creation estimate. The embedding family is arbitrary: no injectivity or
asymptotic estimate is hidden in the matrix definitions.
-/

namespace GraphMatrices.OccupationCreation

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- One ordered embedding pair's contribution to the creation commutator. -/
def pairCommutator (A B : Finset E) : Matrix (State E) (State E) ℝ :=
  annihilationAtom A * creationAtom B - creationAtom B * annihilationAtom A

/-- The coefficient is an exact difference of two transition indicators. -/
theorem pairCommutator_apply (A B target source : Finset E) :
    pairCommutator A B target source =
      (if Disjoint B source ∧ A ⊆ source ∪ B ∧ target = (source ∪ B) \ A
        then 1 else 0) -
      (if A ⊆ source ∧ Disjoint B (source \ A) ∧ target = (source \ A) ∪ B
        then 1 else 0) := by
  simp only [pairCommutator, Matrix.sub_apply, annihilation_creation_apply,
    creation_annihilation_apply]

/-- Disjoint primitive-edge sets cancel before any absolute-value estimate. -/
theorem pairCommutator_eq_zero_of_disjoint (A B : Finset E) (hAB : Disjoint A B) :
    pairCommutator A B = 0 := by
  rw [pairCommutator, disjoint_annihilation_creation A B hAB, sub_self]

/-- For identical embeddings the contribution is diagonal, with its correct sign. -/
theorem pairCommutator_self (A : Finset E) :
    pairCommutator A A = Matrix.diagonal (fun source =>
      (if Disjoint A source then 1 else 0) - (if A ⊆ source then 1 else 0)) := by
  classical
  ext target source
  rw [pairCommutator_apply]
  by_cases hd : Disjoint A source
  · have hadd : (source ∪ A) \ A = source :=
      ((add_remove_relation A source (source ∪ A)).1 ⟨hd, rfl⟩).2.symm
    by_cases hs : A ⊆ source <;> by_cases ht : target = source <;>
      simp [hd, hs, ht, hadd, Finset.sdiff_union_of_subset,
        Finset.disjoint_sdiff, Matrix.diagonal_apply, eq_comm]
    simpa [Finset.union_eq_left.mpr hs] using ht
  · by_cases hs : A ⊆ source <;> by_cases ht : target = source <;>
      simp [hd, hs, ht, Finset.sdiff_union_of_subset,
        Finset.disjoint_sdiff, Matrix.diagonal_apply, eq_comm]
    simpa [Finset.union_eq_left.mpr hs] using ht

variable {ι : Type*} [Fintype ι]

/-- The actual matrix commutator of the complete embedding-family creator. -/
def commutator (edges : ι → Finset E) : Matrix (State E) (State E) ℝ :=
  (creation edges).transpose * creation edges -
    creation edges * (creation edges).transpose

/-- Expansion into ordered embedding pairs, retaining every multiplicity. -/
theorem commutator_eq_sum_pairs (edges : ι → Finset E) :
    commutator edges = ∑ i, ∑ j, pairCommutator (edges i) (edges j) := by
  classical
  unfold commutator
  rw [creation_transpose]
  simp only [creation, annihilation,
    Finset.sum_mul, Finset.mul_sum, pairCommutator, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- The diagonal count that remains after comparing identical embeddings. -/
def diagonalCount (edges : ι → Finset E) (source : Finset E) : ℝ :=
  ∑ i, ((if Disjoint (edges i) source then 1 else 0) -
    (if edges i ⊆ source then 1 else 0))

/-- Only distinct pairs sharing a primitive edge can remain off the diagonal. -/
def overlapRemainder (edges : ι → Finset E) : Matrix (State E) (State E) ℝ :=
  ∑ i, ∑ j,
    if j ≠ i ∧ ¬ Disjoint (edges i) (edges j)
      then pairCommutator (edges i) (edges j) else 0

/-- Exact decomposition, with no norm estimate or bounded-degree hypothesis. -/
theorem commutator_decomposition (edges : ι → Finset E) :
    commutator edges = Matrix.diagonal (diagonalCount edges) + overlapRemainder edges := by
  classical
  have hpair (i j : ι) : pairCommutator (edges i) (edges j) =
      (if j = i then pairCommutator (edges i) (edges i) else 0) +
      (if j ≠ i ∧ ¬ Disjoint (edges i) (edges j)
        then pairCommutator (edges i) (edges j) else 0) := by
    by_cases hij : j = i
    · simp [hij]
    · by_cases hd : Disjoint (edges i) (edges j)
      · simp [hij, hd, pairCommutator_eq_zero_of_disjoint _ _ hd]
      · simp [hij, hd]
  rw [commutator_eq_sum_pairs]
  conv_lhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [hpair i j]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  ext target source
  simp only [pairCommutator_self, Matrix.sum_apply, Matrix.diagonal_apply, diagonalCount]
  by_cases hts : target = source <;> simp [hts]

/-- The signed diagonal term is bounded by the number of available embeddings. -/
theorem diagonalCount_le_card (edges : ι → Finset E) (source : Finset E) :
    diagonalCount edges source ≤ Fintype.card ι := by
  classical
  calc
    diagonalCount edges source ≤ ∑ _i : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hd : Disjoint (edges i) source <;> by_cases hs : edges i ⊆ source <;>
        simp [hd, hs]
    _ = Fintype.card ι := by simp

/-- The complete commutator is self-adjoint in the real Euclidean model. -/
theorem commutator_transpose (edges : ι → Finset E) :
    (commutator edges).transpose = commutator edges := by
  simp only [commutator, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Exact mass of one partial transition column. -/
theorem transition_abs_column_sum (p : State E → Prop) [DecidablePred p]
    (f : State E → State E) (source : State E) :
    (∑ target, |transition p f target source|) = if p source then 1 else 0 := by
  classical
  by_cases hp : p source <;> simp [transition, hp, apply_ite abs]

theorem transition_mul_abs_column_sum (p q : State E → Prop)
    [DecidablePred p] [DecidablePred q] (f g : State E → State E) (source : State E) :
    (∑ target, |(transition p f * transition q g) target source|) =
      if q source ∧ p (g source) then 1 else 0 := by
  classical
  simp_rw [transition_mul_apply]
  by_cases hq : q source <;> by_cases hp : p (g source) <;>
    simp [hq, hp, apply_ite abs]

/-- One pair contributes at most its two possible source transitions. -/
theorem pairCommutator_abs_column_sum_le (A B source : Finset E) :
    (∑ target, |pairCommutator A B target source|) ≤
      (if Disjoint B source ∧ A ⊆ source ∪ B then 1 else 0) +
      (if A ⊆ source ∧ Disjoint B (source \ A) then 1 else 0) := by
  classical
  calc
    _ ≤ ∑ target, (|(annihilationAtom A * creationAtom B) target source| +
        |(creationAtom B * annihilationAtom A) target source|) := by
      apply Finset.sum_le_sum
      intro target _
      simpa only [pairCommutator, Matrix.sub_apply, sub_zero, zero_sub, abs_neg] using
        abs_sub_le
          ((annihilationAtom A * creationAtom B) target source) (0 : ℝ)
          ((creationAtom B * annihilationAtom A) target source)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (fun x y : ℝ => x + y)
        (transition_mul_abs_column_sum _ _ _ _ source)
        (transition_mul_abs_column_sum _ _ _ _ source)

/-- A literal count of active overlapping ordered pairs at a source occupation state.
The count includes both add/remove orders, so it controls their absolute difference. -/
def overlapColumnCount (edges : ι → Finset E) (source : Finset E) : ℝ :=
  ∑ i, ∑ j,
    if j ≠ i ∧ ¬ Disjoint (edges i) (edges j) then
      (if Disjoint (edges j) source ∧ edges i ⊆ source ∪ edges j then 1 else 0) +
      (if edges i ⊆ source ∧ Disjoint (edges j) (source \ edges i) then 1 else 0)
    else 0

/-- An unconditional finite count bound for the remainder's absolute column sum. -/
theorem overlapRemainder_abs_column_sum_le (edges : ι → Finset E) (source : Finset E) :
    (∑ target, |overlapRemainder edges target source|) ≤ overlapColumnCount edges source := by
  classical
  let term (i j : ι) : Matrix (State E) (State E) ℝ :=
    if j ≠ i ∧ ¬ Disjoint (edges i) (edges j)
      then pairCommutator (edges i) (edges j) else 0
  change (∑ target, |(∑ i, ∑ j, term i j) target source|) ≤ _
  simp only [Matrix.sum_apply]
  calc
    _ ≤ ∑ target, ∑ i, ∑ j, |term i j target source| := by
      apply Finset.sum_le_sum
      intro target _
      calc
        _ ≤ ∑ i, |∑ j, term i j target source| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, ∑ target, |term i j target source| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ overlapColumnCount edges source := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j ≠ i ∧ ¬ Disjoint (edges i) (edges j)
      · simpa [term, h.1, h.2] using
          pairCommutator_abs_column_sum_le (edges i) (edges j) source
      · simp [term, h]

/-- The overlap remainder inherits self-adjointness from the exact decomposition. -/
theorem overlapRemainder_transpose (edges : ι → Finset E) :
    (overlapRemainder edges).transpose = overlapRemainder edges := by
  have h := commutator_transpose edges
  rw [commutator_decomposition] at h
  simpa only [Matrix.transpose_add, Matrix.diagonal_transpose, add_right_inj] using h

theorem abs_diagonalCount_le_card (edges : ι → Finset E) (source : Finset E) :
    |diagonalCount edges source| ≤ Fintype.card ι := by
  classical
  calc
    _ ≤ ∑ i, |(if Disjoint (edges i) source then (1 : ℝ) else 0) -
        (if edges i ⊆ source then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hd : Disjoint (edges i) source <;> by_cases hs : edges i ⊆ source <;>
        simp [hd, hs]
    _ = _ := by simp

/-- The full commutator's column sum, before any truncation. -/
theorem commutator_abs_column_sum_le (edges : ι → Finset E) (source : Finset E) :
    (∑ target, |commutator edges target source|) ≤
      Fintype.card ι + overlapColumnCount edges source := by
  classical
  rw [commutator_decomposition]
  simp only [Matrix.add_apply]
  calc
    _ ≤ ∑ target, (|Matrix.diagonal (diagonalCount edges) target source| +
        |overlapRemainder edges target source|) :=
      Finset.sum_le_sum fun _ _ => abs_add_le _ _
    _ = |diagonalCount edges source| + ∑ target, |overlapRemainder edges target source| := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Matrix.diagonal_apply, apply_ite abs]
    _ ≤ _ := add_le_add (abs_diagonalCount_le_card _ _) (overlapRemainder_abs_column_sum_le _ _)

/-- Literal orthogonal coordinate compression to occupations of grade at most K. -/
def compress (K : ℕ) (A : Matrix (State E) (State E) ℝ) :
    Matrix {Ω : State E // Ω.card ≤ K} {Ω : State E // Ω.card ≤ K} ℝ :=
  A.submatrix Subtype.val Subtype.val

private theorem sum_subtype_le {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x : {x // p x}, f x.val) ≤ ∑ x, f x := by
  calc
    _ ≤ (∑ x : {x // p x}, f x.val) + ∑ x : {x // ¬p x}, f x.val :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)
    _ = _ := Fintype.sum_subtype_add_sum_subtype p f

/-- The actual Euclidean norm estimate obtained from exact finite counts and Schur.
This generic bridge is applied below only with a proved combinatorial count. -/
theorem compressed_commutator_norm_le (edges : ι → Finset E) (K : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hcount : ∀ Ω : State E, Ω.card ≤ K → overlapColumnCount edges Ω ≤ B) :
    spectralNorm (compress K (commutator edges)) ≤ Fintype.card ι + B := by
  classical
  have hcols (Ω : {Ω : State E // Ω.card ≤ K}) :
      (∑ Ω', |compress K (commutator edges) Ω' Ω|) ≤ Fintype.card ι + B := by
    calc
      _ ≤ ∑ Ω' : State E, |commutator edges Ω' Ω.val| :=
        sum_subtype_le (fun Ω' : State E => Ω'.card ≤ K)
          (fun Ω' => |commutator edges Ω' Ω.val|) (fun _ => abs_nonneg _)
      _ ≤ Fintype.card ι + overlapColumnCount edges Ω.val := commutator_abs_column_sum_le _ _
      _ ≤ _ := add_le_add le_rfl (hcount Ω.val Ω.property)
  have hrows (Ω : {Ω : State E // Ω.card ≤ K}) :
      (∑ Ω', |compress K (commutator edges) Ω Ω'|) ≤ Fintype.card ι + B := by
    have hsym (Ω' : {Ω : State E // Ω.card ≤ K}) :
        compress K (commutator edges) Ω Ω' = compress K (commutator edges) Ω' Ω := by
      exact congrArg (fun A : Matrix (State E) (State E) ℝ => A Ω'.val Ω.val)
        (commutator_transpose edges)
    simp_rw [hsym]
    exact hcols Ω
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) + B := add_nonneg (Nat.cast_nonneg _) hB
  have hschur := spectralNorm_schur (compress K (commutator edges)) hnonneg hnonneg hrows hcols
  simpa only [← sq, Real.sqrt_sq hnonneg] using hschur

/-- Restrict only the input occupation grade; the output remains the full space. -/
def slice (K : ℕ) (A : Matrix (State E) (State E) ℝ) :
    Matrix (State E) {Ω : State E // Ω.card ≤ K} ℝ :=
  A.submatrix id Subtype.val

private theorem spectralNorm_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  open scoped Matrix.Norms.L2Operator in exact norm_add_le A B

private theorem spectralNorm_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (A.transpose * A) = spectralNorm A ^ 2 := by
  classical
  open scoped Matrix.Norms.L2Operator in
    simpa only [spectralNorm_eq_l2Operator, Matrix.conjTranspose_eq_transpose_of_trivial,
      pow_two] using Matrix.l2_opNorm_conjTranspose_mul_self A

private theorem spectralNorm_le_of_rows_supported {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (p : m → Prop) [DecidablePred p]
    (hsupport : ∀ i j, ¬p i → A i j = 0) :
    spectralNorm A ≤ spectralNorm (A.submatrix (Subtype.val : {i // p i} → m) id) := by
  classical
  let e : {i // p i} ↪ m := ⟨Subtype.val, Subtype.val_injective⟩
  have hfactor : A = (restrictionMatrix e).transpose * A.submatrix e id := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hp : p i
    · rw [Finset.sum_eq_single (⟨i, hp⟩ : {i // p i})]
      · simp [restrictionMatrix, e]
      · intro k _ hk
        have hki : k.val ≠ i := fun h => hk (Subtype.ext h)
        simp [restrictionMatrix, e, hki]
      · simp
    · rw [hsupport i j hp]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hki : k.val ≠ i := fun h => hp (h ▸ k.property)
      simp [restrictionMatrix, e, hki]
  conv_lhs => rw [hfactor]
  calc
    _ ≤ spectralNorm (restrictionMatrix e).transpose * spectralNorm (A.submatrix e id) :=
      spectralNorm_mul _ _
    _ ≤ 1 * spectralNorm (A.submatrix e id) := by
      apply mul_le_mul_of_nonneg_right _ (spectralNorm_nonneg _)
      rw [spectralNorm_transpose]
      exact restrictionMatrix_spectralNorm_le e
    _ = _ := one_mul _

/-- Transpose creation on grade at most K+1 is controlled by creation on grades at most K. -/
theorem slice_annihilation_norm_le_previous (edges : ι → Finset E)
    (hne : ∀ i, (edges i).Nonempty) (K : ℕ) :
    spectralNorm (slice (K + 1) (creation edges).transpose) ≤
      spectralNorm (slice K (creation edges)) := by
  classical
  let A := creation edges
  have hsupport (Ω : State E) (σ : {Ω : State E // Ω.card ≤ K + 1})
      (hΩ : ¬Ω.card ≤ K) : slice (K + 1) A.transpose Ω σ = 0 := by
    exact creation_zero_of_card_le edges hne σ.val Ω (by have h := σ.property; omega)
  have h := spectralNorm_le_of_rows_supported (slice (K + 1) A.transpose)
    (fun Ω : State E => Ω.card ≤ K) hsupport
  let e : {Ω : State E // Ω.card ≤ K + 1} ↪ State E := ⟨Subtype.val, Subtype.val_injective⟩
  have hh := spectralNorm_submatrix_le (slice K A).transpose
    (Function.Embedding.refl _) e
  rw [spectralNorm_transpose] at hh
  exact h.trans hh

theorem slice_annihilation_zero (edges : ι → Finset E)
    (hne : ∀ i, (edges i).Nonempty) : slice 0 (creation edges).transpose = 0 := by
  ext Ω σ
  exact creation_zero_of_card_le edges hne σ.val Ω (by have h := σ.property; omega)

/-- The exact compressed Gram identity yields the norm-square recurrence. -/
theorem slice_creation_norm_sq_le (edges : ι → Finset E) (K : ℕ) :
    spectralNorm (slice K (creation edges)) ^ 2 ≤
      spectralNorm (slice K (creation edges).transpose) ^ 2 +
        spectralNorm (compress K (commutator edges)) := by
  classical
  have hgram :
      (slice K (creation edges)).transpose * slice K (creation edges) =
        (slice K (creation edges).transpose).transpose * slice K (creation edges).transpose +
          compress K (commutator edges) := by
    ext Ω σ
    simp only [slice, compress, commutator, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, id_eq]
    ring
  rw [← spectralNorm_gram, hgram]
  exact (spectralNorm_add _ _).trans_eq (by rw [spectralNorm_gram])

/-- A proved finite filtration argument converts commutator bounds into creation bounds. -/
theorem slice_creation_norm_sq_le_of_commutators (edges : ι → Finset E)
    (hne : ∀ i, (edges i).Nonempty) (K : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hcomm : ∀ j ≤ K, spectralNorm (compress j (commutator edges)) ≤ a) :
    spectralNorm (slice K (creation edges)) ^ 2 ≤ (K + 1 : ℕ) * a := by
  induction K with
  | zero =>
    have h := slice_creation_norm_sq_le edges 0
    rw [slice_annihilation_zero edges hne, spectralNorm_zero] at h
    simpa using h.trans (by simpa using hcomm 0 (by omega))
  | succ K ih =>
    have hprev := ih (fun j hj => hcomm j (Nat.le_succ_of_le hj))
    have hann : spectralNorm (slice (K + 1) (creation edges).transpose) ^ 2 ≤
        spectralNorm (slice K (creation edges)) ^ 2 :=
      pow_le_pow_left₀ (spectralNorm_nonneg _) (slice_annihilation_norm_le_previous edges hne K) 2
    have hstep := (slice_creation_norm_sq_le edges (K + 1)).trans
      (add_le_add (hann.trans hprev) (hcomm (K + 1) le_rfl))
    push_cast at hstep ⊢
    nlinarith

private theorem card_subtype_eq_sum_indicator {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Fintype.card {x // p x} : ℝ) = ∑ x, if p x then 1 else 0 := by
  simp [Fintype.card_subtype]

private theorem sum_comp_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x, f (e x)) ≤ ∑ y, f y := by
  classical
  calc
    _ = ∑ y ∈ Finset.univ.image e, f y := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact e.injective h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hf y)

/-- Restricting the assignment family can only decrease the literal overlap count. -/
theorem overlapColumnCount_subfamily_le {κ : Type*} [Fintype κ]
    (edges : ι → Finset E) (f : κ ↪ ι) (Ω : State E) :
    overlapColumnCount (fun i => edges (f i)) Ω ≤ overlapColumnCount edges Ω := by
  classical
  let t (i j : ι) : ℝ := if j ≠ i ∧ ¬ Disjoint (edges i) (edges j) then
    (if Disjoint (edges j) Ω ∧ edges i ⊆ Ω ∪ edges j then 1 else 0) +
    (if edges i ⊆ Ω ∧ Disjoint (edges j) (Ω \ edges i) then 1 else 0) else 0
  have ht (i j : ι) : 0 ≤ t i j := by dsimp [t]; positivity
  have hleft : overlapColumnCount (fun i => edges (f i)) Ω = ∑ i, ∑ j, t (f i) (f j) := by
    simp [overlapColumnCount, t, f.injective.eq_iff]
  rw [hleft]
  calc
    _ ≤ ∑ i, ∑ j : ι, t (f i) j :=
      Finset.sum_le_sum fun i _ => sum_comp_le_sum f (t (f i)) (ht (f i))
    _ ≤ ∑ i : ι, ∑ j : ι, t i j :=
      sum_comp_le_sum f (fun i => ∑ j, t i j) (fun i => Finset.sum_nonneg fun j _ => ht i j)
    _ = _ := rfl

/-- Embedding into a larger primitive universe keeps all outside occupation edges inert.
The exact active-pair count depends only on the pulled-back occupation. -/
theorem overlapColumnCount_image {F : Type*} [Fintype F] [DecidableEq F]
    (edges : ι → Finset E) (e : E ↪ F) (Ω : Finset F) :
    overlapColumnCount (fun i => (edges i).image e) Ω =
      overlapColumnCount edges (pullback e Ω) := by
  simp only [overlapColumnCount, image_disjoint_iff, pullback_image, image_subset_iff,
    pullback_union_image, pullback_sdiff_image]

namespace Colored

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The analytic column count is exactly the two explicitly enumerated finite types. -/
theorem overlapColumnCount_eq_card_activePairs (incident : D → Finset C) {n : ℕ}
    (Ω : Finset (Primitive incident n)) :
    overlapColumnCount (edges incident) Ω =
      (Fintype.card (ActiveAddPairs incident Ω) : ℝ) +
        Fintype.card (ActiveRemovePairs incident Ω) := by
  classical
  unfold overlapColumnCount
  rw [card_subtype_eq_sum_indicator, card_subtype_eq_sum_indicator]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro φ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases hne : φ = ψ
  · simp [hne]
  · by_cases hd : Disjoint (edges incident ψ) (edges incident φ)
    · simp [hne, hd]
    · by_cases ha : Disjoint (edges incident φ) Ω ∧ edges incident ψ ⊆ Ω ∪ edges incident φ
      · by_cases hr : edges incident ψ ⊆ Ω ∧ Disjoint (edges incident φ) (Ω \ edges incident ψ)
        · simp [hne, hd, ha.1, ha.2, hr.1, hr.2]
        · simp [hne, hd, ha.1, ha.2, hr, and_assoc]
      · by_cases hr : edges incident ψ ⊆ Ω ∧ Disjoint (edges incident φ) (Ω \ edges incident ψ)
        · simp [hne, hd, ha, hr.1, hr.2, and_assoc]
        · simp [hne, hd, ha, hr, and_assoc]

/-- A directly proved column-sum estimate on arbitrary occupation states. -/
theorem overlapRemainder_abs_column_sum_le_connected (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (hconnected : CrossesEveryCut incident)
    {n : ℕ} (Ω : Finset (Primitive incident n)) :
    (∑ Ω', |overlapRemainder (edges incident) Ω' Ω|) ≤
      ((2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
        (1 + 2 * Ω.card) ^ (Fintype.card C + 1) : ℕ) := by
  calc
    _ ≤ overlapColumnCount (edges incident) Ω := overlapRemainder_abs_column_sum_le _ _
    _ = _ := overlapColumnCount_eq_card_activePairs _ _
    _ ≤ _ := by exact_mod_cast card_activePairs_le incident hne hincident hdegree hconnected Ω

/-- The connected colored pure-creation commutator, proved in the actual Euclidean
operator norm on all occupation states of grade at most K. This implies report 97
Lemma 1's one-sided quadratic-form estimate, with the smaller constant 2c. -/
theorem connected_commutator_norm_le (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (hconnected : CrossesEveryCut incident)
    {n : ℕ} (K : ℕ) :
    spectralNorm (compress K (commutator (edges incident (n := n)))) ≤
      ((n ^ Fintype.card C + (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
        (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ) : ℝ) := by
  classical
  let B : ℕ := (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
    (1 + 2 * K) ^ (Fintype.card C + 1)
  have hcount (Ω : State (Primitive incident n)) (hΩ : Ω.card ≤ K) :
      overlapColumnCount (edges incident) Ω ≤ (B : ℝ) := by
    rw [overlapColumnCount_eq_card_activePairs]
    have hnat : Fintype.card (ActiveAddPairs incident Ω) +
        Fintype.card (ActiveRemovePairs incident Ω) ≤ B :=
      (card_activePairs_le incident hne hincident hdegree hconnected Ω).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (show 1 + 2 * Ω.card ≤ 1 + 2 * K by omega) _))
    exact_mod_cast hnat
  have h := compressed_commutator_norm_le (edges incident (n := n)) K (Nat.cast_nonneg B) hcount
  simpa [B, Fintype.card_fun, Nat.cast_add] using h

/-- The complete bounded-grade creation estimate, after the proved filtration recurrence. -/
theorem connected_creation_norm_le [Nonempty C] (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (hconnected : CrossesEveryCut incident)
    {n : ℕ} (K : ℕ) :
    spectralNorm (slice K (creation (edges incident (n := n)))) ≤
      Real.sqrt (((K + 1) * (n ^ Fintype.card C +
        (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
          (1 + 2 * K) ^ (Fintype.card C + 1)) : ℕ) : ℝ) := by
  classical
  let a : ℕ := n ^ Fintype.card C +
    (2 * Fintype.card C) * n ^ (Fintype.card C - 1) * (1 + 2 * K) ^ (Fintype.card C + 1)
  have hembedding (φ : C → Fin n) : (edges incident φ).Nonempty := by
    obtain ⟨d, _⟩ := hincident (Classical.arbitrary C)
    exact ⟨primitive incident φ d, (primitive_mem_edges_iff incident φ φ d).2 (fun _ _ => rfl)⟩
  have hcomm (j : ℕ) (hj : j ≤ K) :
      spectralNorm (compress j (commutator (edges incident (n := n)))) ≤ (a : ℝ) := by
    refine (connected_commutator_norm_le incident hne hincident hdegree hconnected j).trans ?_
    exact_mod_cast Nat.add_le_add le_rfl (Nat.mul_le_mul_left
      ((2 * Fintype.card C) * n ^ (Fintype.card C - 1))
      (Nat.pow_le_pow_left (show 1 + 2 * j ≤ 1 + 2 * K by omega) (Fintype.card C + 1)))
  apply Real.le_sqrt_of_sq_le
  simpa only [a, Nat.cast_mul] using slice_creation_norm_sq_le_of_commutators
    (edges incident (n := n)) hembedding K (Nat.cast_nonneg a) hcomm

/-- Ambient-universe, arbitrary-subfamily version of the connected commutator estimate.
It covers unequal color pools, fixed-root label restrictions, and occupied edges
outside the connected component. -/
theorem connected_commutator_norm_le_ambient
    {F I : Type*} [Fintype F] [DecidableEq F] [Fintype I]
    (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (hconnected : CrossesEveryCut incident)
    {n : ℕ} (assignment : I ↪ (C → Fin n)) (ambient : Primitive incident n ↪ F) (K : ℕ) :
    spectralNorm (compress K (commutator (fun i => (edges incident (assignment i)).image ambient))) ≤
      ((n ^ Fintype.card C + (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
        (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ) : ℝ) := by
  classical
  let B : ℕ := (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
    (1 + 2 * K) ^ (Fintype.card C + 1)
  have hcount (Ω : Finset F) (hΩ : Ω.card ≤ K) :
      overlapColumnCount (fun i => (edges incident (assignment i)).image ambient) Ω ≤ (B : ℝ) := by
    rw [overlapColumnCount_image]
    refine (overlapColumnCount_subfamily_le (edges incident) assignment _).trans ?_
    rw [overlapColumnCount_eq_card_activePairs]
    have hp : (pullback ambient Ω).card ≤ K := (card_pullback_le ambient Ω).trans hΩ
    have hnat : Fintype.card (ActiveAddPairs incident (pullback ambient Ω)) +
        Fintype.card (ActiveRemovePairs incident (pullback ambient Ω)) ≤ B :=
      (card_activePairs_le incident hne hincident hdegree hconnected _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (show 1 + 2 * (pullback ambient Ω).card ≤ 1 + 2 * K by omega) _))
    exact_mod_cast hnat
  have h := compressed_commutator_norm_le
    (fun i => (edges incident (assignment i)).image ambient) K (Nat.cast_nonneg B) hcount
  have hc : Fintype.card I ≤ n ^ Fintype.card C := by
    simpa using Fintype.card_le_of_injective assignment assignment.injective
  refine h.trans ?_
  exact_mod_cast Nat.add_le_add hc (Nat.le_refl B)

/-- Report 97's connected pure-creation bound in an arbitrary ambient occupation
space, with any injectively indexed subfamily of colored assignments. -/
theorem connected_creation_norm_le_ambient [Nonempty C]
    {F I : Type*} [Fintype F] [DecidableEq F] [Fintype I]
    (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2) (hconnected : CrossesEveryCut incident)
    {n : ℕ} (assignment : I ↪ (C → Fin n)) (ambient : Primitive incident n ↪ F) (K : ℕ) :
    spectralNorm (slice K (creation (fun i => (edges incident (assignment i)).image ambient))) ≤
      Real.sqrt (((K + 1) * (n ^ Fintype.card C +
        (2 * Fintype.card C) * n ^ (Fintype.card C - 1) *
          (1 + 2 * K) ^ (Fintype.card C + 1)) : ℕ) : ℝ) := by
  classical
  let a : ℕ := n ^ Fintype.card C +
    (2 * Fintype.card C) * n ^ (Fintype.card C - 1) * (1 + 2 * K) ^ (Fintype.card C + 1)
  have hembedding (i : I) : ((edges incident (assignment i)).image ambient).Nonempty := by
    obtain ⟨d, _⟩ := hincident (Classical.arbitrary C)
    exact Finset.Nonempty.image ⟨primitive incident (assignment i) d,
      (primitive_mem_edges_iff incident _ _ d).2 (fun _ _ => rfl)⟩ ambient
  have hcomm (j : ℕ) (hj : j ≤ K) :
      spectralNorm (compress j (commutator
        (fun i => (edges incident (assignment i)).image ambient))) ≤ (a : ℝ) := by
    refine (connected_commutator_norm_le_ambient incident hne hincident hdegree hconnected
      assignment ambient j).trans ?_
    exact_mod_cast Nat.add_le_add le_rfl (Nat.mul_le_mul_left
      ((2 * Fintype.card C) * n ^ (Fintype.card C - 1))
      (Nat.pow_le_pow_left (show 1 + 2 * j ≤ 1 + 2 * K by omega) (Fintype.card C + 1)))
  apply Real.le_sqrt_of_sq_le
  simpa only [a, Nat.cast_mul] using slice_creation_norm_sq_le_of_commutators
    (fun i => (edges incident (assignment i)).image ambient) hembedding K (Nat.cast_nonneg a) hcomm

end Colored

end

end GraphMatrices.OccupationCreation
