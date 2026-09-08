import GraphMatrices.BoundaryCreationNorm
import GraphMatrices.OccupationCommutator
import GraphMatrices.BoundaryAmbient
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Exact occupation-pattern factorization. All identities are identities of the
literal finite matrices, including their transition multiplicities.
-/

namespace GraphMatrices.CriticalFactorization

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators symmDiff
open OccupationCreation

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem creationAtom_union (A B : Finset E) (hd : Disjoint A B) :
    creationAtom A * creationAtom B = creationAtom (A ∪ B) := by
  ext target source
  rw [creationAtom, creationAtom, transition_mul_apply, creationAtom_apply]
  have hdis : Disjoint B source ∧ Disjoint A (source ∪ B) ↔ Disjoint (A ∪ B) source := by
    simp only [Finset.disjoint_union_right, Finset.disjoint_union_left, hd, and_true]
    tauto
  have hunion : (source ∪ B) ∪ A = source ∪ (A ∪ B) := by
    ext x
    simp only [Finset.mem_union]
    tauto
  rw [hunion]
  simp only [← and_assoc, hdis]

theorem annihilationAtom_union (A B : Finset E) (hd : Disjoint A B) :
    annihilationAtom A * annihilationAtom B = annihilationAtom (A ∪ B) := by
  have h := congrArg Matrix.transpose (creationAtom_union B A hd.symm)
  simpa only [Matrix.transpose_mul, creationAtom_transpose, Finset.union_comm] using h

/-- Remove the occupied part and create the unoccupied part of one embedding. -/
def patternAtom (edges occupied : Finset E) : Matrix (State E) (State E) ℝ :=
  creationAtom (edges \ occupied) * annihilationAtom occupied

theorem pattern_conditions (A F Ω : Finset E) (hF : F ⊆ A) :
    (F ⊆ Ω ∧ Disjoint (A \ F) (Ω \ F)) ↔ A ∩ Ω = F := by
  constructor
  · rintro ⟨hFO, hd⟩
    apply Finset.ext
    intro x
    constructor
    · intro hx
      by_contra hxF
      exact Finset.disjoint_left.1 hd (Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).1, hxF⟩)
        (Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2, hxF⟩)
    · intro hx
      exact Finset.mem_inter.2 ⟨hF hx, hFO hx⟩
  · intro h
    constructor
    · intro x hx
      exact (Finset.mem_inter.1 (h.symm ▸ hx)).2
    · rw [Finset.disjoint_left]
      intro x hxA hxO
      have hxF : x ∈ F := h ▸ Finset.mem_inter.2
        ⟨(Finset.mem_sdiff.1 hxA).1, (Finset.mem_sdiff.1 hxO).1⟩
      exact (Finset.mem_sdiff.1 hxA).2 hxF

theorem pattern_target (A F Ω : Finset E) (h : A ∩ Ω = F) :
    (Ω \ F) ∪ (A \ F) = A ∆ Ω := by
  ext x
  have hxF : x ∈ F ↔ x ∈ A ∧ x ∈ Ω := by
    rw [← h, Finset.mem_inter]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff, hxF]
  tauto

/-- This is exactly the Walsh toggle restricted to the specified occupation
pattern of the embedding edges. -/
theorem patternAtom_apply (A F target source : Finset E) (hF : F ⊆ A) :
    patternAtom A F target source =
      if A ∩ source = F ∧ target = A ∆ source then 1 else 0 := by
  unfold patternAtom
  rw [creation_annihilation_apply]
  by_cases h : A ∩ source = F
  · have hc := (pattern_conditions A F source hF).2 h
    simp only [hc.1, hc.2, true_and, pattern_target A F source h, h]
  · have hc := (pattern_conditions A F source hF).not.2 h
    simp only [← and_assoc, hc, false_and, if_false, h]

/-- The full Walsh toggle is the exact sum over the finitely many edge
occupation patterns. There are no sign or norm estimates in this identity. -/
theorem sum_patternAtom_apply (A target source : Finset E) :
    (∑ F ∈ A.powerset, patternAtom A F) target source =
      if target = A ∆ source then 1 else 0 := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single (A ∩ source)]
  · rw [patternAtom_apply _ _ _ _ Finset.inter_subset_left]
    simp
  · intro F hF hne
    rw [patternAtom_apply _ _ _ _ (Finset.mem_powerset.1 hF)]
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_powerset.2 Finset.inter_subset_left)).elim

/-- Disjoint abstract edge families give disjoint occupied/unoccupied pieces. -/
theorem patternAtom_disjoint_factor (A B F G : Finset E) (hd : Disjoint A B)
    (hF : F ⊆ A) (hG : G ⊆ B) :
    patternAtom (A ∪ B) (F ∪ G) = patternAtom A F * patternAtom B G := by
  have hFG : Disjoint F G := hd.mono hF hG
  have hAcBc : Disjoint (A \ F) (B \ G) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have hFBc : Disjoint F (B \ G) := hd.mono hF Finset.sdiff_subset
  have hpieces : (A ∪ B) \ (F ∪ G) = (A \ F) ∪ (B \ G) := by
    ext x
    have hdis := Finset.disjoint_left.1 hd
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hxFG⟩
      · exact Or.inl ⟨hxA, fun hxF => hxFG (Or.inl hxF)⟩
      · exact Or.inr ⟨hxB, fun hxG => hxFG (Or.inr hxG)⟩
    · rintro (⟨hxA, hxF⟩ | ⟨hxB, hxG⟩)
      · exact ⟨Or.inl hxA, fun h => h.elim hxF (fun hxG => hdis hxA (hG hxG))⟩
      · exact ⟨Or.inr hxB, fun h => h.elim (fun hxF => hdis (hF hxF) hxB) hxG⟩
  unfold patternAtom
  rw [hpieces, ← creationAtom_union _ _ hAcBc, ← annihilationAtom_union _ _ hFG]
  calc
    _ = creationAtom (A \ F) *
        (creationAtom (B \ G) * annihilationAtom F) * annihilationAtom G := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← disjoint_annihilation_creation F (B \ G) hFBc]
      simp only [Matrix.mul_assoc]

theorem patternAtom_commute (A B F G : Finset E) (hd : Disjoint A B)
    (hF : F ⊆ A) (hG : G ⊆ B) :
    patternAtom A F * patternAtom B G = patternAtom B G * patternAtom A F := by
  rw [← patternAtom_disjoint_factor A B F G hd hF hG,
    ← patternAtom_disjoint_factor B A G F hd.symm hG hF,
    Finset.union_comm A B, Finset.union_comm F G]

@[simp] theorem creationAtom_empty :
    creationAtom (∅ : Finset E) = 1 := by
  ext target source
  simp [creationAtom_apply, Matrix.one_apply, eq_comm]

@[simp] theorem annihilationAtom_empty :
    annihilationAtom (∅ : Finset E) = 1 := by
  rw [← creationAtom_transpose, creationAtom_empty, Matrix.transpose_one]

@[simp] theorem patternAtom_empty_pattern (A : Finset E) :
    patternAtom A ∅ = creationAtom A := by
  simp [patternAtom]

@[simp] theorem patternAtom_full_pattern (A : Finset E) :
    patternAtom A A = annihilationAtom A := by
  simp [patternAtom]

/-- One complete critical embedding factors into left annihilation, middle
toggle, and right creation, exactly, in the forward U-to-V direction. -/
theorem critical_atom_factor (L M R F : Finset E)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R) (hF : F ⊆ M) :
    creationAtom R * patternAtom M F * annihilationAtom L =
      patternAtom (L ∪ M ∪ R) (L ∪ F) := by
  have hLMR : Disjoint (L ∪ M) R := Finset.disjoint_union_left.2 ⟨hLR, hMR⟩
  have hLF : L ∪ F ⊆ L ∪ M := Finset.union_subset_union Finset.Subset.rfl hF
  rw [show L ∪ F = (L ∪ F) ∪ (∅ : Finset E) by simp]
  rw [patternAtom_disjoint_factor (L ∪ M) R (L ∪ F) ∅ hLMR hLF (Finset.empty_subset _),
    patternAtom_disjoint_factor L M L F hLM Finset.Subset.rfl hF]
  simp only [patternAtom_empty_pattern, patternAtom_full_pattern, Finset.union_empty]
  have hRL := disjoint_annihilation_creation L R hLR
  have hRM := patternAtom_commute R M ∅ F hMR.symm (Finset.empty_subset _) hF
  simp only [patternAtom_empty_pattern] at hRM
  calc
    _ = patternAtom M F * (creationAtom R * annihilationAtom L) := by
      rw [hRM, Matrix.mul_assoc]
    _ = patternAtom M F * (annihilationAtom L * creationAtom R) := by rw [hRL]
    _ = _ := by
      have hML := patternAtom_commute M L F L hLM.symm hF Finset.Subset.rfl
      simp only [patternAtom_full_pattern] at hML
      rw [← Matrix.mul_assoc, hML]

section Registers

open scoped Kronecker
variable {I O S L R : Type*} [Fintype I] [Fintype O] [Fintype S] [Fintype L] [Fintype R]
  [DecidableEq I] [DecidableEq O] [DecidableEq S]

/-- A literal matrix unit on boundary registers tensored with an occupation operator. -/
def registerAtom {A B : Type*} [DecidableEq A] [DecidableEq B]
    (out : A) (inp : B) (T : Matrix (State E) (State E) ℝ) :
    Matrix (A × State E) (B × State E) ℝ :=
  Matrix.single out inp 1 ⊗ₖ T

theorem registerAtom_apply {A B : Type*} [DecidableEq A] [DecidableEq B]
    (out : A) (inp : B) (T : Matrix (State E) (State E) ℝ)
    (a : A × State E) (b : B × State E) :
    registerAtom out inp T a b = if a.1 = out ∧ b.1 = inp then T a.2 b.2 else 0 := by
  simp [registerAtom, Matrix.single, eq_comm]

theorem registerAtom_mul {A B C' : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C']
    (a : A) (b b' : B) (c : C') (T Q : Matrix (State E) (State E) ℝ) :
    registerAtom a b T * registerAtom b' c Q =
      if b = b' then registerAtom a c (T * Q) else 0 := by
  unfold registerAtom
  rw [← Matrix.mul_kronecker_mul]
  by_cases h : b = b'
  · subst b'
    simp [Matrix.single_mul_single_same]
  · simp [h, Matrix.single_mul_single_of_ne, Matrix.zero_kronecker]

theorem registerAtom_transpose {A B : Type*} [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) (T : Matrix (State E) (State E) ℝ) :
    (registerAtom a b T).transpose = registerAtom b a T.transpose := by
  unfold registerAtom
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_single]

theorem registerAtom_sum {A B J : Type*} [DecidableEq A] [DecidableEq B]
    [Fintype J] (a : A) (b : B) (T : J → Matrix (State E) (State E) ℝ) :
    registerAtom a b (∑ j, T j) = ∑ j, registerAtom a b (T j) := by
  ext x y
  simp only [registerAtom_apply, Matrix.sum_apply]
  by_cases h : x.1 = a ∧ y.1 = b <;> simp [h]

/-- A side creator, indexed by its separator assignment and its own remaining labels. -/
def registerSide (label : S → L → I) (edges : S → L → Finset E) :
    Matrix (I × State E) (S × State E) ℝ :=
  ∑ s, ∑ l, registerAtom (label s l) s (creationAtom (edges s l))

/-- The exact direct sum over separator label assignments. -/
def registerMiddle (T : S → Matrix (State E) (State E) ℝ) :
    Matrix (S × State E) (S × State E) ℝ :=
  ∑ s, registerAtom s s (T s)

theorem registerSide_mul_middle (label : S → L → I) (edges : S → L → Finset E)
    (T : S → Matrix (State E) (State E) ℝ) :
    registerSide label edges * registerMiddle T =
      ∑ s, ∑ l, registerAtom (label s l) s (creationAtom (edges s l) * T s) := by
  simp only [registerSide, registerMiddle, Matrix.sum_mul, Matrix.mul_sum, registerAtom_mul]
  simp

/-- Exact separator-register contraction, before any norm estimate. All labels
and all embedding multiplicities are included in the finite sums. -/
theorem register_critical_contraction (leftLabel : S → L → I) (rightLabel : S → R → O)
    (leftEdges : S → L → Finset E) (rightEdges : S → R → Finset E)
    (T : S → Matrix (State E) (State E) ℝ) :
    registerSide rightLabel rightEdges * registerMiddle T *
      (registerSide leftLabel leftEdges).transpose =
      ∑ s, ∑ r, ∑ l, registerAtom (rightLabel s r) (leftLabel s l)
        (creationAtom (rightEdges s r) * T s * annihilationAtom (leftEdges s l)) := by
  rw [registerSide_mul_middle]
  simp only [registerSide, Matrix.transpose_sum, registerAtom_transpose, creationAtom_transpose,
    Matrix.sum_mul, Matrix.mul_sum, registerAtom_mul]
  simp
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_comm

/-- Summed critical pattern factorization. The remaining graph-specific step
is the assignment gluing equivalence and disjointness of its three edge sets. -/
theorem register_critical_pattern_factorization {J : Type*} [Fintype J]
    (leftLabel : S → L → I) (rightLabel : S → R → O)
    (leftEdges : S → L → Finset E) (rightEdges : S → R → Finset E)
    (middleEdges occupied : S → J → Finset E)
    (hLM : ∀ s l j, Disjoint (leftEdges s l) (middleEdges s j))
    (hLR : ∀ s l r, Disjoint (leftEdges s l) (rightEdges s r))
    (hMR : ∀ s j r, Disjoint (middleEdges s j) (rightEdges s r))
    (hF : ∀ s j, occupied s j ⊆ middleEdges s j) :
    registerSide rightLabel rightEdges *
        registerMiddle (fun s => ∑ j, patternAtom (middleEdges s j) (occupied s j)) *
        (registerSide leftLabel leftEdges).transpose =
      ∑ s, ∑ r, ∑ l, ∑ j,
        registerAtom (rightLabel s r) (leftLabel s l)
          (patternAtom (leftEdges s l ∪ middleEdges s j ∪ rightEdges s r)
            (leftEdges s l ∪ occupied s j)) := by
  rw [register_critical_contraction]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.mul_sum, Matrix.sum_mul, registerAtom_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [critical_atom_factor _ _ _ _ (hLM s l j) (hLR s l r) (hMR s j r) (hF s j)]

end Registers

end
end GraphMatrices.CriticalFactorization
