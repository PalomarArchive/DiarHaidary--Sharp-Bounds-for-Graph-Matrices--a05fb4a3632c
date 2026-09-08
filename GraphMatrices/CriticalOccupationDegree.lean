import GraphMatrices.SideCreatorTransport
import GraphMatrices.GradedVacuumBound

/-! Actual grade propagation and compression comparisons for the critical factors. -/

namespace GraphMatrices
noncomputable section
open scoped BigOperators Classical symmDiff

theorem spectralNorm_mask_le_inputSlice {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℝ)
    (row : I → Prop) (col : J → Prop) [DecidablePred col] :
    spectralNorm (maskMatrix A row col) ≤
      spectralNorm (A.submatrix id (Subtype.val : {j // col j} → J)) := by
  let e : I ↪ I := Function.Embedding.refl I
  let f : {j // col j} ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  have hr : ∀ i, i ∉ Set.range e → ∀ j, maskMatrix A row col i j = 0 := by
    intro i hi
    exact (hi ⟨i, rfl⟩).elim
  have hc : ∀ j, j ∉ Set.range f → ∀ i, maskMatrix A row col i j = 0 := by
    intro j hj i
    have hn : ¬ col j := fun h => hj ⟨⟨j, h⟩, rfl⟩
    simp [maskMatrix, hn]
  have heq : (maskMatrix A row col).submatrix e f =
      maskMatrix (A.submatrix id (Subtype.val : {j // col j} → J)) row (fun _ => True) := by
    ext i j
    simp [maskMatrix, e, f, j.property]
  rw [← spectralNorm_submatrix_eq_of_support _ e f hr hc, heq]
  exact spectralNorm_maskMatrix_le _ _ _

theorem maskMatrix_transpose {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℝ) (row : I → Prop) (col : J → Prop) :
    maskMatrix A.transpose col row = (maskMatrix A row col).transpose := by
  ext i j
  simp only [maskMatrix, Matrix.transpose_apply, and_comm]

namespace GraphCriticalPatterns
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open GradedVacuumBound
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem patternAtom_banded (A F : Finset E) (hF : F ⊆ A) :
    Banded (patternAtom A F) Finset.card Finset.card A.card := by
  intro target source h
  rw [patternAtom_apply _ _ _ _ hF] at h
  have hh : A ∩ source = F ∧ target = A ∆ source := by
    simpa only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] using h
  have ht := hh.2
  rw [ht]
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
    ((Finset.card_union_le A source).trans_eq (Nat.add_comm _ _))

theorem creationAtom_grades (A target source : Finset E) (h : creationAtom A target source ≠ 0) :
    target.card ≤ source.card + A.card ∧ source.card ≤ target.card := by
  rw [creationAtom_apply] at h
  have ht : target = source ∪ A := by
    by_contra hn
    simp [hn] at h
  rw [ht]
  exact ⟨Finset.card_union_le _ _, Finset.card_le_card Finset.subset_union_left⟩

theorem registerSide_grades {S L I : Type*} [Fintype S] [Fintype L]
    [DecidableEq S] [DecidableEq I] (label : S → L → I) (edges : S → L → Finset E)
    (d : ℕ) (hd : ∀ s l, (edges s l).card ≤ d) (target : I × State E) (source : S × State E)
    (h : registerSide label edges target source ≠ 0) :
    target.2.card ≤ source.2.card + d ∧ source.2.card ≤ target.2.card := by
  simp only [registerSide, Matrix.sum_apply] at h
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [registerAtom_apply] at hl
  have hc : creationAtom (edges s l) target.2 source.2 ≠ 0 := by
    by_cases he : target.1 = label s l ∧ source.1 = s
    · simpa only [he, true_and, if_true] using hl
    · simp only [he, if_false, ne_self_iff_false] at hl
  have hg := creationAtom_grades _ _ _ hc
  exact ⟨hg.1.trans (Nat.add_le_add_left (hd s l) _), hg.2⟩

theorem registerSide_banded {S L I : Type*} [Fintype S] [Fintype L]
    [DecidableEq S] [DecidableEq I] (label : S → L → I) (edges : S → L → Finset E)
    (d : ℕ) (hd : ∀ s l, (edges s l).card ≤ d) :
    Banded (registerSide label edges) (fun x => x.2.card) (fun x => x.2.card) d :=
  fun target source h => (registerSide_grades label edges d hd target source h).1

theorem registerSide_transpose_banded {S L I : Type*} [Fintype S] [Fintype L]
    [DecidableEq S] [DecidableEq I] (label : S → L → I) (edges : S → L → Finset E)
    (d : ℕ) (hd : ∀ s l, (edges s l).card ≤ d) :
    Banded (registerSide label edges).transpose (fun x => x.2.card) (fun x => x.2.card) 0 := by
  intro source target h
  simpa only [Nat.add_zero] using (registerSide_grades label edges d hd target source h).2

theorem registerMiddle_entry {S : Type*} [Fintype S] [DecidableEq S]
    (T : S → Matrix (State E) (State E) ℝ) (target source : S × State E) :
    registerMiddle T target source = if target.1 = source.1 then T source.1 target.2 source.2 else 0 := by
  simp only [registerMiddle, Matrix.sum_apply, registerAtom_apply, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases h : target.1 = source.1 <;> simp [h, eq_comm]

theorem registerMiddle_banded {S : Type*} [Fintype S] [DecidableEq S]
    (T : S → Matrix (State E) (State E) ℝ) (d : ℕ)
    (hT : ∀ s, Banded (T s) Finset.card Finset.card d) :
    Banded (registerMiddle T) (fun x => x.2.card) (fun x => x.2.card) d := by
  intro target source h
  rw [registerMiddle_entry] at h
  have hn : T source.1 target.2 source.2 ≠ 0 := by
    intro hz
    simp only [hz, ite_self, ne_self_iff_false] at h
  exact hT _ _ _ hn

theorem mask_registerMiddle {S : Type*} [Fintype S] [DecidableEq S]
    (T : S → Matrix (State E) (State E) ℝ) (Kout Kin : ℕ) :
    maskMatrix (registerMiddle T) (fun x => x.2.card ≤ Kout) (fun x => x.2.card ≤ Kin) =
      registerMiddle (fun s => maskMatrix (T s) (fun x => x.card ≤ Kout) (fun x => x.card ≤ Kin)) := by
  ext target source
  simp only [maskMatrix, registerMiddle_entry]
  by_cases hr : target.1 = source.1 <;>
    by_cases ht : target.2.card ≤ Kout <;> by_cases hs : source.2.card ≤ Kin <;> simp [hr, ht, hs]

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem sideEdges_card_le (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (χ : Fin n → Option α) (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    (sideEdges G tag k χ a b).card ≤ shapeEdgeCount G := by
  change (Finset.univ.image _).card ≤ _
  apply (Finset.card_image_le).trans
  rw [Finset.card_univ]
  have hc := Fintype.card_le_of_injective _ (partEdgeEmbedding G tag k).injective
  exact hc.trans_eq (SimpleGraph.card_edgeSet (G := G))

theorem separatorGate_banded (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    Banded (separatorGate G U V F χ a) Finset.card Finset.card (shapeEdgeCount G) := by
  intro target source h
  have hh := patternAtom_banded _ _ (Finset.filter_subset _ _) target source h
  exact hh.trans (Nat.add_le_add_left (sideEdges_card_le G _ 0 χ a a) _)

def sideCreatorBound (G : SimpleGraph α) (U S : Finset α) (n K : ℕ) : ℝ :=
  Real.sqrt ((n ^ (sideInterior G U S).card +
    (sideInterior G U S).card * n ^ ((sideInterior G U S).card - 1) *
      (1 + 2 * K) ^ ((sideVertices G U S).card + 1) : ℕ) : ℝ)

theorem sideCreatorBound_nonneg (G : SimpleGraph α) (U S : Finset α) (n K : ℕ) :
    0 ≤ sideCreatorBound G U S n K := Real.sqrt_nonneg _

theorem actual_registerSide_mask_norm_le {r : ℕ}
    (G : SimpleGraph α) (U V S : Finset α) (hS : IsMinimumSeparator G U V S)
    (tag : α → Fin 4) (k : Fin 4) (hk0 : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hmem : ∀ i, boundary i ∈ U)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (χ : Fin n → Option α) (row : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n) → Prop)
    (K : ℕ) :
    spectralNorm (maskMatrix (registerSide (scopeLabel tag k boundary hb χ) (sideEdges G tag k χ))
      row (fun x => x.2.card ≤ K)) ≤ sideCreatorBound G U S n K := by
  have hm := spectralNorm_mask_le_inputSlice
    (registerSide (scopeLabel tag k boundary hb χ) (sideEdges G tag k χ)) row (fun x => x.2.card ≤ K)
  have hbound := actual_registerSide_norm_sq_le G U S tag k hk0 h0 hk χ hS boundary hmem hcover hb K
  exact hm.trans (Real.le_sqrt_of_sq_le hbound)

end GraphCriticalPatterns
end
end GraphMatrices
