import GraphMatrices.GraphOccupationFactorization
import GraphMatrices.OccupationPatternNorm
import GraphMatrices.MatrixMask
import GraphMatrices.HalfPowerRates
import GraphMatrices.GraphPatternAssignmentCount

/-! Concrete row and column Schur counts for fixed graph occupation patterns. -/

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open scoped Classical BigOperators symmDiff
set_option synthInstance.maxSize 512

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem inter_toggle_complement (A F Ω : Finset E) (h : A∩Ω=F) :
    A∩(A∆Ω)=A\F := by
  ext e
  have he : e∈F ↔ e∈A ∧ e∈Ω := by rw [←h,Finset.mem_inter]
  simp only [Finset.mem_inter,Finset.mem_symmDiff,Finset.mem_sdiff,he]
  tauto

theorem patternAtom_transpose_complement (A F : Finset E) (hF : F⊆A) :
    (patternAtom A F).transpose=patternAtom A (A\F) := by
  ext target source
  simp only [Matrix.transpose_apply,patternAtom_apply A F _ _ hF,
    patternAtom_apply A (A\F) _ _ Finset.sdiff_subset]
  congr 1
  apply propext
  constructor
  · rintro ⟨h,ht⟩
    exact ⟨ht ▸ inter_toggle_complement A F target h,(toggle_eq_iff A target source).mp ht⟩
  · rintro ⟨h,ht⟩
    have hh := inter_toggle_complement A (A\F) source h
    have hc : A\(A\F)=F := by
      ext e
      simp only [Finset.mem_sdiff]
      constructor
      · tauto
      · intro he
        exact ⟨hF he,fun h => h.2 he⟩
    rw [hc] at hh
    exact ⟨ht ▸ hh,(toggle_eq_iff A source target).mp ht⟩

theorem registerPattern_column_sum {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (out : O) (inp : I) (A F : Finset E) (hF : F⊆A)
    (source : I×State E) :
    (∑target : O×State E, |registerAtom out inp (patternAtom A F) target source|) =
      if source.1=inp ∧ A∩source.2=F then 1 else 0 := by
  simp only [registerAtom_apply,patternAtom_apply _ _ _ _ hF,Fintype.sum_prod_type]
  by_cases hi : source.1=inp <;> by_cases hA : A∩source.2=F <;>
    simp [hi,hA,abs_ite]

theorem registerPattern_column_sum_le {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (out : O) (inp : I) (A F : Finset E) (hF : F⊆A)
    (source : I×State E) :
    (∑target : O×State E, |registerAtom out inp (patternAtom A F) target source|) ≤
      if source.1=inp ∧ F⊆source.2 then 1 else 0 := by
  rw [registerPattern_column_sum out inp A F hF source]
  split_ifs with h h' h'
  · exact le_rfl
  · exact False.elim (h' ⟨h.1,h.2 ▸ Finset.inter_subset_right⟩)
  · norm_num
  · exact le_rfl

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

theorem actualPattern_subset_edges (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : PoolAssignment χ) (F : Finset (Sym2 α)) :
    actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) ⊆
      GraphWalshTransitions.assignmentEdges G φ.val := by
  rw [←actualEdges_univ G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property)]
  exact Finset.image_mono _ (Finset.subset_univ _)

theorem actualPattern_complement (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : PoolAssignment χ) (F : Finset (Sym2 α)) :
    actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G (G.edgeFinset\F)) =
      GraphWalshTransitions.assignmentEdges G φ.val \
        actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) := by
  have he : abstractPattern G (G.edgeFinset\F)=Finset.univ\abstractPattern G F := by
    ext e
    simp [abstractPattern,e.property]
  rw [he,←actualEdges_univ G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property)]
  exact Finset.image_sdiff _ _ (embeddingEdge G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property)).injective

theorem poolPatternOperator_transpose (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α)) :
    (poolPatternOperator G left right χ F).transpose =
      poolPatternOperator G right left χ (G.edgeFinset\F) := by
  unfold poolPatternOperator
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [registerAtom_transpose,patternAtom_transpose_complement _ _ (actualPattern_subset_edges G χ φ F),
    actualPattern_complement]

def columnCandidates (G : SimpleGraph α) (left : Fin r ↪ α) (χ : Fin n → Option α)
    (F : Finset (Sym2 α)) (source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    Finset (PoolAssignment χ) :=
  Finset.univ.filter (fun φ => source.1=(fun i => φ.val (left i)) ∧
    actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) ⊆ source.2)

theorem poolPatternOperator_column_le_candidates (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    (∑target, |poolPatternOperator G left right χ F target source|) ≤
      ((columnCandidates G left χ F source).card : ℝ) := by
  unfold poolPatternOperator
  simp only [Matrix.sum_apply]
  calc
    _ ≤ ∑target,∑φ : PoolAssignment χ, |registerAtom (fun i => φ.val (right i)) (fun i => φ.val (left i))
      (patternAtom (GraphWalshTransitions.assignmentEdges G φ.val)
        (actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F))) target source| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := Finset.sum_comm
    _ ≤ ∑φ : PoolAssignment χ, if source.1=(fun i => φ.val (left i)) ∧
      actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) ⊆ source.2 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro φ _
      exact registerPattern_column_sum_le _ _ _ _ (actualPattern_subset_edges G χ φ F) source
    _ = _ := by simp only [columnCandidates,Finset.sum_boole]

theorem signatureZ_complement (G : SimpleGraph α) (V : Finset α) (F : Finset (Sym2 α)) :
    signatureZ G V (G.edgeFinset\F) = signatureR G V F := by
  ext x
  simp only [mem_signatureZ,mem_signatureR]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun y hxy => ?_⟩
    have hg : s(x,y)∈G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    simpa only [Finset.mem_sdiff,hg,true_and,not_not] using h y hxy
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun y hxy he => (Finset.mem_sdiff.mp he).2 (h y hxy)⟩

theorem poolPatternOperator_row_le_candidates (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (target : (Fin s → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    (∑source, |poolPatternOperator G left right χ F target source|) ≤
      ((columnCandidates G right χ (G.edgeFinset\F) target).card : ℝ) := by
  have h := poolPatternOperator_column_le_candidates G right left χ (G.edgeFinset\F) target
  rw [←poolPatternOperator_transpose G left right χ F] at h
  exact h

theorem mask_abs_le {I O : Type*} (A : Matrix O I ℝ) (pr : O→Prop) (pc : I→Prop)
    [DecidablePred pr] [DecidablePred pc] (i : O) (j : I) :
    |maskMatrix A pr pc i j|≤|A i j| := by
  unfold maskMatrix
  split_ifs
  · exact le_rfl
  · simpa using (abs_nonneg (A i j))

theorem masked_pattern_column_le_candidates (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (Kout Kin : ℕ) (source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    (∑target, |maskMatrix (poolPatternOperator G left right χ F)
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin) target source|) ≤
      ((columnCandidates G left χ F source).card : ℝ) :=
  (Finset.sum_le_sum (fun _ _ => mask_abs_le _ _ _ _ _)).trans
    (poolPatternOperator_column_le_candidates G left right χ F source)

theorem masked_pattern_row_le_candidates (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (Kout Kin : ℕ) (target : (Fin s → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    (∑source, |maskMatrix (poolPatternOperator G left right χ F)
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin) target source|) ≤
      ((columnCandidates G right χ (G.edgeFinset\F) target).card : ℝ) :=
  (Finset.sum_le_sum (fun _ _ => mask_abs_le _ _ _ _ _)).trans
    (poolPatternOperator_row_le_candidates G left right χ F target)

theorem masked_pattern_schur_of_candidate_bounds (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (Kout Kin R C : ℕ)
    (hrows : ∀target : (Fin s → Fin n) × State (OffDiagonalModel.EdgeCoordinate n),
      target.2.card≤Kout → (columnCandidates G right χ (G.edgeFinset\F) target).card≤R)
    (hcols : ∀source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n),
      source.2.card≤Kin → (columnCandidates G left χ F source).card≤C) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin)) ≤ Real.sqrt ((R : ℝ)*C) := by
  apply spectralNorm_schur _ (Nat.cast_nonneg R) (Nat.cast_nonneg C)
  · intro target
    by_cases ht : target.2.card≤Kout
    · exact (masked_pattern_row_le_candidates G left right χ F Kout Kin target).trans
        (by exact_mod_cast hrows target ht)
    · simpa [maskMatrix,ht] using (Nat.cast_nonneg R : (0 : ℝ)≤R)
  · intro source
    by_cases hs : source.2.card≤Kin
    · exact (masked_pattern_column_le_candidates G left right χ F Kout Kin source).trans
        (by exact_mod_cast hcols source hs)
    · simpa [maskMatrix,hs] using (Nat.cast_nonneg C : (0 : ℝ)≤C)

theorem noncritical_signature_card {G : SimpleGraph α} {U V : Finset α}
    (hNI : NoIsolatedInterior G U V) (F : Finset (Sym2 α))
    (hnon : ¬ IsMinimumSeparator G U V (signatureS G U V F)) :
    (signatureR G V F).card+(signatureZ G U F).card ≤
      Fintype.card α-minimumSeparatorSize G U V-1 := by
  have hb := signature_card_bound hNI F
  have hn : (signatureR G V F).card+(signatureZ G U F).card ≠
      Fintype.card α-minimumSeparatorSize G U V :=
    fun he => hnon ((signature_critical_iff hNI F).mp he)
  omega

theorem schur_sqrt_nat_rate (n a b h K : ℕ) :
    Real.sqrt (((n^a*(1+2*K)^h : ℕ) : ℝ) * ((n^b*(1+2*K)^h : ℕ) : ℝ)) =
      (n : ℝ)^(((a+b : ℕ) : ℝ)/2)*(1+2*(K : ℝ))^h := by
  have he : ((n^a*(1+2*K)^h : ℕ) : ℝ) * ((n^b*(1+2*K)^h : ℕ) : ℝ) =
      (n : ℝ)^(a+b)*((1+2*(K : ℝ))^h)^2 := by push_cast; rw [pow_add]; ring
  rw [he,Real.sqrt_mul (by positivity),sqrt_nat_pow _ (by positivity),
    Real.sqrt_sq (by positivity)]

theorem noncritical_rpow_bound {G : SimpleGraph α} {U V : Finset α}
    (hNI : NoIsolatedInterior G U V) (F : Finset (Sym2 α))
    (hnon : ¬ IsMinimumSeparator G U V (signatureS G U V F)) (hn : 0<n) :
    (n : ℝ)^((((signatureR G V F).card+(signatureZ G U F).card : ℕ) : ℝ)/2) ≤
      (n : ℝ)^((((Fintype.card α-minimumSeparatorSize G U V-1 : ℕ)) : ℝ)/2) := by
  have hn1 : (1 : ℝ)≤n := by exact_mod_cast hn
  apply Real.rpow_le_rpow_of_exponent_le hn1
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast noncritical_signature_card hNI F hnon

theorem columnCandidates_eq_admissible (G : SimpleGraph α) (left : Fin r ↪ α)
    (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    columnCandidates G left χ F source =
      GraphPatternAssignmentCount.admissibleAssignments G left χ F source.1 source.2 := by
  ext φ
  simp only [columnCandidates,GraphPatternAssignmentCount.admissibleAssignments,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,ho⟩
    exact ⟨fun i => (congrFun h i).symm,ho⟩
  · rintro ⟨h,ho⟩
    exact ⟨funext (fun i => (h i).symm),ho⟩

theorem columnCandidates_card_le (G : SimpleGraph α) (U : Finset α) (left : Fin r ↪ α)
    (hcover : ∀x∈U,∃i,left i=x) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (source : (Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) :
    (columnCandidates G left χ F source).card ≤
      n^(signatureZ G U F).card*(1+2*source.2.card)^Fintype.card α := by
  rw [columnCandidates_eq_admissible]
  exact GraphPatternAssignmentCount.admissibleAssignments_card_le G U left hcover χ F source.1 source.2

/-- The full Schur bound for an actual graph pattern. Both transition counts
are derived from occupied endpoint labels; no counting bound is a hypothesis. -/
theorem masked_pattern_schur_signature (G : SimpleGraph α) (U V : Finset α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (χ : Fin n → Option α) (F : Finset (Sym2 α)) (Kout Kin K : ℕ)
    (hKout : Kout≤K) (hKin : Kin≤K) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin)) ≤
      (n : ℝ)^((((signatureR G V F).card+(signatureZ G U F).card : ℕ) : ℝ)/2) *
        (1+2*(K : ℝ))^Fintype.card α := by
  have h := masked_pattern_schur_of_candidate_bounds G left right χ F Kout Kin
    (n^(signatureR G V F).card*(1+2*K)^Fintype.card α)
    (n^(signatureZ G U F).card*(1+2*K)^Fintype.card α) ?_ ?_
  · rw [schur_sqrt_nat_rate] at h
    exact h
  · intro target ht
    have hc := columnCandidates_card_le G V right hVr χ (G.edgeFinset\F) target
    rw [signatureZ_complement] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · intro source hs
    exact (columnCandidates_card_le G U left hUl χ F source).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Every nonminimum signature gains one half-power of n, with an explicit
polynomial in the occupation cutoff. -/
theorem masked_noncritical_pattern_norm (G : SimpleGraph α) (U V : Finset α)
    (hNI : NoIsolatedInterior G U V) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (hnon : ¬ IsMinimumSeparator G U V (signatureS G U V F)) (hn : 0<n)
    (Kout Kin K : ℕ) (hKout : Kout≤K) (hKin : Kin≤K) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin)) ≤
      (n : ℝ)^((((Fintype.card α-minimumSeparatorSize G U V-1 : ℕ)) : ℝ)/2) *
        (1+2*(K : ℝ))^Fintype.card α :=
  (masked_pattern_schur_signature G U V left right hUl hVr χ F Kout Kin K hKout hKin).trans
    (mul_le_mul_of_nonneg_right (noncritical_rpow_bound hNI F hnon hn) (by positivity))

end
end GraphMatrices.GraphCriticalPatterns
