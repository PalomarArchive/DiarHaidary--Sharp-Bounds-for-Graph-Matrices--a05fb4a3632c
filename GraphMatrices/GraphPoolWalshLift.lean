import GraphMatrices.GraphOccupationSchur
import GraphMatrices.UnrootedPoolScalar

/-! The actual colored Walsh multiplication matrix is the exact sum of graph occupation patterns. -/

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open OffDiagonalModel GraphWalshTransitions
open scoped Classical BigOperators symmDiff
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {E D : Type*} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]

theorem image_inter_eq_filter_image (e : D ↪ E) (Ω : Finset E) :
    Finset.univ.image e ∩ Ω = (Finset.univ.filter (fun d => e d∈Ω)).image e := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨d,rfl⟩,hd⟩
    exact ⟨d,hd,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨d,rfl⟩,hd⟩

theorem sum_embedded_patterns (e : D ↪ E) (target source : State E) :
    (∑ F : Finset D,patternAtom (Finset.univ.image e) (F.image e) target source) =
      if target=Finset.univ.image e ∆ source then 1 else 0 := by
  have hf (F : Finset D) : F.image e ⊆ Finset.univ.image e := Finset.image_mono _ (Finset.subset_univ _)
  simp_rw [patternAtom_apply _ _ _ _ (hf _),image_inter_eq_filter_image e source,
    Finset.image_inj e.injective]
  by_cases ht : target=Finset.univ.image e ∆ source <;> simp [ht,eq_comm]

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def patternCode (G : SimpleGraph α) (F : Finset G.edgeSet) : Finset (Sym2 α) :=
  F.map (Function.Embedding.subtype _)

theorem patternCode_subset (G : SimpleGraph α) (F : Finset G.edgeSet) : patternCode G F⊆G.edgeFinset := by
  intro e he
  obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp he
  exact SimpleGraph.mem_edgeFinset.mpr d.property

theorem abstractPattern_code (G : SimpleGraph α) (F : Finset G.edgeSet) :
    abstractPattern G (patternCode G F)=F := by
  ext e
  simp [abstractPattern,patternCode]

def poolBoundaryCoefficient (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (φ : PoolAssignment χ) : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  Matrix.single (fun i => φ.val (left i)) (fun j => φ.val (right j)) 1

theorem poolSignGraphMatrix_walsh_expansion (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (σ : EdgeCoordinate n → Bool) :
    poolSignGraphMatrix G left right χ σ =
      ∑φ : PoolAssignment χ, Walsh.character (assignmentEdges G φ.val) σ • poolBoundaryCoefficient left right χ φ := by
  ext row col
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  unfold poolSignGraphMatrix poolGraphMatrix
  have hterm (φ : α → Fin n) :
      (if Compatible left right row col φ ∧ PoolColored χ φ then
        shapeMonomial G (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric φ else 0) =
      if PoolColored χ φ then
        Walsh.character (assignmentEdges G φ) σ * Matrix.single (fun i => φ (left i)) (fun j => φ (right j)) (1 : ℝ) row col else 0 := by
    by_cases hp : PoolColored χ φ
    · have hinj := ColoredSecondMoment.poolColored_injective χ φ hp
      have hL : (∀i,φ (left i)=row i) ↔ row=(fun i => φ (left i)) := by
        constructor
        · intro h; funext i; exact (h i).symm
        · intro h; exact fun i => (congrFun h i).symm
      have hR : (∀j,φ (right j)=col j) ↔ col=(fun j => φ (right j)) := by
        constructor
        · intro h; funext i; exact (h i).symm
        · intro h; exact fun i => (congrFun h i).symm
      simp only [Compatible,hp,hinj,true_and,and_true,hL,hR,if_true]
      rw [shapeMonomial_eq_character G φ hinj σ]
      simp [Matrix.single,mul_ite,eq_comm]
    · simp [hp]
  simp_rw [hterm]
  rw [UnrootedPoolScalar.sum_valid_eq]
  rfl

/-- Forward U-to-V occupation convention: the corresponding colored matrix
has output rows V and input columns U. -/
theorem poolForward_walsh_expansion (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (σ : EdgeCoordinate n → Bool) :
    (poolSignGraphMatrix G left right χ σ).transpose =
      ∑φ : PoolAssignment χ, Walsh.character (assignmentEdges G φ.val) σ •
        (poolBoundaryCoefficient left right χ φ).transpose := by
  rw [poolSignGraphMatrix_walsh_expansion,Matrix.transpose_sum]
  simp only [Matrix.transpose_smul]

theorem sum_poolPatternOperator_entry (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (target : (Fin s → Fin n) × State (EdgeCoordinate n))
    (source : (Fin r → Fin n) × State (EdgeCoordinate n)) :
    (∑F : Finset G.edgeSet,poolPatternOperator G left right χ (patternCode G F)) target source =
      ∑φ : PoolAssignment χ, if target.2=assignmentEdges G φ.val ∆ source.2 then
        (poolBoundaryCoefficient left right χ φ).transpose target.1 source.1 else 0 := by
  simp only [poolPatternOperator,Matrix.sum_apply,abstractPattern_code]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  simp only [registerAtom_apply]
  by_cases hb : target.1=(fun i => φ.val (right i)) ∧ source.1=(fun i => φ.val (left i))
  · simp only [hb.1,hb.2,and_self,if_true]
    rw [←actualEdges_univ G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property)]
    unfold actualEdges
    rw [sum_embedded_patterns]
    simp [poolBoundaryCoefficient,Matrix.single,hb.1,hb.2]
  · simp only [hb,if_false,Finset.sum_const_zero]
    simp_all [poolBoundaryCoefficient,Matrix.single,eq_comm,and_comm]

theorem colored_forward_lift_eq_sum_patterns (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) :
    (Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
      (fun σ => (poolSignGraphMatrix G left right χ σ).transpose) =
      ∑F : Finset G.edgeSet,poolPatternOperator G left right χ (patternCode G F) := by
  have he := funext (poolForward_walsh_expansion G left right χ)
  rw [he]
  ext target source
  rw [Walsh.rectangular_lift_sum_characters,sum_poolPatternOperator_entry]

theorem pattern_index_card (G : SimpleGraph α) :
    Fintype.card (Finset G.edgeSet)=2^shapeEdgeCount G := by
  rw [Fintype.card_finset]
  congr 1
  exact SimpleGraph.card_edgeSet (G := G)

theorem maskMatrix_sum {J I O : Type*} [Fintype J] (A : J→Matrix O I ℝ)
    (pr : O→Prop) (pc : I→Prop) :
    maskMatrix (∑j,A j) pr pc = ∑j,maskMatrix (A j) pr pc := by
  ext i k
  simp only [maskMatrix,Matrix.sum_apply]
  split_ifs <;> simp

theorem colored_lift_cutoff_norm_le_sum_patterns (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (Kout Kin : ℕ) :
    spectralNorm (maskMatrix
      ((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
        (fun σ => (poolSignGraphMatrix G left right χ σ).transpose))
      (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin)) ≤
      ∑F : Finset G.edgeSet,spectralNorm (maskMatrix
        (poolPatternOperator G left right χ (patternCode G F))
        (fun t => t.2.card≤Kout) (fun s => s.2.card≤Kin)) := by
  rw [colored_forward_lift_eq_sum_patterns,maskMatrix_sum]
  open scoped Matrix.Norms.L2Operator in
    simpa only [spectralNorm_eq_l2Operator] using norm_sum_le _ _

end
end GraphMatrices.GraphCriticalPatterns
