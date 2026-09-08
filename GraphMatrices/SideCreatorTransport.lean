import GraphMatrices.CriticalMiddleFactor
import GraphMatrices.SeparatorSideMatrix

set_option backward.isDefEq.respectTransparency false

/-! Exact coordinate transport from the literal critical side registers to the
proved actual-pool side creator. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
open BoundaryCreation GhostEmbedding
variable {α : Type*} [Fintype α] [DecidableEq α] {n r : ℕ}

theorem sum_indicator_eq_subtype {I T : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid T]
    (p : I → Prop) [DecidablePred p] (f : I → T) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

def validScopeAssignmentsEquiv (χ : Fin n → Option α) (tag : α → Fin 4)
    (k : Fin 4) (hk : k ≠ 0) :
    {ψ : Scope tag k → Fin n // ScopeColored χ ψ} ≃
      PartAssignment χ tag 0 × PartAssignment χ tag k where
  toFun ψ := (⟨fun x => ψ.val ⟨x.val, Or.inl x.property⟩,
      fun x => ψ.property ⟨x.val, Or.inl x.property⟩⟩,
    ⟨fun x => ψ.val ⟨x.val, Or.inr x.property⟩,
      fun x => ψ.property ⟨x.val, Or.inr x.property⟩⟩)
  invFun a := ⟨joinPoolScope χ tag k a.1 a.2, joinPoolScope_colored χ tag k a.1 a.2⟩
  left_inv ψ := by
    apply Subtype.ext
    exact (scopeAssignmentsEquiv tag k hk).left_inv ψ.val
  right_inv a := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((scopeAssignmentsEquiv tag k hk).right_inv (a.1.val, a.2.val))
    · exact congrArg Prod.snd ((scopeAssignmentsEquiv tag k hk).right_inv (a.1.val, a.2.val))

def sidePools (G : SimpleGraph α) (U S : Finset α) (χ : Fin n → Option α) :
    Fin n → Option (↥({x : α | x ∈ sideVertices G U S} : Set α)) :=
  restrictPools χ (fun x => x ∈ sideVertices G U S)

def validSideAssignmentsEquiv (G : SimpleGraph α) (U S : Finset α)
    (tag : α → Fin 4) (k : Fin 4) (hk0 : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S) (χ : Fin n → Option α) :
    PoolAssignment (sidePools G U S χ) ≃ PartAssignment χ tag 0 × PartAssignment χ tag k :=
  (Equiv.subtypeEquiv (Equiv.arrowCongr (scopeSideEquiv G U S tag k h0 hk).symm (Equiv.refl _)) (by
    intro ψ
    change (∀ x, sidePools G U S χ (ψ x) = some x) ↔
      ∀ x, χ (ψ (scopeSideEquiv G U S tag k h0 hk x)) = some x.val
    simp only [sidePools, restrictPools_eq_some_iff]
    constructor
    · intro h x
      exact h _
    · intro h x
      exact h ((scopeSideEquiv G U S tag k h0 hk).symm x))).trans
    (validScopeAssignmentsEquiv χ tag k hk0)

def sideOutputRoleEquiv (G : SimpleGraph α) (U S : Finset α) (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x) :
    Fin r ≃ {x // x ∈ sideBoundary G U S U} :=
  Equiv.ofBijective (fun i => ⟨⟨boundary i, boundary_mem_sideVertices (hmem i)⟩,
    (mem_restrictBoundary _ _ _).2 (hmem i)⟩) ⟨by
    intro i j h
    exact boundary.injective (congrArg (fun x : {x // x ∈ sideBoundary G U S U} => x.val.val) h), by
    intro x
    obtain ⟨i, hi⟩ := hcover x.val.val ((mem_restrictBoundary _ _ _).1 x.property)
    exact ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩

def sideInputRoleEquiv (G : SimpleGraph α) (U S : Finset α) (tag : α → Fin 4)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S) : Part tag 0 ≃ {x // x ∈ sideBoundary G U S S} where
  toFun x := ⟨⟨x.val, Finset.mem_union_left _ ((h0 x.val).1 x.property)⟩,
    (mem_restrictBoundary _ _ _).2 ((h0 x.val).1 x.property)⟩
  invFun x := ⟨x.val.val, (h0 x.val.val).2 ((mem_restrictBoundary _ _ _).1 x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pullLabels {I J : Type*} (e : I ≃ J) : (I → Fin n) ↪ (J → Fin n) where
  toFun l := l ∘ e.symm
  inj' := by
    intro a b h
    funext i
    have hi := congrFun h (e i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi

@[simp] theorem pullLabels_apply {I J : Type*} (e : I ≃ J) (l : I → Fin n) (x : J) :
    pullLabels e l x = l (e.symm x) := rfl

def sideOutputIndex (G : SimpleGraph α) (U S : Finset α) (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x) :
    ((Fin r → Fin n) × State (OffDiagonalModel.EdgeCoordinate n)) ↪
      AmbientIndex (E := OffDiagonalModel.EdgeCoordinate n) (sideBoundary G U S U) n :=
  (pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover)).prodMap (Function.Embedding.refl _)

def sideInputIndex (G : SimpleGraph α) (U S : Finset α) (tag : α → Fin 4)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S) (χ : Fin n → Option α) :
    (PartAssignment χ tag 0 × State (OffDiagonalModel.EdgeCoordinate n)) ↪
      AmbientIndex (E := OffDiagonalModel.EdgeCoordinate n) (sideBoundary G U S S) n :=
  (Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    (pullLabels (sideInputRoleEquiv G U S tag h0))).prodMap (Function.Embedding.refl _)

theorem actualEdges_iso {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (e : G ≃g H)
    (φ : β → Fin n) (hφ : Function.Injective φ) :
    actualEdges G (φ ∘ e) (hφ.comp e.injective) Finset.univ =
      GraphWalshTransitions.assignmentEdges H φ := by
  rw [← actualEdges_univ H φ hφ]
  unfold actualEdges
  have he : Finset.univ.image e.mapEdgeSet = Finset.univ := Finset.image_univ_of_surjective e.mapEdgeSet.surjective
  conv_rhs => rw [← he]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro d _
  apply Subtype.ext
  simp only [Function.comp_apply, embeddingEdge_val]
  change d.val.map (φ ∘ e) = (d.val.map e).map φ
  rw [Sym2.map_map]

section Side
variable (G : SimpleGraph α) (U S : Finset α) (tag : α → Fin 4) (k : Fin 4)
  (hk0 : k ≠ 0) (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
  (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S) (χ : Fin n → Option α)

def sideAssignment (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    PoolAssignment (sidePools G U S χ) :=
  (validSideAssignmentsEquiv G U S tag k hk0 h0 hk χ).symm (a, b)

@[simp] theorem sideAssignment_apply (a : PartAssignment χ tag 0)
    (b : PartAssignment χ tag k) (x : {x // x ∈ sideVertices G U S}) :
    (sideAssignment G U S tag k hk0 h0 hk χ a b).val x =
      joinPoolScope χ tag k a b ((scopeSideEquiv G U S tag k h0 hk).symm x) := rfl

theorem sideEdges_eq_sideAssignment (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    sideEdges G tag k χ a b = GraphWalshTransitions.assignmentEdges (sideGraph G U S)
      (sideAssignment G U S tag k hk0 h0 hk χ a b).val := by
  let e := scopeSideIso G U S tag k h0 hk hk0
  let ψ := sideAssignment G U S tag k hk0 h0 hk χ a b
  have hp : ψ.val ∘ e = joinPoolScope χ tag k a b := by
    funext x
    exact congrArg (joinPoolScope χ tag k a b)
      ((scopeSideEquiv G U S tag k h0 hk).symm_apply_apply x)
  have h := actualEdges_iso (partGraph G tag k) (sideGraph G U S) e ψ.val
    (PoolPrimitive.poolAllowed_injective _ _ ψ.property)
  simpa only [hp, sideEdges, scopeEdges, ψ] using h

theorem sideAssignment_input (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    boundaryLabels (sideBoundary G U S S)
      (sideAssignment G U S tag k hk0 h0 hk χ a b).val =
      pullLabels (sideInputRoleEquiv G U S tag h0) a.val := by
  funext z
  have hz : tag z.val.val = 0 := (h0 z.val.val).2 ((mem_restrictBoundary _ _ _).1 z.property)
  change joinScope tag k a.val b.val ⟨z.val.val, _⟩ = a.val ⟨z.val.val, hz⟩
  exact dif_pos hz

theorem sideAssignment_output (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    boundaryLabels (sideBoundary G U S U)
      (sideAssignment G U S tag k hk0 h0 hk χ a b).val =
      pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover)
        (scopeLabel tag k boundary hb χ a b) := by
  funext z
  obtain ⟨i, rfl⟩ := (sideOutputRoleEquiv G U S boundary hmem hcover).surjective z
  change (sideAssignment G U S tag k hk0 h0 hk χ a b).val
      ((sideOutputRoleEquiv G U S boundary hmem hcover i).val) =
    (pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover)
      (scopeLabel tag k boundary hb χ a b)) (sideOutputRoleEquiv G U S boundary hmem hcover i)
  rw [pullLabels_apply, Equiv.symm_apply_apply]
  rfl

def actualSideCreator :=
  realCreator (graphIncident (sideGraph G U S)) (sideBoundary G U S S) (sideBoundary G U S U)
    (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
    (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ))
    (PoolPrimitive.PoolAllowed (sidePools G U S χ))

theorem realAtom_sideAssignment (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    (realAtom (graphIncident (sideGraph G U S)) (sideBoundary G U S S) (sideBoundary G U S U)
      (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
      (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ))
      (sideAssignment G U S tag k hk0 h0 hk χ a b).val).submatrix
        (sideOutputIndex G U S boundary hmem hcover) (sideInputIndex G U S tag h0 χ) =
      registerAtom (scopeLabel tag k boundary hb χ a b) a (creationAtom (sideEdges G tag k χ a b)) := by
  ext target source
  simp only [Matrix.submatrix_apply, realAtom, registerAtom_apply]
  rw [PoolPrimitive.realEdges_eq_assignmentEdges (sideGraph G U S) (sidePools G U S χ) _
    (sideAssignment G U S tag k hk0 h0 hk χ a b).property,
    sideAssignment_input G U S tag k hk0 h0 hk χ,
    sideAssignment_output G U S tag k hk0 h0 hk χ boundary hmem hcover hb,
    ← sideEdges_eq_sideAssignment G U S tag k hk0 h0 hk χ]
  change (if pullLabels (sideInputRoleEquiv G U S tag h0) source.1.val =
      pullLabels (sideInputRoleEquiv G U S tag h0) a.val ∧
      pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover) target.1 =
        pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover)
          (scopeLabel tag k boundary hb χ a b)
    then creationAtom (sideEdges G tag k χ a b) target.2 source.2 else 0) = _
  simp only [(pullLabels (sideInputRoleEquiv G U S tag h0)).injective.eq_iff,
    (pullLabels (sideOutputRoleEquiv G U S boundary hmem hcover)).injective.eq_iff,
    Subtype.val_inj, and_comm]

theorem actualSideCreator_sum :
    actualSideCreator G U S χ =
      ∑ φ : PoolAssignment (sidePools G U S χ),
        realAtom (graphIncident (sideGraph G U S)) (sideBoundary G U S S) (sideBoundary G U S U)
          (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
          (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ)) φ.val := by
  unfold actualSideCreator realCreator
  let : DecidablePred (PoolPrimitive.PoolAllowed (sidePools G U S χ)) :=
    fun _ => Classical.propDecidable _
  have hs := sum_indicator_eq_subtype (PoolPrimitive.PoolAllowed (sidePools G U S χ))
    (fun φ => realAtom (graphIncident (sideGraph G U S)) (sideBoundary G U S S) (sideBoundary G U S U)
      (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
      (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ)) φ)
  exact hs

include hk0 hk in
/-- The exact literal side register is a coordinate submatrix of the actual
side creator; invalid separator labels are omitted without changing entries. -/
theorem registerSide_eq_actualSideCreator (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k) :
    registerSide (scopeLabel tag k boundary hb χ) (sideEdges G tag k χ) =
      (actualSideCreator G U S χ).submatrix (sideOutputIndex G U S boundary hmem hcover)
        (sideInputIndex G U S tag h0 χ) := by
  rw [actualSideCreator_sum]
  have he := (validSideAssignmentsEquiv G U S tag k hk0 h0 hk χ).symm.sum_comp
    (fun φ => realAtom (graphIncident (sideGraph G U S)) (sideBoundary G U S S) (sideBoundary G U S U)
      (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
      (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ)) φ.val)
  rw [← he, Fintype.sum_prod_type]
  ext target source
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  simp only [registerSide, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun M => M target source)
    (realAtom_sideAssignment G U S tag k hk0 h0 hk χ boundary hmem hcover hb a b).symm

def sideInputBoundedIndex (K : ℕ) :
    {x : PartAssignment χ tag 0 × State (OffDiagonalModel.EdgeCoordinate n) // x.2.card ≤ K} ↪
      {x : AmbientIndex (E := OffDiagonalModel.EdgeCoordinate n) (sideBoundary G U S S) n //
        x.2.card ≤ K} where
  toFun x := ⟨sideInputIndex G U S tag h0 χ x.val, x.property⟩
  inj' := by
    intro x y h
    exact Subtype.ext ((sideInputIndex G U S tag h0 χ).injective (congrArg Subtype.val h))

include hk0 hk in
theorem bounded_registerSide_eq_actualSideCreator (boundary : Fin r ↪ α)
    (hmem : ∀ i, boundary i ∈ U) (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k) (K : ℕ) :
    (registerSide (scopeLabel tag k boundary hb χ) (sideEdges G tag k χ)).submatrix id
      (Subtype.val : {x : PartAssignment χ tag 0 × State (OffDiagonalModel.EdgeCoordinate n) //
        x.2.card ≤ K} → _) =
    (boundedRealCreator (graphIncident (sideGraph G U S)) (sideBoundary G U S S)
      (sideBoundary G U S U) (PoolPrimitive.Good (sideGraph G U S) (sidePools G U S χ))
      (PoolPrimitive.embedding (sideGraph G U S) (sidePools G U S χ))
      (PoolPrimitive.PoolAllowed (sidePools G U S χ)) K).submatrix
        (sideOutputIndex G U S boundary hmem hcover) (sideInputBoundedIndex G U S tag h0 χ K) := by
  rw [registerSide_eq_actualSideCreator G U S tag k hk0 h0 hk χ boundary hmem hcover hb]
  rfl

include hk0 hk h0 in
/-- The actual critical side-register bound, with the sharp leading power and
one old-support saving in the Gram overlap term. -/
theorem actual_registerSide_norm_sq_le {V : Finset α} (hS : IsMinimumSeparator G U V S)
    (boundary : Fin r ↪ α) (hmem : ∀ i, boundary i ∈ U)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k) (K : ℕ) :
    spectralNorm ((registerSide (scopeLabel tag k boundary hb χ) (sideEdges G tag k χ)).submatrix id
      (Subtype.val : {x : PartAssignment χ tag 0 × State (OffDiagonalModel.EdgeCoordinate n) //
        x.2.card ≤ K} → _)) ^ 2 ≤
      (n ^ (sideInterior G U S).card + (sideInterior G U S).card * n ^ ((sideInterior G U S).card - 1) *
        (1 + 2 * K) ^ ((sideVertices G U S).card + 1) : ℕ) := by
  rw [bounded_registerSide_eq_actualSideCreator G U S tag k hk0 h0 hk χ boundary hmem hcover hb K]
  apply (pow_le_pow_left₀ (spectralNorm_nonneg _)
    (spectralNorm_submatrix_le _ (sideOutputIndex G U S boundary hmem hcover)
      (sideInputBoundedIndex G U S tag h0 χ K)) 2).trans
  have h := PoolPrimitive.actual_pool_sideCreator_norm_sq_le (sideGraph G U S)
    (sideBoundary G U S S) (sideBoundary G U S U) (sideGraph_minimum_separator hS).symm
    (sideGraph_no_floating G U S) n (sidePools G U S χ) K
  have hcardV : Fintype.card {x : α // x ∈ sideVertices G U S} = (sideVertices G U S).card :=
    Fintype.card_of_finset' (sideVertices G U S) (fun _ => Iff.rfl)
  have hcardS : (sideBoundary G U S S).card = S.card :=
    card_restrictBoundary Finset.subset_union_left
  have hell := sideGraph_interior_card G U S
  rw [hcardV, hcardS] at hell
  have hcardV' : Fintype.card (↥({x : α | x ∈ sideVertices G U S} : Set α)) =
      (sideVertices G U S).card :=
    Fintype.card_of_finset' (sideVertices G U S) (fun _ => Iff.rfl)
  rw [hcardV', hcardS, hell] at h
  exact h

end Side

end
end GraphMatrices.GraphCriticalPatterns
