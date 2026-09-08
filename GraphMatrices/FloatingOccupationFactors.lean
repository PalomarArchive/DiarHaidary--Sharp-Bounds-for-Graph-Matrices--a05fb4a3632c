import GraphMatrices.RootedComponentPrimitive
import GraphMatrices.GraphOccupationFactorization
import GraphMatrices.OrderedOccupationProducts
import GraphMatrices.FloatingDiagonalFactorization
import GraphMatrices.ComponentFieldScalarIdentity

/-! Actual floating-component occupation factors and their critical orientations. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm OccupationCreation OccupationCreation.Colored
open FloatingComponentScalar
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def componentAbstractEdges (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) : Finset G.edgeSet :=
  Finset.univ.image (fun d : EdgeRole G U V S C => d.val)

theorem componentAbstractEdges_disjoint (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) (C D : FloatingComponent G U V S) (hne : C ≠ D) :
    Disjoint (componentAbstractEdges G U V S C) (componentAbstractEdges G U V S D) := by
  rw [Finset.disjoint_left]
  intro e heC heD
  obtain ⟨c, _, hc⟩ := Finset.mem_image.1 heC
  obtain ⟨d, _, hd⟩ := Finset.mem_image.1 heD
  let c' := (ComponentFieldScalarIdentity.edgeEquiv G U V S C hS).symm c
  let d' := (ComponentFieldScalarIdentity.edgeEquiv G U V S D hS).symm d
  have hc' : ComponentFieldScalarIdentity.fiberEdgeToRole G U V S C c' = c :=
    (ComponentFieldScalarIdentity.edgeEquiv G U V S C hS).apply_symm_apply c
  have hd' : ComponentFieldScalarIdentity.fiberEdgeToRole G U V S D d' = d :=
    (ComponentFieldScalarIdentity.edgeEquiv G U V S D hS).apply_symm_apply d
  have he : c'.val = d'.val := by
    apply ComponentFieldScalarIdentity.originalEdge_injective G U V S
    exact (congrArg Subtype.val hc').trans (hc.trans hd.symm) |>.trans (congrArg Subtype.val hd').symm
  exact hne (c'.property.symm.trans ((congrArg (floatingEdgeOwner G U V S) he).trans d'.property))

theorem componentAbstractEdges_union (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) :
    Finset.univ.biUnion (componentAbstractEdges G U V S) =
      partEdges G (separatorTag G U V S) 3 := by
  ext e
  constructor
  · intro he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.1 he
    obtain ⟨d, _, hde⟩ := Finset.mem_image.1 heC
    subst e
    exact (mem_partEdges _ _ _ _).2
      (ComponentFieldScalarIdentity.edgeClass_three_of_interior G U V S C d)
  · intro he
    rw [← partEdgeEmbedding_image G _ (separatorTag_aligned hS) 3] at he
    obtain ⟨d, _, hde⟩ := Finset.mem_image.1 he
    let C := floatingEdgeOwner G U V S d
    let c : EdgeRole G U V S C :=
      ComponentFieldScalarIdentity.fiberEdgeToRole G U V S C ⟨d, rfl⟩
    refine Finset.mem_biUnion.2 ⟨C, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, hde⟩

theorem edge_mem_of_incident_R (G : SimpleGraph α) (V : Finset α) (F : Finset (Sym2 α))
    (e : G.edgeSet) (x : α) (hx : x ∈ e.val) (hR : x ∈ signatureR G V F) : e.val ∈ F := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := he
    obtain hxU | hxV := Sym2.mem_iff.1 hx
    · simpa only [hxU] using ((mem_signatureR G V F x).1 hR).2 v (by simpa only [hxU] using hadj)
    · simpa only [hxV, Sym2.eq_swap] using
        ((mem_signatureR G V F x).1 hR).2 u (by simpa only [hxV] using hadj.symm)

theorem edge_not_mem_of_incident_Z (G : SimpleGraph α) (U : Finset α) (F : Finset (Sym2 α))
    (e : G.edgeSet) (x : α) (hx : x ∈ e.val) (hZ : x ∈ signatureZ G U F) : e.val ∉ F := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := he
    obtain hxU | hxV := Sym2.mem_iff.1 hx
    · simpa only [hxU] using ((mem_signatureZ G U F x).1 hZ).2 v (by simpa only [hxU] using hadj)
    · simpa only [hxV, Sym2.eq_swap] using
        ((mem_signatureZ G U F x).1 hZ).2 u (by simpa only [hxV] using hadj.symm)

def ComponentRemoved (G : SimpleGraph α) (U V : Finset α) (F : Finset (Sym2 α))
    (C : FloatingComponent G U V (signatureS G U V F)) : Prop :=
  ∀ x ∈ C.val.supp, x.val ∈ signatureR G V F

/-- Every edge touching a floating component has its component's same extreme
occupation status. There is no independently assumed orientation. -/
theorem componentEdge_mem_pattern_iff (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (d : EdgeRole G U V (signatureS G U V F) C) :
    d.val.val ∈ F ↔ ComponentRemoved G U V F C := by
  obtain ⟨x, hx⟩ := d.property
  constructor
  · intro hdF
    obtain hR | hZ := signature_component_monochromatic G U V F C.val
    · exact hR
    · exact False.elim ((edge_not_mem_of_incident_Z G U F d.val _ hx
        (hZ x.val x.property)) hdF)
  · intro hR
    exact edge_mem_of_incident_R G V F d.val _ hx (hR x.val x.property)

abbrev ComponentAssignment (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (χ : Fin n → Option α) :=
  {ψ : Interior G U V S C → Fin n // ∀ x, χ (ψ x) = some (role G U V S C x)}

def componentAssignmentEquiv (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (χ : Fin n → Option α) :
    {ψ : {x : Part (separatorTag G U V S) 3 // floatingComponentOf G U V S x = C} → Fin n //
      ∀ x, χ (ψ x) = some x.val.val} ≃ ComponentAssignment G U V S C χ where
  toFun ψ := ⟨fun x => ψ.val ((floatingFiberEquiv G U V S C).symm x),
    fun x => ψ.property ((floatingFiberEquiv G U V S C).symm x)⟩
  invFun ψ := ⟨fun x => ψ.val (floatingFiberEquiv G U V S C x),
    fun x => ψ.property (floatingFiberEquiv G U V S C x)⟩
  left_inv ψ := by
    apply Subtype.ext
    funext x
    exact congrArg ψ.val ((floatingFiberEquiv G U V S C).symm_apply_apply x)
  right_inv ψ := by
    apply Subtype.ext
    funext x
    exact congrArg ψ.val ((floatingFiberEquiv G U V S C).apply_symm_apply x)

def floatingAssignmentEquiv (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) :
    PartAssignment χ (separatorTag G U V S) 3 ≃
      ∀ C : FloatingComponent G U V S, ComponentAssignment G U V S C χ :=
  (validFiberAssignmentsEquiv (floatingComponentOf G U V S)
    (fun x i => χ i = some x.val)).trans
    (Equiv.piCongrRight (fun C => componentAssignmentEquiv G U V S C χ))

@[simp] theorem floatingAssignmentEquiv_apply (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (b : PartAssignment χ (separatorTag G U V S) 3)
    (C : FloatingComponent G U V S) (x : Interior G U V S C) :
    (floatingAssignmentEquiv G U V S χ b C).val x =
      b.val (ComponentFieldScalarIdentity.interiorPart G U V S C x) := rfl

def componentEdges (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (χ : Fin n → Option α)
    (ρ : RootedComponentPrimitive.RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z) = some z.val) (ψ : ComponentAssignment G U V S C χ) :
    Finset (OffDiagonalModel.EdgeCoordinate n) :=
  GhostEmbedding.realEdges
    (RootedComponentPrimitive.Good G U V S C χ (fun _ => Function.Embedding.refl _))
    (RootedComponentPrimitive.embedding G U V S C χ (fun _ => Function.Embedding.refl _) ρ hρ)
    (edges (incident G U V S C) ψ.val)

theorem componentEdges_eq_image (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (χ : Fin n → Option α)
    (ρ : RootedComponentPrimitive.RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z) = some z.val) (ψ : ComponentAssignment G U V S C χ)
    (φ : α → Fin n) (hφ : Function.Injective φ)
    (hinterior : ∀ x, φ (role G U V S C x) = ψ.val x) (hroot : ∀ z, φ z.val = ρ z) :
    componentEdges G U V S C χ ρ hρ ψ =
      Finset.univ.image (fun d : EdgeRole G U V S C => embeddingEdge G φ hφ d.val) := by
  ext e
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨d, _, hd⟩ := Finset.mem_image.1 (Finset.mem_subtype.1 hp)
    refine Finset.mem_image.2 ⟨d, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    have hp' : p.val = primitive (incident G U V S C) ψ.val d := hd.symm
    have hgood := RootedComponentPrimitive.primitive_good_of_pool_labels G U V S C χ
      (fun _ => Function.Embedding.refl _) ψ.val ψ.property d
    have hpEq : p = ⟨primitive (incident G U V S C) ψ.val d, hgood⟩ := Subtype.ext hp'
    rw [hpEq]
    exact (RootedComponentPrimitive.embedding_primitive_val G U V S C χ
      (fun _ => Function.Embedding.refl _) ρ hρ ψ.val ψ.property φ hinterior hroot d).symm
  · intro he
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 he
    have hgood := RootedComponentPrimitive.primitive_good_of_pool_labels G U V S C χ
      (fun _ => Function.Embedding.refl _) ψ.val ψ.property d
    refine Finset.mem_image.2 ⟨⟨primitive (incident G U V S C) ψ.val d, hgood⟩, ?_, ?_⟩
    · exact Finset.mem_subtype.2 (Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩)
    · apply Subtype.ext
      exact RootedComponentPrimitive.embedding_primitive_val G U V S C χ
        (fun _ => Function.Embedding.refl _) ρ hρ ψ.val ψ.property φ hinterior hroot d

theorem componentEdges_eq_scopeImage (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) (C : FloatingComponent G U V S) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V S) 0)
    (b : PartAssignment χ (separatorTag G U V S) 3) :
    componentEdges G U V S C χ (ComponentFieldScalarIdentity.rootLabels G U V S a.val)
      (fun z => a.property ⟨z.val, (separatorTag_zero G U V S z.val).2 z.property⟩)
      (floatingAssignmentEquiv G U V S χ b C) =
      Finset.univ.image (fun d : ComponentFieldScalarIdentity.EdgeFiber G U V S C =>
        embeddingEdge (partGraph G (separatorTag G U V S) 3)
          (joinPoolScope χ (separatorTag G U V S) 3 a b)
          (scopeColored_injective χ _ 3 _ (joinPoolScope_colored χ _ 3 a b)) d.val) := by
  let tag := separatorTag G U V S
  let ψ := floatingAssignmentEquiv G U V S χ b C
  let σ := joinPoolScope χ tag 3 a b
  let φ : α → Fin n := fun y => if hy : tag y = 0 ∨ tag y = 3 then σ ⟨y, hy⟩
    else ψ.val (Classical.choice (interiorNonempty G U V S C))
  have hscope (x : Scope tag 3) : φ x.val = σ x := by
    dsimp only [φ]
    rw [dif_pos x.property]
  have hi (x : Interior G U V S C) : φ (role G U V S C x) = ψ.val x := by
    let x' := ComponentFieldScalarIdentity.interiorPart G U V S C x
    have hx3 : tag x'.val = 3 := x'.property
    rw [show role G U V S C x = x'.val from rfl, hscope ⟨x'.val, Or.inr hx3⟩]
    change joinPoolScope χ tag 3 a b ⟨x'.val, Or.inr hx3⟩ = _
    simp only [joinPoolScope, joinScope, hx3, Fin.reduceEq, dite_false]
    rfl
  have hr (z : {z // z ∈ S}) :
      φ z.val = ComponentFieldScalarIdentity.rootLabels G U V S a.val z := by
    have hz0 : tag z.val = 0 := (separatorTag_zero G U V S z.val).2 z.property
    rw [hscope ⟨z.val, Or.inl hz0⟩]
    change joinPoolScope χ tag 3 a b ⟨z.val, Or.inl hz0⟩ = _
    simp only [joinPoolScope, joinScope, hz0, dite_true]
    rfl
  unfold componentEdges edges
  rw [GhostEmbedding.realEdges_image _ _ _
    (RootedComponentPrimitive.primitive_good_of_pool_labels G U V S C χ
      (fun _ => Function.Embedding.refl _) ψ.val ψ.property)]
  rw [← Finset.image_univ_of_surjective
    (ComponentFieldScalarIdentity.edgeEquiv G U V S C hS).surjective, Finset.image_image]
  apply Finset.image_congr
  intro d _
  apply Subtype.ext
  dsimp only [Function.comp_apply]
  calc
    _ = ((ComponentFieldScalarIdentity.edgeEquiv G U V S C hS) d).val.val.map φ := by
      exact RootedComponentPrimitive.embedding_primitive_val G U V S C χ
        (fun _ => Function.Embedding.refl _) _ _ ψ.val ψ.property φ hi hr _
    _ = _ := by
      change (d.val.val.map Subtype.val).map φ = d.val.val.map σ
      rw [Sym2.map_map]
      apply Sym2.map_congr
      intro x _
      exact hscope x

theorem componentEdges_disjoint (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) (C D : FloatingComponent G U V S) (hne : C ≠ D)
    (χ : Fin n → Option α) (ρ : RootedComponentPrimitive.RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z) = some z.val)
    (ψ : ComponentAssignment G U V S C χ) (η : ComponentAssignment G U V S D χ) :
    Disjoint (componentEdges G U V S C χ ρ hρ ψ) (componentEdges G U V S D χ ρ hρ η) := by
  rw [Finset.disjoint_left]
  intro e heC heD
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 heC
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 heD
  have hpq := hpe.trans hqe.symm
  change PoolPrimitive.embedding G χ
      ⟨RootedComponentPrimitive.fullPrimitive G U V S C (fun _ => Function.Embedding.refl _) ρ p.val, _⟩ =
    PoolPrimitive.embedding G χ
      ⟨RootedComponentPrimitive.fullPrimitive G U V S D (fun _ => Function.Embedding.refl _) ρ q.val, _⟩ at hpq
  have hd := congrArg (fun t => t.val.1) ((PoolPrimitive.embedding G χ).injective hpq)
  change p.val.1.val = q.val.1.val at hd
  exact Finset.disjoint_left.1 (componentAbstractEdges_disjoint G U V S hS C D hne)
    (Finset.mem_image.2 ⟨p.val.1, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.2 ⟨q.val.1, Finset.mem_univ _, hd.symm⟩)

theorem componentEdges_union (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V S) 0)
    (b : PartAssignment χ (separatorTag G U V S) 3) :
    Finset.univ.biUnion (fun C =>
      componentEdges G U V S C χ (ComponentFieldScalarIdentity.rootLabels G U V S a.val)
        (fun z => a.property ⟨z.val, (separatorTag_zero G U V S z.val).2 z.property⟩)
        (floatingAssignmentEquiv G U V S χ b C)) =
      sideEdges G (separatorTag G U V S) 3 χ a b := by
  simp_rw [componentEdges_eq_scopeImage G U V S hS]
  unfold sideEdges scopeEdges actualEdges
  ext e
  constructor
  · intro he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.1 he
    obtain ⟨d, _, hde⟩ := Finset.mem_image.1 heC
    exact Finset.mem_image.2 ⟨d.val, Finset.mem_univ _, hde⟩
  · intro he
    obtain ⟨d, _, hde⟩ := Finset.mem_image.1 he
    exact Finset.mem_biUnion.2 ⟨floatingEdgeOwner G U V S d, Finset.mem_univ _,
      Finset.mem_image.2 ⟨⟨d, rfl⟩, Finset.mem_univ _, hde⟩⟩

theorem componentEdges_pattern_test (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0)
    (b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3)
    (e : OffDiagonalModel.EdgeCoordinate n)
    (he : e ∈ componentEdges G U V (signatureS G U V F) C χ
      (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
      (fun z => a.property ⟨z.val, (separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩)
      (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C)) :
    (∃ d ∈ F, poolPair χ e.val = some d) ↔ ComponentRemoved G U V F C := by
  rw [componentEdges_eq_scopeImage G U V _ (signature_separator G U V F)] at he
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 he
  rw [embeddingEdge_val, poolPair_map_scoped χ _ Subtype.val
    (joinPoolScope_colored χ _ 3 a b)]
  have htest := componentEdge_mem_pattern_iff G U V F C
    (ComponentFieldScalarIdentity.fiberEdgeToRole G U V (signatureS G U V F) C d)
  change (d.val.val.map Subtype.val ∈ F) ↔ ComponentRemoved G U V F C at htest
  change (∃ e ∈ F, some (d.val.val.map Subtype.val) = some e) ↔ _
  simpa only [Option.some.injEq, exists_eq_right'] using htest

theorem filterPattern_componentEdges (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (C : FloatingComponent G U V (signatureS G U V F))
    (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0)
    (b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3) :
    let A := componentEdges G U V (signatureS G U V F) C χ
      (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
      (fun z => a.property ⟨z.val, (separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩)
      (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C)
    filterPattern χ F A = if ComponentRemoved G U V F C then A else ∅ := by
  dsimp only
  ext e
  simp only [filterPattern, Finset.mem_filter]
  by_cases hC : ComponentRemoved G U V F C
  · simp only [hC, if_true]
    exact ⟨fun h => h.1, fun he => ⟨he, (componentEdges_pattern_test G U V F C χ a b e he).2 hC⟩⟩
  · simp only [hC, if_false, Finset.notMem_empty, iff_false, not_and]
    intro he ht
    exact hC ((componentEdges_pattern_test G U V F C χ a b e he).1 ht)

def componentFactor (G : SimpleGraph α) (U V : Finset α) (F : Finset (Sym2 α))
    (C : FloatingComponent G U V (signatureS G U V F)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    Matrix (State (OffDiagonalModel.EdgeCoordinate n)) (State (OffDiagonalModel.EdgeCoordinate n)) ℝ :=
  ∑ ψ : ComponentAssignment G U V (signatureS G U V F) C χ,
    if ComponentRemoved G U V F C then
      annihilationAtom (componentEdges G U V (signatureS G U V F) C χ
        (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
        (fun z => a.property ⟨z.val, (separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩) ψ)
    else creationAtom (componentEdges G U V (signatureS G U V F) C χ
      (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
      (fun z => a.property ⟨z.val, (separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩) ψ)

/-- Every floating factor is an actual connected creator or its transpose.
Their finite product equals the entire floating occupied-pattern operator. -/
theorem floating_pattern_sum_factorization (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    (∑ b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3,
      CriticalFactorization.patternAtom
        (sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b)
        (filterPattern χ F (sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b))) =
      CriticalFactorization.finiteProduct (fun C => componentFactor G U V F C χ a) := by

  let A := fun C (ψ : ComponentAssignment G U V (signatureS G U V F) C χ) =>
    componentEdges G U V (signatureS G U V F) C χ (ComponentFieldScalarIdentity.rootLabels G U V (signatureS G U V F) a.val)
      (fun z => a.property ⟨z.val, (separatorTag_zero G U V (signatureS G U V F) z.val).2 z.property⟩) ψ
  let Q := fun C (ψ : ComponentAssignment G U V (signatureS G U V F) C χ) =>
    if ComponentRemoved G U V F C then A C ψ else ∅
  have hQ : ∀ C ψ, Q C ψ ⊆ A C ψ := by
    intro C ψ
    dsimp only [Q]
    split_ifs <;> simp
  have hd : ∀ C D, C ≠ D → ∀ ψ η, Disjoint (A C ψ) (A D η) := by
    intro C D hne ψ η
    exact componentEdges_disjoint G U V (signatureS G U V F) (signature_separator G U V F) C D hne χ _ _ ψ η
  have hp := CriticalFactorization.finite_sum_pattern_product
    (fun C => ComponentAssignment G U V (signatureS G U V F) C χ) A Q hd hQ
  have hfactor (C) :
      (∑ ψ, CriticalFactorization.patternAtom (A C ψ) (Q C ψ)) = componentFactor G U V F C χ a := by
    unfold componentFactor
    apply Finset.sum_congr rfl
    intro ψ _
    dsimp only [Q]
    split_ifs <;> simp only [CriticalFactorization.patternAtom_full_pattern,
      CriticalFactorization.patternAtom_empty_pattern]
    all_goals rfl
  simp_rw [hfactor] at hp
  rw [hp]
  let : DecidableEq (FloatingComponent G U V (signatureS G U V F)) := Classical.decEq _
  let f := fun b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3 =>
    CriticalFactorization.patternAtom (sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b)
      (filterPattern χ F (sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b))
  let g := fun ψ : ∀ C, ComponentAssignment G U V (signatureS G U V F) C χ =>
    CriticalFactorization.patternAtom (Finset.univ.biUnion (fun C => A C (ψ C)))
      (Finset.univ.biUnion (fun C => Q C (ψ C)))
  have hpoint : ∀ b, f b = g (floatingAssignmentEquiv G U V (signatureS G U V F) χ b) := by
    intro b
    have hA : Finset.univ.biUnion (fun C => A C (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C)) =
        sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b :=
      componentEdges_union G U V (signatureS G U V F) (signature_separator G U V F) χ a b
    have hQ' : Finset.univ.biUnion (fun C => Q C (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C)) =
        filterPattern χ F (sideEdges G (separatorTag G U V (signatureS G U V F)) 3 χ a b) := by
      calc
        _ = Finset.univ.biUnion (fun C => filterPattern χ F
            (A C (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C))) := by
          apply Finset.biUnion_congr rfl
          intro C _
          exact (filterPattern_componentEdges G U V F C χ a b).symm
        _ = filterPattern χ F (Finset.univ.biUnion
            (fun C => A C (floatingAssignmentEquiv G U V (signatureS G U V F) χ b C))) :=
          (filterPattern_biUnion χ F _).symm
        _ = _ := congrArg (filterPattern χ F) hA
    exact congrArg₂ CriticalFactorization.patternAtom hA.symm hQ'.symm
  have hsum := (Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => hpoint b)).trans
    ((floatingAssignmentEquiv G U V (signatureS G U V F) χ).sum_comp g)
  simp only [f, g] at hsum
  exact hsum

end
end GraphMatrices.GraphCriticalPatterns
