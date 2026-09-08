import GraphMatrices.ComponentFieldScalarIdentity
import GraphMatrices.GlobalComponentReduction
import GraphMatrices.PositiveMoments
import Mathlib.Data.Fintype.CardEmbedding

/-! Exact removal of isolated interior vertices from the original injective graph matrix. -/

namespace GraphMatrices.IsolatedInteriorReduction
noncomputable section
open ColorProjectionNorm ComponentFieldScalarIdentity
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def restrictEmbedding (D : Finset α) (φ : α ↪ Fin n) : D ↪ Fin n :=
  (Function.Embedding.subtype (fun x => x∈D)).trans φ

def splitEmbedding (D : Finset α) : (α ↪ Fin n) ≃
    Σ f : D ↪ Fin n, {x : α // x∉D} ↪ ↥(Set.range f)ᶜ :=
  (Equiv.embeddingCongr (Equiv.sumCompl (fun x : α => x∈D)).symm
    (Equiv.refl (Fin n))).trans Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

theorem splitEmbedding_fst (D : Finset α) (φ : α ↪ Fin n) :
    (splitEmbedding D φ).1 = restrictEmbedding D φ := rfl

theorem extension_card (D : Finset α) (f : D ↪ Fin n) :
    Fintype.card ({x : α // x∉D} ↪ ↥(Set.range f)ᶜ) =
      (n-D.card).descFactorial (Fintype.card α-D.card) := by
  have hc : Fintype.card {x : α // x∉D} = Fintype.card α-D.card := by
    change Fintype.card ↥((↑D : Set α)ᶜ) = _
    rw [Fintype.card_compl_set]
    congr 1
    exact Fintype.card_ofFinset D (by simp)
  simp only [Fintype.card_embedding_eq,Fintype.card_compl_set,Fintype.card_range,hc,
    Fintype.card_fin,Fintype.card_coe]

theorem sum_restrict_embeddings (D : Finset α) (F : (D ↪ Fin n) → ℝ) :
    (∑ φ : α ↪ Fin n, F (restrictEmbedding D φ)) =
      ((n-D.card).descFactorial (Fintype.card α-D.card) : ℝ) * ∑ f, F f := by
  have h := (splitEmbedding (n := n) D).sum_comp (fun p => F p.1)
  simp only [splitEmbedding_fst] at h
  rw [h,Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,extension_card,←Finset.mul_sum]

def restrictBoundaryEmbedding (D : Finset α) (left : Fin r ↪ α) (hl : ∀i,left i∈D) : Fin r ↪ D :=
  ⟨fun i => ⟨left i,hl i⟩,fun _ _ h => left.injective (congrArg Subtype.val h)⟩

theorem graphMatrix_eq_sum_embeddings (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) :
    graphMatrix G left right W hW row col =
      ∑ φ : α ↪ Fin n, if (∀i,φ (left i)=row i) ∧ (∀j,φ (right j)=col j)
        then shapeMonomial G W hW φ else 0 := by
  unfold graphMatrix
  simp only [ite_and]
  rw [sum_valid_eq]
  have he := (Equiv.subtypeInjectiveEquivEmbedding α (Fin n)).sum_comp
    (fun φ : α ↪ Fin n => if (∀i,φ (left i)=row i) ∧ (∀j,φ (right j)=col j)
      then shapeMonomial G W hW φ else 0)
  simp only [ite_and,shapeMonomial] at he
  convert! he using 1 <;> congr!

theorem shapeMonomial_restrict (G : SimpleGraph α) (D : Finset α)
    (hD : G.support ⊆ {x | x∈D})
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) (φ : α ↪ Fin n) :
    shapeMonomial G W hW φ =
      shapeMonomial (G.induce {x | x∈D}) W hW (restrictEmbedding D φ) := by
  unfold shapeMonomial
  rw [←G.map_edgeFinset_induce_of_support_subset hD,Finset.prod_map]
  apply Finset.prod_congr (by ext; simp)
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- General exact fiber count when every removed vertex is isolated and no boundary
role is removed. This holds for every symmetric numerical matrix and every size. -/
theorem graphMatrix_remove_isolated (G : SimpleGraph α) (D : Finset α)
    (hD : G.support ⊆ {x | x∈D})
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hl : ∀i,left i∈D) (hr : ∀j,right j∈D)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) :
    graphMatrix G left right W hW =
      ((n-D.card).descFactorial (Fintype.card α-D.card) : ℝ) •
        graphMatrix (G.induce {x | x∈D}) (restrictBoundaryEmbedding D left hl)
          (restrictBoundaryEmbedding D right hr) W hW := by
  ext row col
  rw [graphMatrix_eq_sum_embeddings]
  simp only [shapeMonomial_restrict G D hD W hW]
  have he := sum_restrict_embeddings D (fun f : D ↪ Fin n =>
    if (∀i,f (restrictBoundaryEmbedding D left hl i)=row i) ∧
      (∀j,f (restrictBoundaryEmbedding D right hr j)=col j)
    then shapeMonomial (G.induce {x | x∈D}) W hW f else 0)
  simp only [Matrix.smul_apply,smul_eq_mul,graphMatrix_eq_sum_embeddings]
  exact he

def remainingVertices (G : SimpleGraph α) (U V : Finset α) : Finset α :=
  (isolatedInteriors G U V)ᶜ

abbrev reducedGraph (G : SimpleGraph α) (U V : Finset α) :=
  G.induce {x | x∈remainingVertices G U V}

abbrev reducedBoundary (G : SimpleGraph α) (U V A : Finset α) :=
  restrictBoundary (remainingVertices G U V) A

theorem remaining_support (G : SimpleGraph α) (U V : Finset α) :
    G.support ⊆ {x | x∈remainingVertices G U V} := by
  intro x hx
  obtain ⟨y,hxy⟩ := hx
  exact Finset.mem_compl.mpr (fun hi => ((mem_isolatedInteriors G U V x).mp hi).2.2 y hxy)

theorem boundary_remaining (G : SimpleGraph α) (U V : Finset α) :
    U∪V ⊆ remainingVertices G U V := by
  intro x hx
  apply Finset.mem_compl.mpr
  intro hi
  have h := (mem_isolatedInteriors G U V x).mp hi
  exact (Finset.mem_union.mp hx).elim h.1 h.2.1

theorem card_remaining (G : SimpleGraph α) (U V : Finset α) :
    (remainingVertices G U V).card = Fintype.card α-isolatedInteriorCount G U V := by
  simp only [remainingVertices,Finset.card_compl,isolatedInteriorCount]

theorem removed_card (G : SimpleGraph α) (U V : Finset α) :
    Fintype.card α-(remainingVertices G U V).card = isolatedInteriorCount G U V := by
  rw [card_remaining]
  exact Nat.sub_sub_self (isolatedInteriorCount_le_card G U V)

theorem graphMatrix_isolatedInterior_factor (G : SimpleGraph α) (U V : Finset α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) :
    graphMatrix G left right W hW =
      ((n-(remainingVertices G U V).card).descFactorial (isolatedInteriorCount G U V) : ℝ) •
        graphMatrix (reducedGraph G U V)
          (restrictBoundaryEmbedding _ left (fun i => boundary_remaining G U V (Finset.mem_union_left _ (hl i))))
          (restrictBoundaryEmbedding _ right (fun j => boundary_remaining G U V (Finset.mem_union_right _ (hr j)))) W hW := by
  simpa only [removed_card] using graphMatrix_remove_isolated G (remainingVertices G U V)
    (remaining_support G U V) left right _ _ W hW

theorem remaining_closed (G : SimpleGraph α) (U V : Finset α) :
    ∀ {x y}, G.Adj x y → x∈remainingVertices G U V → y∈remainingVertices G U V := by
  intro x y hxy _
  exact remaining_support G U V ⟨x,hxy.symm⟩

theorem core_subset_remaining (G : SimpleGraph α) (U V : Finset α) :
    GlobalComponentReduction.coreVertices G U V ⊆ remainingVertices G U V := by
  intro x hx
  obtain ⟨y,hy,⟨p⟩⟩ := (GlobalComponentReduction.mem_coreVertices G U V x).mp hx
  cases p with
  | nil => exact boundary_remaining G U V hy
  | cons h _ => exact remaining_support G U V ⟨_,h⟩

theorem minimum_separator_subset_remaining {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) : S⊆remainingVertices G U V :=
  Finset.Subset.trans (GlobalComponentReduction.minimum_separator_subset_core hS) (core_subset_remaining G U V)

theorem reduced_noIsolatedInterior (G : SimpleGraph α) (U V : Finset α) :
    NoIsolatedInterior (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) := by
  intro x hxU hxV
  have hxU' : x.val∉U := fun h => hxU ((mem_restrictBoundary _ _ x).mpr h)
  have hxV' : x.val∉V := fun h => hxV ((mem_restrictBoundary _ _ x).mpr h)
  have hn : ∃y,G.Adj x.val y := by
    by_contra! h
    exact (Finset.mem_compl.mp x.property) ((mem_isolatedInteriors G U V x.val).mpr ⟨hxU',hxV',h⟩)
  obtain ⟨y,hxy⟩ := hn
  exact ⟨⟨y,remaining_support G U V ⟨x.val,hxy.symm⟩⟩,hxy⟩

theorem separates_restriction {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) :
    Separates (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)
      (reducedBoundary G U V S) := by
  intro x y hx hy ⟨p⟩
  let f : outsideGraph (reducedGraph G U V) (reducedBoundary G U V S) →g outsideGraph G S :=
    ⟨fun x => ⟨x.val.val, fun h => x.property ((mem_restrictBoundary _ _ _).mpr h)⟩,
      fun h => h⟩
  exact hS (f x) (f y) ((mem_restrictBoundary _ _ _).mp hx)
    ((mem_restrictBoundary _ _ _).mp hy) ⟨p.map f⟩

theorem minimumSeparatorSize_reduced (G : SimpleGraph α) (U V : Finset α) :
    minimumSeparatorSize (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) =
      minimumSeparatorSize G U V := by
  apply Nat.le_antisymm
  · obtain ⟨S,hS⟩ := exists_minimum_separator G U V
    have h := separator_card_bound (separates_restriction hS.1)
    rw [card_restrictBoundary (minimum_separator_subset_remaining hS),hS.2] at h
    exact h
  · obtain ⟨T,hT⟩ := exists_minimum_separator (reducedGraph G U V)
      (reducedBoundary G U V U) (reducedBoundary G U V V)
    have hU : U⊆remainingVertices G U V := Finset.Subset.trans Finset.subset_union_left
      (boundary_remaining G U V)
    have hV : V⊆remainingVertices G U V := Finset.Subset.trans Finset.subset_union_right
      (boundary_remaining G U V)
    have h := separator_card_bound (separates_induce_transfers hU hV (remaining_closed G U V) hT.1)
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective,hT.2] using h

theorem minimum_separator_restriction {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    IsMinimumSeparator (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)
      (reducedBoundary G U V S) := by
  exact ⟨separates_restriction hS.1, by
    rw [card_restrictBoundary (minimum_separator_subset_remaining hS),minimumSeparatorSize_reduced,hS.2]⟩

/-- Reachability in a union of components is exactly ambient reachability. -/
theorem reachable_induce_closed {G : SimpleGraph α} {D : Finset α}
    (hclosed : ∀ {x y}, G.Adj x y → x∈D → y∈D) (x y : {x // x∈D}) :
    (G.induce {x | x∈D}).Reachable x y ↔ G.Reachable x.val y.val := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  · rintro ⟨p⟩
    have hs : ∀ z∈p.support, z∈D := by
      intro z hz
      exact walk_preserves_predicate hclosed (p.takeUntil z hz) x.property
    exact ⟨p.induce _ hs⟩

def outsideReducedHom (G : SimpleGraph α) (U V S : Finset α) :
    outsideGraph (reducedGraph G U V) (reducedBoundary G U V S) →g outsideGraph G S :=
  ⟨fun x => ⟨x.val.val,fun h => x.property ((mem_restrictBoundary _ _ _).mpr h)⟩,
    fun h => h⟩

theorem outsideReducedHom_injective (G : SimpleGraph α) (U V S : Finset α) :
    Function.Injective (outsideReducedHom G U V S) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : {x : α // x∉S} => z.val) h

theorem outsideReducedHom_reachable (G : SimpleGraph α) (U V S : Finset α)
    (x y : {x : {x // x∈remainingVertices G U V} // x∉reducedBoundary G U V S}) :
    (outsideGraph (reducedGraph G U V) (reducedBoundary G U V S)).Reachable x y ↔
      (outsideGraph G S).Reachable (outsideReducedHom G U V S x) (outsideReducedHom G U V S y) := by
  constructor
  · rintro ⟨p⟩; exact ⟨p.map (outsideReducedHom G U V S)⟩
  · rintro ⟨p⟩
    have hs : ∀ z∈p.support, z.val∈remainingVertices G U V := by
      intro z hz
      exact walk_preserves_predicate
        (fun {u v : {z : α // z∉S}} (h : (outsideGraph G S).Adj u v) hx => remaining_closed G U V h hx) (p.takeUntil z hz) x.val.property
    let q := p.induce {z : {x : α // x∉S} | z.val∈remainingVertices G U V} hs
    let f : (outsideGraph G S).induce {z | z.val∈remainingVertices G U V} →g
        outsideGraph (reducedGraph G U V) (reducedBoundary G U V S) :=
      ⟨fun z => ⟨⟨z.val.val,z.property⟩,fun h => z.val.property ((mem_restrictBoundary _ _ _).mp h)⟩,
        fun h => h⟩
    exact ⟨q.map f⟩

theorem outsideReduced_componentMap_injective (G : SimpleGraph α) (U V S : Finset α) :
    Function.Injective (SimpleGraph.ConnectedComponent.map (outsideReducedHom G U V S)) := by
  intro C D
  induction C,D using SimpleGraph.ConnectedComponent.ind₂ with
  | h x y =>
    intro heq
    exact SimpleGraph.ConnectedComponent.sound
      ((outsideReducedHom_reachable G U V S x y).mpr (SimpleGraph.ConnectedComponent.exact heq))

theorem outsideReduced_mem_map_iff (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph (reducedGraph G U V) (reducedBoundary G U V S)).ConnectedComponent)
    (x : {x : {x // x∈remainingVertices G U V} // x∉reducedBoundary G U V S}) :
    outsideReducedHom G U V S x∈(C.map (outsideReducedHom G U V S)).supp ↔ x∈C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h y =>
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,SimpleGraph.ConnectedComponent.map_mk,
      SimpleGraph.ConnectedComponent.eq]
    exact (outsideReducedHom_reachable G U V S x y).symm

theorem outsideReduced_mem_map_reduced (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph (reducedGraph G U V) (reducedBoundary G U V S)).ConnectedComponent)
    (x : {x // x∉S}) (hx : x∈(C.map (outsideReducedHom G U V S)).supp) :
    x.val∈remainingVertices G U V := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h y =>
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hx
    exact walk_preserves_predicate
      (fun {u v : {z : α // z∉S}} (h : (outsideGraph G S).Adj u v) hz => remaining_closed G U V h hz) p.reverse y.val.property

theorem outsideReduced_attachedFloating_iff (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆remainingVertices G U V)
    (C : (outsideGraph (reducedGraph G U V) (reducedBoundary G U V S)).ConnectedComponent) :
    IsAttachedFloating G U V S (C.map (outsideReducedHom G U V S)) ↔
      IsAttachedFloating (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)
        (reducedBoundary G U V S) C := by
  constructor
  · rintro ⟨hf, x,hx,z,hz,hxz⟩
    have hxD := outsideReduced_mem_map_reduced G U V S C x hx
    let x' : {x : {x // x∈remainingVertices G U V} // x∉reducedBoundary G U V S} :=
      ⟨⟨x.val,hxD⟩,fun h => x.property ((mem_restrictBoundary _ _ _).mp h)⟩
    refine ⟨?_,x', (outsideReduced_mem_map_iff G U V S C x').mp hx,⟨z,hSD hz⟩,
      (mem_restrictBoundary _ _ _).mpr hz,hxz⟩
    intro y hy
    have hyf := hf (outsideReducedHom G U V S y) ((outsideReduced_mem_map_iff G U V S C y).mpr hy)
    exact ⟨fun h => hyf.1 ((mem_restrictBoundary _ _ _).mp h),
      fun h => hyf.2 ((mem_restrictBoundary _ _ _).mp h)⟩
  · rintro ⟨hf,x,hx,z,hz,hxz⟩
    refine ⟨?_,outsideReducedHom G U V S x,(outsideReduced_mem_map_iff G U V S C x).mpr hx,
      z.val,(mem_restrictBoundary _ _ _).mp hz,hxz⟩
    intro y hy
    have hyD := outsideReduced_mem_map_reduced G U V S C y hy
    let y' : {x : {x // x∈remainingVertices G U V} // x∉reducedBoundary G U V S} :=
      ⟨⟨y.val,hyD⟩,fun h => y.property ((mem_restrictBoundary _ _ _).mp h)⟩
    have hyf := hf y' ((outsideReduced_mem_map_iff G U V S C y').mp hy)
    exact ⟨fun h => hyf.1 ((mem_restrictBoundary _ _ _).mpr h),
      fun h => hyf.2 ((mem_restrictBoundary _ _ _).mpr h)⟩

def attachedFloatingEmbedding (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆remainingVertices G U V) :
    {C // IsAttachedFloating (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)
      (reducedBoundary G U V S) C} ↪ {C // IsAttachedFloating G U V S C} :=
  ⟨fun C => ⟨C.val.map (outsideReducedHom G U V S),
      (outsideReduced_attachedFloating_iff G U V S hSD C.val).mpr C.property⟩,
    fun _ _ h => Subtype.ext (outsideReduced_componentMap_injective G U V S (congrArg Subtype.val h))⟩

theorem attachedFloatingEmbedding_surjective (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆remainingVertices G U V) : Function.Surjective (attachedFloatingEmbedding G U V S hSD) := by
  intro C
  obtain ⟨x,hx,z,hz,hxz⟩ := C.property.2
  have hxD : x.val∈remainingVertices G U V := remaining_closed G U V hxz.symm (hSD hz)
  let x' : {x : {x // x∈remainingVertices G U V} // x∉reducedBoundary G U V S} :=
    ⟨⟨x.val,hxD⟩,fun h => x.property ((mem_restrictBoundary _ _ _).mp h)⟩
  let D := (outsideGraph (reducedGraph G U V) (reducedBoundary G U V S)).connectedComponentMk x'
  have hmap : D.map (outsideReducedHom G U V S)=C.val := hx
  have hD := (outsideReduced_attachedFloating_iff G U V S hSD D).mp (hmap.symm ▸ C.property)
  exact ⟨⟨D,hD⟩,Subtype.ext hmap⟩

theorem attachedFloatingCount_reduced (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆remainingVertices G U V) :
    attachedFloatingCount (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)
      (reducedBoundary G U V S) = attachedFloatingCount G U V S := by
  exact Nat.card_congr (Equiv.ofBijective (attachedFloatingEmbedding G U V S hSD)
    ⟨(attachedFloatingEmbedding G U V S hSD).injective,attachedFloatingEmbedding_surjective G U V S hSD⟩)

theorem restrictBoundary_image {D : Finset α} (T : Finset {x : α // x∈D}) :
    restrictBoundary D (T.image Subtype.val)=T := by
  ext x
  rw [mem_restrictBoundary]
  exact Finset.mem_image.trans ⟨fun ⟨y,hy,h⟩ => (Subtype.ext h : y=x) ▸ hy,
    fun hx => ⟨x,hx,rfl⟩⟩

theorem minimum_separator_lift (G : SimpleGraph α) (U V : Finset α)
    {T : Finset {x // x∈remainingVertices G U V}}
    (hT : IsMinimumSeparator (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) T) :
    IsMinimumSeparator G U V (T.image Subtype.val) := by
  refine ⟨separates_induce_transfers
    (Finset.Subset.trans Finset.subset_union_left (boundary_remaining G U V))
    (Finset.Subset.trans Finset.subset_union_right (boundary_remaining G U V))
    (remaining_closed G U V) hT.1, ?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective,hT.2,minimumSeparatorSize_reduced]

theorem maximumAttachedFloatingCount_reduced (G : SimpleGraph α) (U V : Finset α) :
    maximumAttachedFloatingCount (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) =
      maximumAttachedFloatingCount G U V := by
  apply Nat.le_antisymm
  · obtain ⟨T,hT,heq⟩ := maximumAttachedFloatingCount_attained (reducedGraph G U V)
      (reducedBoundary G U V U) (reducedBoundary G U V V)
    rw [←heq]
    have hS := minimum_separator_lift G U V hT
    have he := attachedFloatingCount_reduced G U V (T.image Subtype.val) (minimum_separator_subset_remaining hS)
    have ht : reducedBoundary G U V (T.image Subtype.val)=T := restrictBoundary_image T
    rw [ht] at he
    rw [he]
    exact attachedFloatingCount_le_maximum hS
  · obtain ⟨S,hS,heq⟩ := maximumAttachedFloatingCount_attained G U V
    rw [←heq,←attachedFloatingCount_reduced G U V S (minimum_separator_subset_remaining hS)]
    exact attachedFloatingCount_le_maximum (minimum_separator_restriction hS)

theorem logarithmicExponent_reduced (G : SimpleGraph α) (U V : Finset α) :
    logarithmicExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) =
      logarithmicExponent G U V := by
  unfold logarithmicExponent
  rw [maximumAttachedFloatingCount_reduced]

theorem polynomialExponent_reduced (G : SimpleGraph α) (U V : Finset α) :
    polynomialExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V) +
      isolatedInteriorCount G U V = polynomialExponent G U V := by
  have hi : isolatedInteriorCount (reducedGraph G U V) (reducedBoundary G U V U)
      (reducedBoundary G U V V)=0 :=
    (isolatedInteriorCount_eq_zero_iff _ _ _).mpr (reduced_noIsolatedInterior G U V)
  have hc : Fintype.card {x | x∈remainingVertices G U V} = Fintype.card α-isolatedInteriorCount G U V := by
    rw [show Fintype.card {x | x∈remainingVertices G U V} = (remainingVertices G U V).card from
      Fintype.card_coe _,card_remaining]
  unfold polynomialExponent
  rw [hi,minimumSeparatorSize_reduced,hc,Nat.cast_sub (isolatedInteriorCount_le_card G U V)]
  push_cast
  ring

theorem spectralNorm_graphMatrix_isolated_factor (G : SimpleGraph α) (U V : Finset α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) :
    spectralNorm (graphMatrix G left right W hW) =
      ((n-(remainingVertices G U V).card).descFactorial (isolatedInteriorCount G U V) : ℝ) *
        spectralNorm (graphMatrix (reducedGraph G U V)
          (restrictBoundaryEmbedding _ left (fun i => boundary_remaining G U V (Finset.mem_union_left _ (hl i))))
          (restrictBoundaryEmbedding _ right (fun j => boundary_remaining G U V (Finset.mem_union_right _ (hr j)))) W hW) := by
  rw [graphMatrix_isolatedInterior_factor G U V left right hl hr W hW]
  open scoped Matrix.Norms.L2Operator in
    simp only [spectralNorm_eq_l2Operator,norm_smul,Real.norm_natCast]

theorem spectralNorm_offDiagonal_isolated_factor (G : SimpleGraph α) (U V : Finset α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ) =
      ((n-(remainingVertices G U V).card).descFactorial (isolatedInteriorCount G U V) : ℝ) *
        spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix (reducedGraph G U V)
          (restrictBoundaryEmbedding _ left (fun i => boundary_remaining G U V (Finset.mem_union_left _ (hl i))))
          (restrictBoundaryEmbedding _ right (fun j => boundary_remaining G U V (Finset.mem_union_right _ (hr j)))) σ) :=
  spectralNorm_graphMatrix_isolated_factor G U V left right hl hr _ _

theorem lpSize_smul_nonneg {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (X : Ω→ℝ) (hX : ∀ω,0≤X ω) (c : ℝ) (hc : 0≤c) (p : ℝ) (hp : 0<p) :
    μ.lpSize (fun ω => c*X ω) p = c*μ.lpSize X p := by
  unfold FiniteLaw.lpSize
  simp_rw [Real.mul_rpow hc (hX _)]
  rw [μ.expect_smul,Real.mul_rpow (Real.rpow_nonneg hc _) (μ.expect_nonneg (fun ω => Real.rpow_nonneg (hX ω) _)),
    ←Real.rpow_mul hc]
  simp [hp.ne']

theorem lpSize_offDiagonal_isolated_factor (G : SimpleGraph α) (U V : Finset α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (p : ℝ) (hp : 0<p) (μ : FiniteLaw (OffDiagonalModel.EdgeCoordinate n → Bool)) :
    μ.lpSize (fun σ => spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ)) p =
      ((n-(remainingVertices G U V).card).descFactorial (isolatedInteriorCount G U V) : ℝ) *
        μ.lpSize (fun σ => spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix (reducedGraph G U V)
          (restrictBoundaryEmbedding _ left (fun i => boundary_remaining G U V (Finset.mem_union_left _ (hl i))))
          (restrictBoundaryEmbedding _ right (fun j => boundary_remaining G U V (Finset.mem_union_right _ (hr j)))) σ)) p := by
  simp_rw [spectralNorm_offDiagonal_isolated_factor G U V left right hl hr]
  exact lpSize_smul_nonneg μ _ (fun _ => spectralNorm_nonneg _) _ (Nat.cast_nonneg _) p hp


end
end GraphMatrices.IsolatedInteriorReduction
