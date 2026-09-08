import GraphMatrices.FloatingComponents

/-! Exact structural removal of original components missing both boundaries. -/
namespace GraphMatrices.GlobalComponentReduction
noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def coreVertices (G : SimpleGraph α) (U V : Finset α) : Finset α :=
  Finset.univ.filter (fun x => ∃ y, y∈U∪V ∧ G.Reachable x y)

@[simp] theorem mem_coreVertices (G : SimpleGraph α) (U V : Finset α) (x : α) :
    x∈coreVertices G U V ↔ ∃ y, y∈U∪V ∧ G.Reachable x y := by
  simp [coreVertices]

theorem not_mem_coreVertices_iff (G : SimpleGraph α) (U V : Finset α) (x : α) :
    x∉coreVertices G U V ↔ BoundaryFreeVertex G U V x := by
  simp only [mem_coreVertices, BoundaryFreeVertex, not_exists, not_and]
  constructor
  · intro h y hr
    exact ⟨fun hu => h y (Finset.mem_union_left _ hu) hr,
      fun hv => h y (Finset.mem_union_right _ hv) hr⟩
  · intro h y hy hr
    exact (Finset.mem_union.mp hy).elim (h y hr).1 (h y hr).2

theorem boundary_subset_coreVertices (G : SimpleGraph α) (U V : Finset α) :
    U∪V ⊆ coreVertices G U V := by
  intro x hx
  exact (mem_coreVertices G U V x).mpr ⟨x,hx,.refl _⟩

theorem coreVertices_closed (G : SimpleGraph α) (U V : Finset α) :
    ∀ {x y}, G.Adj x y → x∈coreVertices G U V → y∈coreVertices G U V := by
  intro x y hxy hx
  obtain ⟨z,hz,hxz⟩ := (mem_coreVertices G U V x).mp hx
  exact (mem_coreVertices G U V y).mpr ⟨z,hz,hxy.symm.reachable.trans hxz⟩

abbrev coreGraph (G : SimpleGraph α) (U V : Finset α) :=
  G.induce {x | x∈coreVertices G U V}

abbrev coreBoundary (G : SimpleGraph α) (U V A : Finset α) :=
  restrictBoundary (coreVertices G U V) A

theorem core_is_boundaryCore (G : SimpleGraph α) (U V : Finset α) :
    BoundaryCore (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) := by
  intro x
  obtain ⟨y,hy,⟨p⟩⟩ := (mem_coreVertices G U V x.val).mp x.property
  have hs : ∀ z∈p.support, z∈coreVertices G U V := by
    intro z hz
    exact walk_preserves_predicate (coreVertices_closed G U V) (p.takeUntil z hz) x.property
  let y' : {x // x∈coreVertices G U V} := ⟨y,boundary_subset_coreVertices G U V hy⟩
  refine ⟨y',?_,?_⟩
  · rcases Finset.mem_union.mp hy with hu | hv
    · exact Finset.mem_union_left _ ((mem_restrictBoundary _ _ y').mpr hu)
    · exact Finset.mem_union_right _ ((mem_restrictBoundary _ _ y').mpr hv)
  · exact ⟨p.induce _ hs⟩

theorem minimum_separator_subset_core {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) : S⊆coreVertices G U V := by
  intro x hx
  obtain ⟨u,hu,hxu⟩ := (minimum_separator_reaches_boundaries hS hx).1
  exact (mem_coreVertices G U V x).mpr ⟨u,Finset.mem_union_left _ hu,hxu⟩

theorem separates_restriction {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) :
    Separates (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)
      (coreBoundary G U V S) := by
  intro x y hx hy ⟨p⟩
  let f : outsideGraph (coreGraph G U V) (coreBoundary G U V S) →g outsideGraph G S :=
    ⟨fun x => ⟨x.val.val, fun h => x.property ((mem_restrictBoundary _ _ _).mpr h)⟩,
      fun h => h⟩
  exact hS (f x) (f y) ((mem_restrictBoundary _ _ _).mp hx)
    ((mem_restrictBoundary _ _ _).mp hy) ⟨p.map f⟩

theorem minimumSeparatorSize_core (G : SimpleGraph α) (U V : Finset α) :
    minimumSeparatorSize (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) =
      minimumSeparatorSize G U V := by
  apply Nat.le_antisymm
  · obtain ⟨S,hS⟩ := exists_minimum_separator G U V
    have h := separator_card_bound (separates_restriction hS.1)
    rw [card_restrictBoundary (minimum_separator_subset_core hS),hS.2] at h
    exact h
  · obtain ⟨T,hT⟩ := exists_minimum_separator (coreGraph G U V)
      (coreBoundary G U V U) (coreBoundary G U V V)
    have hU : U⊆coreVertices G U V := Finset.Subset.trans Finset.subset_union_left
      (boundary_subset_coreVertices G U V)
    have hV : V⊆coreVertices G U V := Finset.Subset.trans Finset.subset_union_right
      (boundary_subset_coreVertices G U V)
    have h := separator_card_bound (separates_induce_transfers hU hV (coreVertices_closed G U V) hT.1)
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective,hT.2] using h

theorem minimum_separator_restriction {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    IsMinimumSeparator (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)
      (coreBoundary G U V S) := by
  exact ⟨separates_restriction hS.1, by
    rw [card_restrictBoundary (minimum_separator_subset_core hS),minimumSeparatorSize_core,hS.2]⟩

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

def outsideCoreHom (G : SimpleGraph α) (U V S : Finset α) :
    outsideGraph (coreGraph G U V) (coreBoundary G U V S) →g outsideGraph G S :=
  ⟨fun x => ⟨x.val.val,fun h => x.property ((mem_restrictBoundary _ _ _).mpr h)⟩,
    fun h => h⟩

theorem outsideCoreHom_injective (G : SimpleGraph α) (U V S : Finset α) :
    Function.Injective (outsideCoreHom G U V S) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : {x : α // x∉S} => z.val) h

theorem outsideCoreHom_reachable (G : SimpleGraph α) (U V S : Finset α)
    (x y : {x : {x // x∈coreVertices G U V} // x∉coreBoundary G U V S}) :
    (outsideGraph (coreGraph G U V) (coreBoundary G U V S)).Reachable x y ↔
      (outsideGraph G S).Reachable (outsideCoreHom G U V S x) (outsideCoreHom G U V S y) := by
  constructor
  · rintro ⟨p⟩; exact ⟨p.map (outsideCoreHom G U V S)⟩
  · rintro ⟨p⟩
    have hs : ∀ z∈p.support, z.val∈coreVertices G U V := by
      intro z hz
      exact walk_preserves_predicate
        (fun {u v : {z : α // z∉S}} (h : (outsideGraph G S).Adj u v) hx => coreVertices_closed G U V h hx) (p.takeUntil z hz) x.val.property
    let q := p.induce {z : {x : α // x∉S} | z.val∈coreVertices G U V} hs
    let f : (outsideGraph G S).induce {z | z.val∈coreVertices G U V} →g
        outsideGraph (coreGraph G U V) (coreBoundary G U V S) :=
      ⟨fun z => ⟨⟨z.val.val,z.property⟩,fun h => z.val.property ((mem_restrictBoundary _ _ _).mp h)⟩,
        fun h => h⟩
    exact ⟨q.map f⟩

theorem outsideCore_componentMap_injective (G : SimpleGraph α) (U V S : Finset α) :
    Function.Injective (SimpleGraph.ConnectedComponent.map (outsideCoreHom G U V S)) := by
  intro C D
  induction C,D using SimpleGraph.ConnectedComponent.ind₂ with
  | h x y =>
    intro heq
    exact SimpleGraph.ConnectedComponent.sound
      ((outsideCoreHom_reachable G U V S x y).mpr (SimpleGraph.ConnectedComponent.exact heq))

theorem outsideCore_mem_map_iff (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph (coreGraph G U V) (coreBoundary G U V S)).ConnectedComponent)
    (x : {x : {x // x∈coreVertices G U V} // x∉coreBoundary G U V S}) :
    outsideCoreHom G U V S x∈(C.map (outsideCoreHom G U V S)).supp ↔ x∈C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h y =>
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,SimpleGraph.ConnectedComponent.map_mk,
      SimpleGraph.ConnectedComponent.eq]
    exact (outsideCoreHom_reachable G U V S x y).symm

theorem outsideCore_mem_map_core (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph (coreGraph G U V) (coreBoundary G U V S)).ConnectedComponent)
    (x : {x // x∉S}) (hx : x∈(C.map (outsideCoreHom G U V S)).supp) :
    x.val∈coreVertices G U V := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h y =>
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hx
    exact walk_preserves_predicate
      (fun {u v : {z : α // z∉S}} (h : (outsideGraph G S).Adj u v) hz => coreVertices_closed G U V h hz) p.reverse y.val.property

theorem outsideCore_attachedFloating_iff (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆coreVertices G U V)
    (C : (outsideGraph (coreGraph G U V) (coreBoundary G U V S)).ConnectedComponent) :
    IsAttachedFloating G U V S (C.map (outsideCoreHom G U V S)) ↔
      IsAttachedFloating (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)
        (coreBoundary G U V S) C := by
  constructor
  · rintro ⟨hf, x,hx,z,hz,hxz⟩
    have hxD := outsideCore_mem_map_core G U V S C x hx
    let x' : {x : {x // x∈coreVertices G U V} // x∉coreBoundary G U V S} :=
      ⟨⟨x.val,hxD⟩,fun h => x.property ((mem_restrictBoundary _ _ _).mp h)⟩
    refine ⟨?_,x', (outsideCore_mem_map_iff G U V S C x').mp hx,⟨z,hSD hz⟩,
      (mem_restrictBoundary _ _ _).mpr hz,hxz⟩
    intro y hy
    have hyf := hf (outsideCoreHom G U V S y) ((outsideCore_mem_map_iff G U V S C y).mpr hy)
    exact ⟨fun h => hyf.1 ((mem_restrictBoundary _ _ _).mp h),
      fun h => hyf.2 ((mem_restrictBoundary _ _ _).mp h)⟩
  · rintro ⟨hf,x,hx,z,hz,hxz⟩
    refine ⟨?_,outsideCoreHom G U V S x,(outsideCore_mem_map_iff G U V S C x).mpr hx,
      z.val,(mem_restrictBoundary _ _ _).mp hz,hxz⟩
    intro y hy
    have hyD := outsideCore_mem_map_core G U V S C y hy
    let y' : {x : {x // x∈coreVertices G U V} // x∉coreBoundary G U V S} :=
      ⟨⟨y.val,hyD⟩,fun h => y.property ((mem_restrictBoundary _ _ _).mp h)⟩
    have hyf := hf y' ((outsideCore_mem_map_iff G U V S C y').mp hy)
    exact ⟨fun h => hyf.1 ((mem_restrictBoundary _ _ _).mpr h),
      fun h => hyf.2 ((mem_restrictBoundary _ _ _).mpr h)⟩

def attachedFloatingEmbedding (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆coreVertices G U V) :
    {C // IsAttachedFloating (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)
      (coreBoundary G U V S) C} ↪ {C // IsAttachedFloating G U V S C} :=
  ⟨fun C => ⟨C.val.map (outsideCoreHom G U V S),
      (outsideCore_attachedFloating_iff G U V S hSD C.val).mpr C.property⟩,
    fun _ _ h => Subtype.ext (outsideCore_componentMap_injective G U V S (congrArg Subtype.val h))⟩

theorem attachedFloatingEmbedding_surjective (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆coreVertices G U V) : Function.Surjective (attachedFloatingEmbedding G U V S hSD) := by
  intro C
  obtain ⟨x,hx,z,hz,hxz⟩ := C.property.2
  have hxD : x.val∈coreVertices G U V := coreVertices_closed G U V hxz.symm (hSD hz)
  let x' : {x : {x // x∈coreVertices G U V} // x∉coreBoundary G U V S} :=
    ⟨⟨x.val,hxD⟩,fun h => x.property ((mem_restrictBoundary _ _ _).mp h)⟩
  let D := (outsideGraph (coreGraph G U V) (coreBoundary G U V S)).connectedComponentMk x'
  have hmap : D.map (outsideCoreHom G U V S)=C.val := hx
  have hD := (outsideCore_attachedFloating_iff G U V S hSD D).mp (hmap.symm ▸ C.property)
  exact ⟨⟨D,hD⟩,Subtype.ext hmap⟩

theorem attachedFloatingCount_core (G : SimpleGraph α) (U V S : Finset α)
    (hSD : S⊆coreVertices G U V) :
    attachedFloatingCount (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)
      (coreBoundary G U V S) = attachedFloatingCount G U V S := by
  exact Nat.card_congr (Equiv.ofBijective (attachedFloatingEmbedding G U V S hSD)
    ⟨(attachedFloatingEmbedding G U V S hSD).injective,attachedFloatingEmbedding_surjective G U V S hSD⟩)

theorem restrictBoundary_image {D : Finset α} (T : Finset {x : α // x∈D}) :
    restrictBoundary D (T.image Subtype.val)=T := by
  ext x
  rw [mem_restrictBoundary]
  exact Finset.mem_image.trans ⟨fun ⟨y,hy,h⟩ => (Subtype.ext h : y=x) ▸ hy,
    fun hx => ⟨x,hx,rfl⟩⟩

theorem minimum_separator_lift (G : SimpleGraph α) (U V : Finset α)
    {T : Finset {x // x∈coreVertices G U V}}
    (hT : IsMinimumSeparator (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) T) :
    IsMinimumSeparator G U V (T.image Subtype.val) := by
  refine ⟨separates_induce_transfers
    (Finset.Subset.trans Finset.subset_union_left (boundary_subset_coreVertices G U V))
    (Finset.Subset.trans Finset.subset_union_right (boundary_subset_coreVertices G U V))
    (coreVertices_closed G U V) hT.1, ?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective,hT.2,minimumSeparatorSize_core]

theorem maximumAttachedFloatingCount_core (G : SimpleGraph α) (U V : Finset α) :
    maximumAttachedFloatingCount (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) =
      maximumAttachedFloatingCount G U V := by
  apply Nat.le_antisymm
  · obtain ⟨T,hT,heq⟩ := maximumAttachedFloatingCount_attained (coreGraph G U V)
      (coreBoundary G U V U) (coreBoundary G U V V)
    rw [←heq]
    have hS := minimum_separator_lift G U V hT
    have he := attachedFloatingCount_core G U V (T.image Subtype.val) (minimum_separator_subset_core hS)
    have ht : coreBoundary G U V (T.image Subtype.val)=T := restrictBoundary_image T
    rw [ht] at he
    rw [he]
    exact attachedFloatingCount_le_maximum hS
  · obtain ⟨S,hS,heq⟩ := maximumAttachedFloatingCount_attained G U V
    rw [←heq,←attachedFloatingCount_core G U V S (minimum_separator_subset_core hS)]
    exact attachedFloatingCount_le_maximum (minimum_separator_restriction hS)

theorem logarithmicExponent_core (G : SimpleGraph α) (U V : Finset α) :
    logarithmicExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) =
      logarithmicExponent G U V := by
  unfold logarithmicExponent
  rw [maximumAttachedFloatingCount_core]

end
end GraphMatrices.GlobalComponentReduction




