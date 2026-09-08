import GraphMatrices.Separators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic

/-!
The exponents of report 96, defined from the actual connected components of
the graph remaining after vertex deletion. No analytic estimate is assumed.
-/

namespace GraphMatrices

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A deleted-graph component misses both boundary sets. -/
def IsFloating (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  ∀ x ∈ C.supp, x.val ∉ U ∧ x.val ∉ V

/-- The component has an original graph edge back to the separator. -/
def IsAttached (G : SimpleGraph α) (S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.val z

def IsAttachedFloating (G : SimpleGraph α) (U V S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Prop :=
  IsFloating G U V S C ∧ IsAttached G S C

/-- Count actual connected components, rather than vertex subsets or labels. -/
noncomputable def attachedFloatingCount (G : SimpleGraph α) (U V S : Finset α) : ℕ :=
  Nat.card {C : (outsideGraph G S).ConnectedComponent // IsAttachedFloating G U V S C}

noncomputable def floatingCount (G : SimpleGraph α) (U V S : Finset α) : ℕ :=
  Nat.card {C : (outsideGraph G S).ConnectedComponent // IsFloating G U V S C}

/-- The maximum is over the full family of minimum separators. -/
noncomputable def maximumAttachedFloatingCount (G : SimpleGraph α) (U V : Finset α) : ℕ :=
  (minimumSeparators G U V).sup (attachedFloatingCount G U V)

theorem attachedFloatingCount_le_maximum {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    attachedFloatingCount G U V S ≤ maximumAttachedFloatingCount G U V :=
  Finset.le_sup ((mem_minimumSeparators G U V S).2 hS)

theorem maximumAttachedFloatingCount_attained (G : SimpleGraph α) (U V : Finset α) :
    ∃ S, IsMinimumSeparator G U V S ∧
      attachedFloatingCount G U V S = maximumAttachedFloatingCount G U V := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup (minimumSeparators G U V)
    (minimumSeparators_nonempty G U V) (attachedFloatingCount G U V)
  exact ⟨S, (mem_minimumSeparators G U V S).1 hS, hmax.symm⟩

theorem attachedFloatingCount_le_floatingCount (G : SimpleGraph α)
    (U V S : Finset α) :
    attachedFloatingCount G U V S ≤ floatingCount G U V S := by
  apply Nat.card_le_card_of_injective
    (fun C : {C // IsAttachedFloating G U V S C} =>
      (⟨C.val, C.property.1⟩ : {C // IsFloating G U V S C}))
  intro C D h
  exact Subtype.ext (congrArg (fun X : {C // IsFloating G U V S C} => X.val) h)

theorem floatingCount_le_card (G : SimpleGraph α) (U V S : Finset α) :
    floatingCount G U V S ≤ Fintype.card α := by
  have h₁ := Nat.card_le_card_of_injective
    (Subtype.val : {C // IsFloating G U V S C} → (outsideGraph G S).ConnectedComponent)
    Subtype.val_injective
  have h₂ := Nat.card_le_card_of_surjective (outsideGraph G S).connectedComponentMk
    (show Function.Surjective (outsideGraph G S).connectedComponentMk from by
      intro C
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h x => exact ⟨x, rfl⟩)
  have h₃ := Nat.card_le_card_of_injective
    (Subtype.val : {x : α // x ∉ S} → α) Subtype.val_injective
  calc
    floatingCount G U V S ≤ Nat.card {x : α // x ∉ S} := h₁.trans h₂
    _ ≤ Nat.card α := h₃
    _ = Fintype.card α := Nat.card_eq_fintype_card

theorem maximumAttachedFloatingCount_le_card (G : SimpleGraph α) (U V : Finset α) :
    maximumAttachedFloatingCount G U V ≤ Fintype.card α := by
  apply Finset.sup_le
  intro S _
  exact (attachedFloatingCount_le_floatingCount G U V S).trans (floatingCount_le_card G U V S)

/-- Isolated roles that are not boundary roles. -/
noncomputable def isolatedInteriors (G : SimpleGraph α) (U V : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => x ∉ U ∧ x ∉ V ∧ ∀ y, ¬ G.Adj x y)

noncomputable def isolatedInteriorCount (G : SimpleGraph α) (U V : Finset α) : ℕ :=
  (isolatedInteriors G U V).card

@[simp] theorem mem_isolatedInteriors (G : SimpleGraph α) (U V : Finset α) (x : α) :
    x ∈ isolatedInteriors G U V ↔ x ∉ U ∧ x ∉ V ∧ ∀ y, ¬ G.Adj x y := by
  classical
  simp [isolatedInteriors]

theorem isolatedInteriorCount_le_card (G : SimpleGraph α) (U V : Finset α) :
    isolatedInteriorCount G U V ≤ Fintype.card α :=
  Finset.card_le_univ _

theorem isolatedInteriorCount_eq_zero_iff (G : SimpleGraph α) (U V : Finset α) :
    isolatedInteriorCount G U V = 0 ↔ NoIsolatedInterior G U V := by
  classical
  simp only [isolatedInteriorCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_isolatedInteriors, NoIsolatedInterior]
  push Not
  tauto

/-- Real subtraction is intentional: this is the expression in report 96. -/
noncomputable def polynomialExponent (G : SimpleGraph α) (U V : Finset α) : ℝ :=
  ((Fintype.card α : ℝ) + isolatedInteriorCount G U V - minimumSeparatorSize G U V) / 2

noncomputable def logarithmicExponent (G : SimpleGraph α) (U V : Finset α) : ℝ :=
  (maximumAttachedFloatingCount G U V : ℝ) / 2

theorem polynomialExponent_nonneg (G : SimpleGraph α) (U V : Finset α) :
    0 ≤ polynomialExponent G U V := by
  have h : (minimumSeparatorSize G U V : ℝ) ≤ Fintype.card α := by
    exact_mod_cast minimumSeparatorSize_le_card G U V
  have hi : (0 : ℝ) ≤ isolatedInteriorCount G U V := Nat.cast_nonneg _
  unfold polynomialExponent
  linarith

theorem logarithmicExponent_nonneg (G : SimpleGraph α) (U V : Finset α) :
    0 ≤ logarithmicExponent G U V := by
  unfold logarithmicExponent
  positivity

theorem logarithmicExponent_half_integer (G : SimpleGraph α) (U V : Finset α) :
    ∃ k : ℕ, logarithmicExponent G U V = (k : ℝ) / 2 :=
  ⟨maximumAttachedFloatingCount G U V, rfl⟩

theorem polynomialExponent_half_integer (G : SimpleGraph α) (U V : Finset α) :
    ∃ k : ℕ, polynomialExponent G U V = (k : ℝ) / 2 := by
  refine ⟨Fintype.card α + isolatedInteriorCount G U V - minimumSeparatorSize G U V, ?_⟩
  have h : minimumSeparatorSize G U V ≤ Fintype.card α + isolatedInteriorCount G U V :=
    (minimumSeparatorSize_le_card G U V).trans (Nat.le_add_right _ _)
  simp [polynomialExponent, Nat.cast_sub h, Nat.cast_add]

theorem logarithmicExponent_eq_zero_iff (G : SimpleGraph α) (U V : Finset α) :
    logarithmicExponent G U V = 0 ↔
      ∀ S, IsMinimumSeparator G U V S → attachedFloatingCount G U V S = 0 := by
  have hz : logarithmicExponent G U V = 0 ↔ maximumAttachedFloatingCount G U V = 0 := by
    simp [logarithmicExponent]
  rw [hz]
  constructor
  · intro h S hS
    exact Nat.eq_zero_of_le_zero (h ▸ attachedFloatingCount_le_maximum hS)
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro S hS
    exact Nat.le_zero.2 (h S ((mem_minimumSeparators G U V S).1 hS))

/-- The original graph has no component completely missing the boundaries. -/
def BoundaryCore (G : SimpleGraph α) (U V : Finset α) : Prop :=
  ∀ x, ∃ y, y ∈ U ∪ V ∧ G.Reachable x y

/-- A deleted component regarded as a set of vertices in the original graph. -/
def componentVertices (G : SimpleGraph α) (S : Finset α)
    (C : (outsideGraph G S).ConnectedComponent) : Set α :=
  {x | ∃ hx : x ∉ S, (⟨x, hx⟩ : {x : α // x ∉ S}) ∈ C.supp}

/-- A component with no edge to the separator is closed even in the original graph. -/
theorem componentVertices_closed_of_not_attached {G : SimpleGraph α} {S : Finset α}
    {C : (outsideGraph G S).ConnectedComponent} (h : ¬ IsAttached G S C) :
    ∀ {x y}, G.Adj x y → x ∈ componentVertices G S C → y ∈ componentVertices G S C := by
  intro x y hxy hx
  obtain ⟨hxS, hxC⟩ := hx
  by_cases hyS : y ∈ S
  · exact False.elim (h ⟨⟨x, hxS⟩, hxC, y, hyS, hxy⟩)
  · refine ⟨hyS, ?_⟩
    exact (C.mem_supp_congr_adj (show (outsideGraph G S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩
      from hxy)).1 hxC

/-- In a boundary-containing core every floating component attaches, for any
separator, without any minimum-cardinality assumption. -/
theorem floating_attached_of_boundaryCore {G : SimpleGraph α} {U V S : Finset α}
    (hcore : BoundaryCore G U V) {C : (outsideGraph G S).ConnectedComponent}
    (hf : IsFloating G U V S C) : IsAttached G S C := by
  classical
  by_contra hna
  obtain ⟨x, hx⟩ := C.nonempty_supp
  obtain ⟨y, hy, ⟨p⟩⟩ := hcore x.val
  have hxc : x.val ∈ componentVertices G S C := ⟨x.property, hx⟩
  have hyc := walk_preserves_predicate (componentVertices_closed_of_not_attached hna) p hxc
  obtain ⟨hyS, hyC⟩ := hyc
  obtain ⟨hyU, hyV⟩ := hf ⟨y, hyS⟩ hyC
  exact (Finset.mem_union.1 hy).elim hyU hyV

theorem attachedFloating_iff_floating_of_boundaryCore {G : SimpleGraph α}
    {U V S : Finset α} (hcore : BoundaryCore G U V)
    (C : (outsideGraph G S).ConnectedComponent) :
    IsAttachedFloating G U V S C ↔ IsFloating G U V S C :=
  ⟨And.left, fun hf => ⟨hf, floating_attached_of_boundaryCore hcore hf⟩⟩

theorem attachedFloatingCount_eq_floatingCount_of_boundaryCore {G : SimpleGraph α}
    {U V S : Finset α} (hcore : BoundaryCore G U V) :
    attachedFloatingCount G U V S = floatingCount G U V S := by
  have hp : IsAttachedFloating G U V S = IsFloating G U V S := by
    funext C
    exact propext (attachedFloating_iff_floating_of_boundaryCore hcore C)
  simp only [attachedFloatingCount, floatingCount, hp]

theorem boundaryCore_noIsolatedInterior {G : SimpleGraph α} {U V : Finset α}
    (hcore : BoundaryCore G U V) : NoIsolatedInterior G U V := by
  intro x hxU hxV
  obtain ⟨y, hy, ⟨p⟩⟩ := hcore x
  cases p with
  | nil => exact False.elim ((Finset.mem_union.1 hy).elim hxU hxV)
  | cons h _ => exact ⟨_, h⟩

theorem isolatedInteriorCount_eq_zero_of_boundaryCore {G : SimpleGraph α}
    {U V : Finset α} (hcore : BoundaryCore G U V) :
    isolatedInteriorCount G U V = 0 :=
  (isolatedInteriorCount_eq_zero_iff G U V).2 (boundaryCore_noIsolatedInterior hcore)

/-- The union of the deleted-graph components meeting U. -/
noncomputable def sideInterior (G : SimpleGraph α) (U S : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∃ hx : x ∉ S,
    ∃ u : {x : α // x ∉ S}, u.val ∈ U ∧ (outsideGraph G S).Reachable ⟨x, hx⟩ u)

noncomputable def sideVertices (G : SimpleGraph α) (U S : Finset α) : Finset α :=
  S ∪ sideInterior G U S

@[simp] theorem mem_sideInterior (G : SimpleGraph α) (U S : Finset α) (x : α) :
    x ∈ sideInterior G U S ↔ ∃ hx : x ∉ S,
      ∃ u : {x : α // x ∉ S}, u.val ∈ U ∧ (outsideGraph G S).Reachable ⟨x, hx⟩ u := by
  classical
  simp [sideInterior]

theorem sideInterior_not_mem_separator {G : SimpleGraph α} {U S : Finset α} {x : α}
    (hx : x ∈ sideInterior G U S) : x ∉ S := by
  obtain ⟨hxS, _⟩ := (mem_sideInterior G U S x).1 hx
  exact hxS

theorem sideInteriors_disjoint {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) :
    Disjoint (sideInterior G U S) (sideInterior G V S) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxU hxV
  obtain ⟨hxS, u, huU, hxu⟩ := (mem_sideInterior G U S x).1 hxU
  obtain ⟨hxS', v, hvV, hxv⟩ := (mem_sideInterior G V S x).1 hxV
  exact hS u v huU hvV (hxu.symm.trans hxv)

theorem boundary_mem_sideInterior {G : SimpleGraph α} {U S : Finset α} {x : α}
    (hxU : x ∈ U) (hxS : x ∉ S) : x ∈ sideInterior G U S :=
  (mem_sideInterior G U S x).2 ⟨hxS, ⟨x, hxS⟩, hxU, .refl _⟩

theorem boundary_mem_sideVertices {G : SimpleGraph α} {U S : Finset α} {x : α}
    (hx : x ∈ U) : x ∈ sideVertices G U S := by
  classical
  by_cases hxS : x ∈ S
  · exact Finset.mem_union_left _ hxS
  · apply Finset.mem_union_right
    exact (mem_sideInterior G U S x).2 ⟨hxS, ⟨x, hxS⟩, hx, .refl _⟩

theorem sideInterior_adj_closed {G : SimpleGraph α} {U S : Finset α} {x y : α}
    (hx : x ∈ sideInterior G U S) (hxy : G.Adj x y) (hy : y ∉ S) :
    y ∈ sideInterior G U S := by
  obtain ⟨hxS, u, huU, hxu⟩ := (mem_sideInterior G U S x).1 hx
  apply (mem_sideInterior G U S y).2
  exact ⟨hy, u, huU, (SimpleGraph.Adj.reachable
    (show (outsideGraph G S).Adj ⟨y, hy⟩ ⟨x, hxS⟩ from hxy.symm)).trans hxu⟩

theorem signature_leftInterior_subset_R (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) :
    sideInterior G U (signatureS G U V F) ⊆ signatureR G V F := by
  intro x hx
  obtain ⟨hxS, u, huU, hxu⟩ := (mem_sideInterior G U (signatureS G U V F) x).1 hx
  have huR : u.val ∈ signatureR G V F :=
    (signature_outside_mem_union G U V F u).resolve_right
      (fun huZ => ((mem_signatureZ G U F u.val).1 huZ).1 huU)
  exact signature_walk_preserves_R G U V F hxu.symm huR

theorem signature_rightInterior_subset_Z (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) :
    sideInterior G V (signatureS G U V F) ⊆ signatureZ G U F := by
  intro x hx
  obtain ⟨hxS, u, huV, hxu⟩ := (mem_sideInterior G V (signatureS G U V F) x).1 hx
  have huZ : u.val ∈ signatureZ G U F :=
    (signature_outside_mem_union G U V F u).resolve_left
      (fun huR => ((mem_signatureR G V F u.val).1 huR).1 huV)
  exact signature_walk_preserves_Z G U V F hxu.symm huZ

/-- The side shape edge relation, retaining its ambient vertex type temporarily.
Only vertices in sideVertices can have edges, and separator-internal edges are
omitted exactly as in report 97. -/
noncomputable def sideAmbientGraph (G : SimpleGraph α) (U S : Finset α) : SimpleGraph α where
  Adj x y := G.Adj x y ∧ x ∈ sideVertices G U S ∧ y ∈ sideVertices G U S ∧
    ¬ (x ∈ S ∧ y ∈ S)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, fun hyx => h.2.2.2 ⟨hyx.2, hyx.1⟩⟩
  loopless := by
    constructor
    intro x h
    exact G.irrefl h.1

/-- Every walk starting in a U-component and ending in S has a prefix in the
side graph; the prefix uses only vertices of the original walk. -/
theorem walk_side_prefix {G : SimpleGraph α} {U S : Finset α} {u v : α}
    (p : G.Walk u v) (hu : u ∈ sideVertices G U S) (hv : v ∈ S) :
    ∃ z ∈ S, ∃ q : (sideAmbientGraph G U S).Walk u z, q.support ⊆ p.support := by
  classical
  induction p with
  | nil =>
    exact ⟨_, hv, .nil, fun _ h => h⟩
  | @cons x y v hxy p ih =>
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, .nil, by simp⟩
    · have hxI : x ∈ sideInterior G U S := (Finset.mem_union.1 hu).resolve_left hxS
      have hyD : y ∈ sideVertices G U S := by
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_left _ hyS
        · exact Finset.mem_union_right _ (sideInterior_adj_closed hxI hxy hyS)
      have hside : (sideAmbientGraph G U S).Adj x y :=
        ⟨hxy, hu, hyD, fun hboth => hxS hboth.1⟩
      obtain ⟨z, hz, q, hq⟩ := ih hyD hv
      refine ⟨z, hz, .cons hside q, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
      exact hw.elim Or.inl (fun hwq => Or.inr (hq hwq))

/-- Any separator from U to S in the constructed side also separates the two
original boundaries. -/
theorem side_separator_transfers {G : SimpleGraph α} {U V S T : Finset α}
    (hS : Separates G U V S) (hT : Separates (sideAmbientGraph G U S) U S T) :
    Separates G U V T := by
  classical
  apply (separates_iff_walk_hits G U V T).2
  intro u hu v hv p
  obtain ⟨z, hzp, hzS⟩ := (separates_iff_walk_hits G U V S).1 hS u hu v hv p
  obtain ⟨w, hwS, q, hq⟩ := walk_side_prefix (p.takeUntil z hzp) (boundary_mem_sideVertices hu) hzS
  obtain ⟨x, hxq, hxT⟩ := (separates_iff_walk_hits (sideAmbientGraph G U S) U S T).1
    hT u hu w hwS q
  exact ⟨x, p.support_takeUntil_subset_support hzp (hq hxq), hxT⟩

/-- The same separator has the same minimum size in the constructed side.
This assertion concerns the exact side edge relation; irrelevant ambient
isolated vertices will be removed by induced restriction below. -/
theorem side_minimum_separator {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    IsMinimumSeparator (sideAmbientGraph G U S) U S S := by
  refine ⟨separates_right _ _ _, ?_⟩
  apply Nat.le_antisymm
  · obtain ⟨T, hT, hcard⟩ := exists_minimum_separator (sideAmbientGraph G U S) U S
    have hbound := separator_card_bound (side_separator_transfers hS.1 hT)
    rw [← hS.2, hcard] at hbound
    exact hbound
  · exact minimumSeparatorSize_le_right _ _ _

/-- The actual side shape, with precisely its own vertex roles. -/
noncomputable abbrev sideGraph (G : SimpleGraph α) (U S : Finset α) :=
  (sideAmbientGraph G U S).induce {x | x ∈ sideVertices G U S}

noncomputable abbrev sideBoundary (G : SimpleGraph α) (U S A : Finset α) :=
  restrictBoundary (sideVertices G U S) A

/-- Minimum-separator inheritance in the actual restricted side shape. -/
theorem sideGraph_minimum_separator {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    IsMinimumSeparator (sideGraph G U S) (sideBoundary G U S U)
      (sideBoundary G U S S) (sideBoundary G U S S) := by
  classical
  have hUD : U ⊆ sideVertices G U S := fun _ hx => boundary_mem_sideVertices hx
  have hSD : S ⊆ sideVertices G U S := Finset.subset_union_left
  refine ⟨separates_right _ _ _, ?_⟩
  apply Nat.le_antisymm
  · obtain ⟨T, hT, hcard⟩ := exists_minimum_separator (sideGraph G U S)
      (sideBoundary G U S U) (sideBoundary G U S S)
    have hambient := separates_induce_transfers (G := sideAmbientGraph G U S) hUD hSD
      (fun {_ _} h _ => h.2.2.1) hT
    have hbound := separator_card_bound (side_separator_transfers hS.1 hambient)
    rw [← hS.2, Finset.card_image_of_injective _ Subtype.val_injective] at hbound
    rw [card_restrictBoundary hSD]
    exact hcard ▸ hbound
  · exact minimumSeparatorSize_le_right _ _ _

/-- The side interior embeds into the side graph after its input boundary has
been deleted. -/
noncomputable def sideInteriorHom (G : SimpleGraph α) (U S : Finset α) :
    G.induce {x | x ∈ sideInterior G U S} →g
      outsideGraph (sideGraph G U S) (sideBoundary G U S S) where
  toFun x := ⟨⟨x.val, Finset.mem_union_right _ x.property⟩, by
    intro h
    exact sideInterior_not_mem_separator x.property
      ((mem_restrictBoundary (sideVertices G U S) S
        ⟨x.val, Finset.mem_union_right _ x.property⟩).1 h)⟩
  map_rel' := by
    intro x y hxy
    exact ⟨hxy, Finset.mem_union_right _ x.property, Finset.mem_union_right _ y.property,
      fun h => sideInterior_not_mem_separator x.property h.1⟩

/-- Every actual side vertex outside the separator reaches the other boundary
without visiting the separator. -/
theorem sideGraph_outside_reaches_boundary (G : SimpleGraph α) (U S : Finset α)
    (x : {x : {x : α // x ∈ sideVertices G U S} // x ∉ sideBoundary G U S S}) :
    ∃ u : {x : {x : α // x ∈ sideVertices G U S} // x ∉ sideBoundary G U S S},
      u.val ∈ sideBoundary G U S U ∧
        (outsideGraph (sideGraph G U S) (sideBoundary G U S S)).Reachable x u := by
  classical
  have hxS : x.val.val ∉ S := by
    intro h
    exact x.property ((mem_restrictBoundary _ _ _).2 h)
  have hxI : x.val.val ∈ sideInterior G U S :=
    (Finset.mem_union.1 x.val.property).resolve_left hxS
  obtain ⟨hxS', u, huU, ⟨p⟩⟩ := (mem_sideInterior G U S x.val.val).1 hxI
  let q := p.map (SimpleGraph.Embedding.induce {x : α | x ∉ S}).toHom
  have hsupport : ∀ y ∈ q.support, y ∈ sideInterior G U S := by
    intro y hy
    have hyS : y ∉ S := by
      change y ∈ (p.map (SimpleGraph.Embedding.induce {x : α | x ∉ S}).toHom).support at hy
      rw [SimpleGraph.Walk.support_map] at hy
      obtain ⟨z, _, hz⟩ := List.mem_map.1 hy
      change z.val = y at hz
      exact hz ▸ z.property
    have hpref : G.Reachable x.val.val y := (q.takeUntil y hy).reachable
    have hout : (outsideGraph G S).Reachable ⟨x.val.val, hxS⟩ ⟨y, hyS⟩ := by
      have hsub : ∀ z ∈ (q.takeUntil y hy).support, z ∉ S := by
        intro z hz
        have hzq := q.support_takeUntil_subset_support hy hz
        change z ∈ (p.map (SimpleGraph.Embedding.induce {x : α | x ∉ S}).toHom).support at hzq
        rw [SimpleGraph.Walk.support_map] at hzq
        obtain ⟨w, _, hw⟩ := List.mem_map.1 hzq
        change w.val = z at hw
        exact hw ▸ w.property
      exact ⟨(q.takeUntil y hy).induce {z | z ∉ S} hsub⟩
    exact (mem_sideInterior G U S y).2 ⟨hyS, u, huU, hout.symm.trans ⟨p⟩⟩
  let r := q.induce {y | y ∈ sideInterior G U S} hsupport
  let t := r.map (sideInteriorHom G U S)
  refine ⟨(sideInteriorHom G U S) ⟨u.val, hsupport u.val q.end_mem_support⟩, ?_, ?_⟩
  · exact (mem_restrictBoundary _ _ _).2 huU
  · exact ⟨t⟩

/-- All components left after deleting the input boundary of the actual side
shape meet its output boundary, as required by report 97, Lemma 3. -/
theorem sideGraph_no_floating (G : SimpleGraph α) (U S : Finset α)
    (C : (outsideGraph (sideGraph G U S) (sideBoundary G U S S)).ConnectedComponent) :
    ∃ u ∈ C.supp, u.val ∈ sideBoundary G U S U := by
  obtain ⟨x, hxC⟩ := C.nonempty_supp
  obtain ⟨u, huU, hxu⟩ := sideGraph_outside_reaches_boundary G U S x
  refine ⟨u, ?_, huU⟩
  apply (C.mem_supp_iff u).2
  exact (SimpleGraph.ConnectedComponent.sound hxu).symm.trans ((C.mem_supp_iff x).1 hxC)

/-- Every component after deleting the input boundary meets the output boundary. -/
def NoFloatingAt (G : SimpleGraph α) (S U : Finset α) : Prop :=
  ∀ C : (outsideGraph G S).ConnectedComponent, ∃ u ∈ C.supp, u.val ∈ U

theorem noFloatingAt_reaches {G : SimpleGraph α} {S U : Finset α}
    (hnf : NoFloatingAt G S U) (x : {x : α // x ∉ S}) :
    ∃ u : {x : α // x ∉ S}, u.val ∈ U ∧ (outsideGraph G S).Reachable x u := by
  obtain ⟨u, huC, huU⟩ := hnf ((outsideGraph G S).connectedComponentMk x)
  exact ⟨u, huU, (SimpleGraph.ConnectedComponent.exact huC).symm⟩

/-- The precise combinatorial source of the power saving in the side creation
Gram estimate: a nonempty changed-role set disjoint from the output boundary
has an unchanged neighbor outside the input boundary. -/
theorem changed_set_has_unchanged_neighbor {G : SimpleGraph α} {S U : Finset α}
    (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (T : Finset α) (hne : T.Nonempty) (hTU : ∀ x ∈ T, x ∉ U) :
    ∃ x ∈ T, ∃ y, y ∉ T ∧ y ∉ S ∧ G.Adj x y := by
  classical
  by_contra hn
  obtain ⟨x, hxT⟩ := hne
  by_cases hxS : x ∈ S
  · have hsep : Separates G S U (S \ T) := by
      intro u v hu hv ⟨p⟩
      have huT : u.val ∈ T := by
        by_contra h
        exact u.property (Finset.mem_sdiff.2 ⟨hu, h⟩)
      have hclosed : ∀ {a b : {z : α // z ∉ S \ T}},
          (outsideGraph G (S \ T)).Adj a b → a.val ∈ T → b.val ∈ T := by
        intro a b hab ha
        by_contra hb
        have hbS : b.val ∈ S := by
          by_contra hbS
          exact hn ⟨a.val, ha, b.val, hb, hbS, hab⟩
        exact b.property (Finset.mem_sdiff.2 ⟨hbS, hb⟩)
      have hvT := walk_preserves_predicate hclosed p huT
      exact hTU v.val hvT hv
    have hstrict : S \ T ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.2
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      have hxST : x ∈ S \ T := heq.symm ▸ hxS
      exact (Finset.mem_sdiff.1 hxST).2 hxT
    have hcard := Finset.card_lt_card hstrict
    have hbound := separator_card_bound hsep
    have hsize := hmin.2
    omega
  · obtain ⟨u, huU, ⟨p⟩⟩ := noFloatingAt_reaches hnf ⟨x, hxS⟩
    have hclosed : ∀ {a b : {z : α // z ∉ S}},
        (outsideGraph G S).Adj a b → a.val ∈ T → b.val ∈ T := by
      intro a b hab ha
      by_contra hb
      exact hn ⟨a.val, ha, b.val, hb, b.property, hab⟩
    have huT := walk_preserves_predicate hclosed p hxT
    exact hTU u.val huT huU

theorem nonisolated_of_side_hypotheses {G : SimpleGraph α} {S U : Finset α}
    (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    {x : α} (hx : x ∉ U) : ∃ y, G.Adj x y := by
  classical
  obtain ⟨z, hz, y, _, _, hzy⟩ := changed_set_has_unchanged_neighbor hmin hnf {x}
    (Finset.singleton_nonempty x) (by intro z hz; simpa only [Finset.mem_singleton.1 hz] using hx)
  exact ⟨y, Finset.mem_singleton.1 hz ▸ hzy⟩

/-- The unchanged-neighbor statement instantiated on the exact side shape. -/
theorem sideGraph_changed_set_has_unchanged_neighbor {G : SimpleGraph α}
    {U V S : Finset α} (hS : IsMinimumSeparator G U V S)
    (T : Finset {x : α // x ∈ sideVertices G U S}) (hne : T.Nonempty)
    (hTU : ∀ x ∈ T, x ∉ sideBoundary G U S U) :
    ∃ x ∈ T, ∃ y, y ∉ T ∧ y ∉ sideBoundary G U S S ∧ (sideGraph G U S).Adj x y :=
  changed_set_has_unchanged_neighbor (sideGraph_minimum_separator hS).symm
    (sideGraph_no_floating G U S) T hne hTU

/-- Every side role outside its output boundary is incident to an edge; common
boundary isolates remain allowed. -/
theorem sideGraph_nonisolated {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S)
    {x : {x : α // x ∈ sideVertices G U S}} (hx : x ∉ sideBoundary G U S U) :
    ∃ y, (sideGraph G U S).Adj x y :=
  nonisolated_of_side_hypotheses (sideGraph_minimum_separator hS).symm
    (sideGraph_no_floating G U S) hx

/-- The explicit neighbor required for the normalized-column sign gauge. -/
theorem minimum_separator_has_side_neighbor {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) {z : α} (hzS : z ∈ S) (hzU : z ∉ U) :
    ∃ x, x ∈ sideInterior G U S ∧ x ∉ S ∧ G.Adj z x := by
  let z' : {x : α // x ∈ sideVertices G U S} := ⟨z, Finset.mem_union_left _ hzS⟩
  have hz'U : z' ∉ sideBoundary G U S U := by
    intro h
    exact hzU ((mem_restrictBoundary _ _ _).1 h)
  obtain ⟨x, hzx⟩ := sideGraph_nonisolated hS hz'U
  have hxS : x.val ∉ S := fun hxS => hzx.2.2.2 ⟨hzS, hxS⟩
  exact ⟨x.val, (Finset.mem_union.1 x.property).resolve_left hxS, hxS, hzx.1⟩

/-- The number of side roles outside its input register is exactly the number
of roles in the corresponding union of separator components. -/
theorem sideGraph_interior_card (G : SimpleGraph α) (U S : Finset α) :
    Fintype.card {x : α // x ∈ sideVertices G U S} - (sideBoundary G U S S).card =
      (sideInterior G U S).card := by
  classical
  have hdisj : Disjoint S (sideInterior G U S) := by
    rw [Finset.disjoint_left]
    intro x hxS hxI
    exact sideInterior_not_mem_separator hxI hxS
  have hcard : (sideVertices G U S).card = S.card + (sideInterior G U S).card :=
    Finset.card_union_of_disjoint hdisj
  have hS : (sideBoundary G U S S).card = S.card :=
    card_restrictBoundary Finset.subset_union_left
  rw [Fintype.card_coe, hS, hcard]
  omega

/-- A vertex lies in an original component missing both boundaries. -/
def BoundaryFreeVertex (G : SimpleGraph α) (U V : Finset α) (x : α) : Prop :=
  ∀ y, G.Reachable x y → y ∉ U ∧ y ∉ V

/-- At a minimum separator, a floating component is unattached precisely when
it comes from a globally boundary-free original component. -/
theorem floating_not_attached_iff_boundary_free {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S)
    {C : (outsideGraph G S).ConnectedComponent} (hf : IsFloating G U V S C)
    (x : {x : α // x ∉ S}) (hxC : x ∈ C.supp) :
    ¬ IsAttached G S C ↔ BoundaryFreeVertex G U V x.val := by
  constructor
  · intro hna y ⟨p⟩
    have hyC := walk_preserves_predicate (componentVertices_closed_of_not_attached hna) p
      (show x.val ∈ componentVertices G S C from ⟨x.property, hxC⟩)
    obtain ⟨hyS, hyC⟩ := hyC
    exact hf ⟨y, hyS⟩ hyC
  · intro hglobal ⟨y, hyC, z, hzS, hyz⟩
    have hxy : (outsideGraph G S).Reachable x y :=
      SimpleGraph.ConnectedComponent.exact (((C.mem_supp_iff x).1 hxC).trans
        ((C.mem_supp_iff y).1 hyC).symm)
    obtain ⟨p⟩ := hxy
    have hxyG : G.Reachable x.val y.val :=
      ⟨p.map (SimpleGraph.Embedding.induce {x : α | x ∉ S}).toHom⟩
    obtain ⟨u, huU, hzu⟩ := (minimum_separator_reaches_boundaries hS hzS).1
    exact (hglobal u (hxyG.trans (hyz.reachable.trans hzu))).1 huU

end GraphMatrices
