import GraphMatrices.FiberTensorization

/-! Actual edge ownership and the floating-component product in the separator diagonal. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColorProjectionNorm OffDiagonalModel

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem floating_edge_has_interior (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet) :
    ∃ x : Part (separatorTag G U V S) 3, x.val ∈ Sym2.map Subtype.val e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases x.property with hx | hx
    · have hy : separatorTag G U V S y.val = 3 := by simpa [edgeClass_mk, hx] using he.2
      exact ⟨⟨y.val, hy⟩, by simp⟩
    · exact ⟨⟨x.val, hx⟩, by simp⟩

def floatingEdgeInterior (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet) : Part (separatorTag G U V S) 3 :=
  Classical.choose (floating_edge_has_interior G U V S e)

theorem floatingEdgeInterior_mem (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet) :
    (floatingEdgeInterior G U V S e).val ∈ Sym2.map Subtype.val e.val :=
  Classical.choose_spec (floating_edge_has_interior G U V S e)

def floatingEdgeOwner (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet) : FloatingComponent G U V S :=
  floatingComponentOf G U V S (floatingEdgeInterior G U V S e)

theorem floatingComponent_eq_of_same_edge (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet)
    (x y : Part (separatorTag G U V S) 3)
    (hx : x.val ∈ Sym2.map Subtype.val e.val) (hy : y.val ∈ Sym2.map Subtype.val e.val) :
    floatingComponentOf G U V S x = floatingComponentOf G U V S y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact congrArg (floatingComponentOf G U V S) (Subtype.ext (hx.trans hy.symm))
    · exact floatingComponentOf_eq_of_adj G U V S x y (by simpa [hx, hy] using he.1)
    · exact floatingComponentOf_eq_of_adj G U V S x y (by simpa [hx, hy] using he.1.symm)
    · exact congrArg (floatingComponentOf G U V S) (Subtype.ext (hx.trans hy.symm))

theorem floatingComponent_eq_edgeOwner (G : SimpleGraph α) (U V S : Finset α)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet)
    (x : Part (separatorTag G U V S) 3) (hx : x.val ∈ Sym2.map Subtype.val e.val) :
    floatingComponentOf G U V S x = floatingEdgeOwner G U V S e :=
  floatingComponent_eq_of_same_edge G U V S e x (floatingEdgeInterior G U V S e) hx
    (floatingEdgeInterior_mem G U V S e)

def floatingEdgeValue {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n)
    (b : Part (separatorTag G U V S) 3 → Fin n)
    (e : (partGraph G (separatorTag G U V S) 3).edgeSet) : ℝ :=
  edgeWeight W hW (joinScope (separatorTag G U V S) 3 a b) e.val

theorem floatingEdgeValue_local {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n) :
    EdgeLocal (floatingComponentOf G U V S) (floatingEdgeOwner G U V S)
      (floatingEdgeValue G U V S W hW a) := by
  intro e b c heq
  have hlabels (x : Scope (separatorTag G U V S) 3) (hx : x ∈ e.val) :
      joinScope (separatorTag G U V S) 3 a b x = joinScope (separatorTag G U V S) 3 a c x := by
    unfold joinScope
    split_ifs with hx0
    · rfl
    · apply heq
      apply floatingComponent_eq_edgeOwner G U V S e
      exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    unfold floatingEdgeValue
    simp only [edgeWeight_mk]
    rw [hlabels x (by simp), hlabels y (by simp)]

theorem scopeColored_join_iff {n : ℕ} (χ : Fin n → Option α)
    (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0)
    (a : Part tag 0 → Fin n) (b : Part tag k → Fin n) :
    ScopeColored χ (joinScope tag k a b) ↔
      ValidSeparator χ tag a ∧ ∀ x : Part tag k, χ (b x) = some x.val := by
  constructor
  · intro h
    constructor
    · intro z
      have hz := h ⟨z.val, Or.inl z.property⟩
      simpa only [joinScope, z.property, dif_pos] using hz
    · intro x
      have hx := h ⟨x.val, Or.inr x.property⟩
      simpa [joinScope, x.property, hk] using hx
  · rintro ⟨ha, hb⟩ x
    unfold joinScope
    split_ifs with hx
    · exact ha ⟨x.val, hx⟩
    · exact hb ⟨x.val, x.property.resolve_left hx⟩

theorem floatingTerm_eq_product {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (b : Part (separatorTag G U V S) 3 → Fin n) :
    floatingTerm G (separatorTag G U V S) χ W hW a b =
      if ∀ x, χ (b x) = some x.val then
        ∏ e : (partGraph G (separatorTag G U V S) 3).edgeSet, floatingEdgeValue G U V S W hW a b e else 0 := by
  unfold floatingTerm
  simp only [scopeColored_join_iff χ _ 3 (by decide), ha, true_and]
  split_ifs
  · unfold shapeMonomial floatingEdgeValue
    exact Finset.prod_subtype _ (fun _ => SimpleGraph.mem_edgeFinset) _
  · rfl

def floatingComponentField {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n)
    (base : Part (separatorTag G U V S) 3 → Fin n) (C : FloatingComponent G U V S) : ℝ :=
  fiberField (floatingComponentOf G U V S) (floatingEdgeOwner G U V S)
    (floatingEdgeValue G U V S W hW a) (fun x i => χ i = some x.val) base C

set_option maxHeartbeats 1000000 in
/-- Report 98 (3.2): the floating interior sum is exactly the product of the
scalar fields of the actual deleted-graph floating components. -/
theorem floating_sum_eq_product_components {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n) :
    (∑ b, floatingTerm G (separatorTag G U V S) χ W hW a b) =
      ∏ C : FloatingComponent G U V S, floatingComponentField G U V S χ W hW a base C := by
  simp_rw [floatingTerm_eq_product G U V S χ W hW a ha]
  unfold floatingComponentField
  convert! sum_product_tensorization (floatingComponentOf G U V S) (floatingEdgeOwner G U V S)
    (floatingEdgeValue G U V S W hW a) (floatingEdgeValue_local G U V S W hW a)
    (fun x i => χ i = some x.val) base using 1
  all_goals congr!

theorem diagonalFactor_eq_component_product {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n) :
    diagonalFactor G (separatorTag G U V S) χ W hW a =
      zeroTerm G (separatorTag G U V S) χ W hW a *
        ∏ C : FloatingComponent G U V S, floatingComponentField G U V S χ W hW a base C := by
  unfold diagonalFactor
  rw [floating_sum_eq_product_components G U V S χ W hW a ha base]

theorem abs_zeroTerm_eq_one {n : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (a : Part tag 0 → Fin n) (ha : ValidSeparator χ tag a)
    (σ : EdgeCoordinate n → Bool) :
    |zeroTerm G tag χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric a| = 1 := by
  have hc : ScopeColored χ (separatorScope tag a) := fun x => ha ⟨x.val, x.property.elim id id⟩
  rw [zeroTerm, if_pos hc, shapeMonomial_offDiagonal_eq _ _ hc.injective, Finset.abs_prod]
  have hs (b : Bool) : |Walsh.sign b| = 1 := by cases b <;> norm_num [Walsh.sign]
  simp only [hs, Finset.prod_const_one]

theorem abs_diagonalFactor_eq_product {n : ℕ} (G : SimpleGraph α) (U V S : Finset α)
    (χ : Fin n → Option α) (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n) (σ : EdgeCoordinate n → Bool) :
    |diagonalFactor G (separatorTag G U V S) χ (offDiagonalInput σ)
      (offDiagonalInput_isSignMatrix σ).symmetric a| =
      ∏ C : FloatingComponent G U V S, |floatingComponentField G U V S χ (offDiagonalInput σ)
        (offDiagonalInput_isSignMatrix σ).symmetric a base C| := by
  rw [diagonalFactor_eq_component_product G U V S χ _ _ a ha base, abs_mul,
    abs_zeroTerm_eq_one G _ χ a ha σ, one_mul, Finset.abs_prod]

end
end GraphMatrices.SeparatorFactorization
