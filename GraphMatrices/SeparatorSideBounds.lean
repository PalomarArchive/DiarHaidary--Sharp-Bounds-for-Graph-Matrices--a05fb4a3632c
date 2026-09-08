import GraphMatrices.SeparatorSideMatrix
import GraphMatrices.SeparatorSideIso

/-! The normalized-column gauge and side mean bound for the literal LDR factors. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColorProjectionNorm SeparatorGauge ColoredSecondMoment

variable {α : Type*} [Fintype α] [DecidableEq α] {n r : ℕ}

theorem side_part_output_or_neighbor {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x) (x : Scope tag k) :
    x ∈ Set.range (scopeBoundary tag k boundary hb) ∨ ∃ y, (partGraph G tag k).Adj x y := by
  by_cases hxU : x.val ∈ U
  · obtain ⟨i, hi⟩ := hcover x.val hxU
    exact Or.inl ⟨i, Subtype.ext hi⟩
  · let e := scopeSideIso G U S tag k h0 hk hne
    have hx : e x ∉ sideBoundary G U S U := by
      intro hu
      exact hxU ((mem_restrictBoundary (sideVertices G U S) U (e x)).1 hu)
    obtain ⟨y, hy⟩ := sideGraph_nonisolated hS hx
    exact Or.inr ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy⟩

theorem side_part_input_visible {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x) {t : ℕ} (order : Fin t ≃ Part tag 0) :
    InputVisible (partGraph G tag k) (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order) :=
  fun j => side_part_output_or_neighbor hS tag k hne h0 hk boundary hb hcover _

theorem side_part_no_isolated_interior {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x) {t : ℕ} (order : Fin t ≃ Part tag 0) :
    FourierColorProjection.NoIsolatedInterior (partGraph G tag k)
      (boundarySet (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order)) := by
  intro x
  rcases side_part_output_or_neighbor hS tag k hne h0 hk boundary hb hcover x with hx | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inr hx

theorem actual_sideFactor_gauge {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (χ : Fin n → Option α) (a b : Part tag 0 → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (sideSignMatrix G tag k boundary hb χ σ) a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (sideSignMatrix G tag k boundary hb χ σ) a‖) else 0 :=
  sideSignMatrix_gauge G tag k hne boundary hb (Fintype.equivFin (Part tag 0)).symm
    (side_part_input_visible hS tag k hne h0 hk boundary hb hcover _) χ a b

theorem poolSize_scopePools (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4)
    (x : Scope tag k) : poolSize (scopePools χ tag k) x = poolSize χ x.val := by
  unfold poolSize
  congr 1
  ext i
  simp [scopePools]

theorem scope_card_sub_separator (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0) :
    Fintype.card (Scope tag k) - Fintype.card (Part tag 0) = Fintype.card (Part tag k) := by
  have hd : Disjoint ({x | tag x = 0} : Finset α) ({x | tag x = k} : Finset α) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact hne (hy'.symm.trans hx')
  have hu : ({x | tag x = 0 ∨ tag x = k} : Finset α) =
      ({x | tag x = 0} : Finset α) ∪ ({x | tag x = k} : Finset α) := by ext; simp
  have hc : Fintype.card (Scope tag k) = Fintype.card (Part tag 0) + Fintype.card (Part tag k) := by
    simpa only [Fintype.card_subtype, ← hu] using (Finset.card_union_of_disjoint hd)
  omega

theorem sideFactor_mean_lower {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (tag : α → Fin 4) (k : Fin 4) (hne : k ≠ 0)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (hcover : ∀ x ∈ U, ∃ i, boundary i = x)
    (χ : Fin n → Option α) (a : Part tag 0 → Fin n) (ha : ∀ z, χ (a z) = some z.val)
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    Real.sqrt ((m : ℝ) ^ Fintype.card (Part tag k) / 2) / (4 * (9 : ℝ) ^ shapeEdgeCount (partGraph G tag k)) ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (sideSignMatrix G tag k boundary hb χ σ) a‖) := by
  let order := (Fintype.equivFin (Part tag 0)).symm
  have hc := side_part_no_isolated_interior hS tag k hne h0 hk boundary hb hcover order
  have hvalid : ∀ j, scopePools χ tag k (a (order j)) = some (separatorEmbedding tag k order j) := by
    intro j
    apply (restrictPools_eq_some_iff χ _ _ _).2
    exact ha (order j)
  have hm' : ∀ x, poolSize (scopePools χ tag k) x = m := by
    intro x
    rw [poolSize_scopePools]
    exact hm x.val
  have h := pool_column_mean_lower (partGraph G tag k) (scopeBoundary tag k boundary hb)
    (separatorEmbedding tag k order) hc (scopePools χ tag k) (fun j => a (order j)) hvalid m hm0 hm'
  rw [scope_card_sub_separator tag k hne] at h
  simpa only [sideSignMatrix_column G tag k hne boundary hb order] using h

def sideLowerConstant (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) (m : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) ^ Fintype.card (Part tag k) / 2) /
    (4 * (9 : ℝ) ^ shapeEdgeCount (partGraph G tag k))

theorem sideLowerConstant_pos (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (m : ℕ) (hm : 0 < m) : 0 < sideLowerConstant G tag k m := by
  unfold sideLowerConstant
  positivity

def ValidSeparator (χ : Fin n → Option α) (tag : α → Fin 4) (a : Part tag 0 → Fin n) : Prop :=
  ∀ z, χ (a z) = some z.val

theorem exists_validSeparator (χ : Fin n → Option α) (tag : α → Fin 4)
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    ∃ a, ValidSeparator χ tag a := by
  have hex : ∀ z : Part tag 0, ∃ i : Fin n, χ i = some z.val := by
    intro z
    have hp : 0 < (Finset.univ.filter (fun i => χ i = some z.val)).card := by
      change 0 < poolSize χ z.val
      rw [hm]
      exact hm0
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  choose a ha using hex
  exact ⟨a, ha⟩

theorem diagonalFactor_zero_of_invalid (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (a : Part tag 0 → Fin n) (ha : ¬ ValidSeparator χ tag a) :
    diagonalFactor G tag χ W hW a = 0 := by
  have hz : ¬ ScopeColored χ (separatorScope tag a) := by
    intro h
    apply ha
    intro z
    exact h ⟨z.val, Or.inl z.property⟩
  simp [diagonalFactor, zeroTerm, hz]

theorem leftFactor_gauge {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (left : Fin r ↪ α)
    (hl : ∀ i, left i ∈ U) (hcover : ∀ x ∈ U, ∃ i, left i = x)
    (χ : Fin n → Option α) (a b : Part (separatorTag G U V S) 0 → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (leftFactor G (separatorTag G U V S) left (separatorTag_left_boundary left hl)
        χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric) a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (leftFactor G (separatorTag G U V S) left (separatorTag_left_boundary left hl)
          χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric) a‖) else 0 :=
  actual_sideFactor_gauge hS _ 1 (by decide) (separatorTag_zero G U V S)
    separatorTag_one left _ hcover χ a b

theorem rightFactor_gauge {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) {s : ℕ} (right : Fin s ↪ α)
    (hr : ∀ i, right i ∈ V) (hcover : ∀ x ∈ V, ∃ i, right i = x)
    (χ : Fin n → Option α) (a b : Part (separatorTag G U V S) 0 → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (rightFactor G (separatorTag G U V S) right (separatorTag_right_boundary hS.1 right hr)
        χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric).transpose a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (rightFactor G (separatorTag G U V S) right (separatorTag_right_boundary hS.1 right hr)
          χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric).transpose a‖) else 0 :=
  actual_sideFactor_gauge hS.symm _ 2 (by decide) (separatorTag_zero G U V S)
    (separatorTag_two hS.1) right _ hcover χ a b

theorem leftFactor_mean_lower {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) (left : Fin r ↪ α)
    (hl : ∀ i, left i ∈ U) (hcover : ∀ x ∈ U, ∃ i, left i = x)
    (χ : Fin n → Option α) (a : Part (separatorTag G U V S) 0 → Fin n)
    (ha : ValidSeparator χ _ a) (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    sideLowerConstant G (separatorTag G U V S) 1 m ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (leftFactor G (separatorTag G U V S) left (separatorTag_left_boundary left hl)
          χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric) a‖) :=
  sideFactor_mean_lower hS _ 1 (by decide) (separatorTag_zero G U V S)
    separatorTag_one left _ hcover χ a ha m hm0 hm

theorem rightFactor_mean_lower {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) {s : ℕ} (right : Fin s ↪ α)
    (hr : ∀ i, right i ∈ V) (hcover : ∀ x ∈ V, ∃ i, right i = x)
    (χ : Fin n → Option α) (a : Part (separatorTag G U V S) 0 → Fin n)
    (ha : ValidSeparator χ _ a) (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    sideLowerConstant G (separatorTag G U V S) 2 m ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (rightFactor G (separatorTag G U V S) right (separatorTag_right_boundary hS.1 right hr)
          χ (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric).transpose a‖) :=
  sideFactor_mean_lower hS.symm _ 2 (by decide) (separatorTag_zero G U V S)
    (separatorTag_two hS.1) right _ hcover χ a ha m hm0 hm

end
end GraphMatrices.SeparatorFactorization
