import GraphMatrices.ColorProjectionNorm
import GraphMatrices.FloatingComponents

/-! Sign symmetries of actual colored graph columns at separator inputs. -/

open scoped Classical BigOperators RealInnerProductSpace

namespace GraphMatrices.SeparatorGauge

noncomputable section

open ColorProjectionNorm MatrixAverageContraction

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

/-- Flip exactly one edge-role block at one prescribed separator label. -/
def columnEdgeMask (χ : Fin n → Option α) (z x : α) (b : Fin n)
    (e : OffDiagonalModel.EdgeCoordinate n) : Bool :=
  decide (poolPair χ e.val = some s(z, x) ∧ b ∈ e.val)

theorem colored_role_label_ne (χ : Fin n → Option α) (φ : α → Fin n)
    (hc : PoolColored χ φ) {z x : α} {b : Fin n}
    (hb : χ b = some z) (hx : x ≠ z) : φ x ≠ b := by
  intro heq
  have h := hc x
  rw [heq, hb] at h
  exact hx (Option.some.inj h).symm

theorem columnEdgeMask_hit (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ) (hc : PoolColored χ φ)
    (z x : α) (hzx : G.Adj z x) (e : G.edgeSet) :
    columnEdgeMask χ z x (φ z) (embeddingEdge G φ hφ e) =
      decide (e = (⟨s(z, x), hzx⟩ : G.edgeSet)) := by
  have hm : poolPair χ (Sym2.map φ e.val) = some e.val := by
    simpa using poolPair_map_of_roleMap χ φ id hc e.val
  unfold columnEdgeMask
  simp only [embeddingEdge_val, hm, Option.some.injEq]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    exact Subtype.ext h.1
  · intro he
    subst e
    simp

theorem columnEdgeMask_miss (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ) (hc : PoolColored χ φ)
    (z x : α) (hzx : G.Adj z x) (b : Fin n) (hb : χ b = some z)
    (hz : φ z ≠ b) (e : G.edgeSet) :
    columnEdgeMask χ z x b (embeddingEdge G φ hφ e) = false := by
  have hm : poolPair χ (Sym2.map φ e.val) = some e.val := by
    simpa using poolPair_map_of_roleMap χ φ id hc e.val
  have hx : φ x ≠ b := colored_role_label_ne χ φ hc hb hzx.ne.symm
  unfold columnEdgeMask
  simp only [embeddingEdge_val, hm, Option.some.injEq, decide_eq_false_iff_not]
  rintro ⟨he, hbmem⟩
  rw [he] at hbmem
  simpa [Sym2.mem_iff, Ne.symm hz, Ne.symm hx] using hbmem

theorem sign_xor_multiplier (a b : Bool) :
    Walsh.sign (Bool.xor a b) = (if a then -1 else 1) * Walsh.sign b := by
  cases a <;> cases b <;> norm_num [Walsh.sign]

theorem shapeMonomial_xorFlip (G : SimpleGraph α) (φ : α → Fin n)
    (hφ : Function.Injective φ) (mask σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G (OffDiagonalModel.offDiagonalInput (xorFlip mask σ))
        (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ =
      (∏ e : G.edgeSet, if mask (embeddingEdge G φ hφ e) then (-1 : ℝ) else 1) *
        shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
          (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ := by
  rw [shapeMonomial_offDiagonal_eq G φ hφ, shapeMonomial_offDiagonal_eq G φ hφ]
  change (∏ e : G.edgeSet, Walsh.sign (Bool.xor (mask (embeddingEdge G φ hφ e))
    (σ (embeddingEdge G φ hφ e)))) = _
  simp_rw [sign_xor_multiplier]
  rw [Finset.prod_mul_distrib]

theorem shapeMonomial_column_flip_hit (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ) (hc : PoolColored χ φ)
    (z x : α) (hzx : G.Adj z x) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G (OffDiagonalModel.offDiagonalInput (xorFlip (columnEdgeMask χ z x (φ z)) σ))
        (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ =
      -shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ := by
  rw [shapeMonomial_xorFlip G φ hφ]
  simp_rw [columnEdgeMask_hit G χ φ hφ hc z x hzx]
  simp

theorem shapeMonomial_column_flip_miss (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ) (hc : PoolColored χ φ)
    (z x : α) (hzx : G.Adj z x) (b : Fin n) (hb : χ b = some z)
    (hz : φ z ≠ b) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G (OffDiagonalModel.offDiagonalInput (xorFlip (columnEdgeMask χ z x b) σ))
        (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ =
      shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ := by
  rw [shapeMonomial_xorFlip G φ hφ]
  simp_rw [columnEdgeMask_miss G χ φ hφ hc z x hzx b hb hz]
  simp

theorem pool_entry_flip_hit (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (row : Fin r → Fin n) (j : Fin s) (x : α)
    (hjx : G.Adj (right j) x) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    poolSignGraphMatrix G left right χ (xorFlip (columnEdgeMask χ (right j) x (a j)) σ) row a =
      -poolSignGraphMatrix G left right χ σ row a := by
  unfold poolSignGraphMatrix poolGraphMatrix
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro φ _
  split_ifs with h
  · have hz := h.1.2.2 j
    rw [← hz]
    exact shapeMonomial_column_flip_hit G χ φ h.1.1 h.2 (right j) x hjx σ
  · simp

theorem pool_entry_flip_miss (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a b : Fin s → Fin n) (row : Fin r → Fin n) (j : Fin s) (x : α)
    (hjx : G.Adj (right j) x) (hb : χ (b j) = some (right j)) (hab : a j ≠ b j)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    poolSignGraphMatrix G left right χ (xorFlip (columnEdgeMask χ (right j) x (b j)) σ) row a =
      poolSignGraphMatrix G left right χ σ row a := by
  unfold poolSignGraphMatrix poolGraphMatrix
  apply Finset.sum_congr rfl
  intro φ _
  split_ifs with h
  · exact shapeMonomial_column_flip_miss G χ φ h.1.1 h.2 (right j) x hjx (b j) hb
      (by rw [h.1.2.2 j]; exact hab) σ
  · rfl

theorem pool_entry_zero_of_shared_mismatch (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (row : Fin r → Fin n) (a : Fin s → Fin n)
    (i : Fin r) (j : Fin s) (hij : left i = right j) (hne : row i ≠ a j)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    poolSignGraphMatrix G left right χ σ row a = 0 := by
  unfold poolSignGraphMatrix poolGraphMatrix
  apply Finset.sum_eq_zero
  intro φ _
  split_ifs with h
  · exact False.elim (hne (by rw [← h.1.2.1 i, hij, h.1.2.2 j]))
  · rfl

section Columns

variable {ι κ : Type*} [Fintype ι]

def column (M : Matrix ι κ ℝ) (a : κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => M i a)

@[simp] theorem column_apply (M : Matrix ι κ ℝ) (a : κ) (i : ι) : column M a i = M i a := rfl

def normalizedColumn (M : Matrix ι κ ℝ) (a : κ) : EuclideanSpace ℝ ι :=
  ‖column M a‖⁻¹ • column M a

def columnPairing (M : Matrix ι κ ℝ) (a b : κ) : ℝ :=
  inner ℝ (column M b) (normalizedColumn M a)

theorem columnPairing_self (M : Matrix ι κ ℝ) (a : κ) :
    columnPairing M a a = ‖column M a‖ := by
  rw [columnPairing, normalizedColumn, inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases h : ‖column M a‖ = 0
  · simp [h]
  · field_simp

end Columns

theorem pool_column_flip_hit (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (j : Fin s) (x : α) (hjx : G.Adj (right j) x)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    column (poolSignGraphMatrix G left right χ (xorFlip (columnEdgeMask χ (right j) x (a j)) σ)) a =
      -column (poolSignGraphMatrix G left right χ σ) a := by
  ext row
  exact pool_entry_flip_hit G left right χ a row j x hjx σ

theorem pool_column_flip_miss (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a b : Fin s → Fin n) (j : Fin s) (x : α)
    (hjx : G.Adj (right j) x) (hb : χ (b j) = some (right j)) (hab : a j ≠ b j)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    column (poolSignGraphMatrix G left right χ (xorFlip (columnEdgeMask χ (right j) x (b j)) σ)) a =
      column (poolSignGraphMatrix G left right χ σ) a := by
  ext row
  exact pool_entry_flip_miss G left right χ a b row j x hjx hb hab σ

theorem pool_column_pairing_flip (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a b : Fin s → Fin n) (j : Fin s) (x : α)
    (hjx : G.Adj (right j) x) (hb : χ (b j) = some (right j)) (hab : a j ≠ b j)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    columnPairing (poolSignGraphMatrix G left right χ
      (xorFlip (columnEdgeMask χ (right j) x (b j)) σ)) a b =
      -columnPairing (poolSignGraphMatrix G left right χ σ) a b := by
  unfold columnPairing normalizedColumn
  rw [pool_column_flip_hit G left right χ b j x hjx,
    pool_column_flip_miss G left right χ a b j x hjx hb hab]
  rw [inner_neg_left]

theorem expected_pool_column_pairing_zero_of_neighbor (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a b : Fin s → Fin n) (j : Fin s) (x : α)
    (hjx : G.Adj (right j) x) (hb : χ (b j) = some (right j)) (hab : a j ≠ b j) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (poolSignGraphMatrix G left right χ σ) a b) = 0 := by
  have h := independent_expect_xorFlip (columnEdgeMask χ (right j) x (b j))
    (fun σ => columnPairing (poolSignGraphMatrix G left right χ σ) a b)
  simp_rw [pool_column_pairing_flip G left right χ a b j x hjx hb hab,
    FiniteLaw.expect_neg] at h
  linarith

theorem pool_column_zero_of_bad_pool (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (b : Fin s → Fin n) (hb : ¬ ∀ j, χ (b j) = some (right j))
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    column (poolSignGraphMatrix G left right χ σ) b = 0 := by
  ext row
  exact poolGraphMatrix_zero_of_boundary G left right χ _ _ row b
    (fun h => hb h.2)

theorem pool_column_pairing_zero_of_shared (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a b : Fin s → Fin n) (i : Fin r) (j : Fin s)
    (hij : left i = right j) (hab : a j ≠ b j)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    columnPairing (poolSignGraphMatrix G left right χ σ) a b = 0 := by
  have hinner : inner ℝ (column (poolSignGraphMatrix G left right χ σ) b)
      (column (poolSignGraphMatrix G left right χ σ) a) = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro row _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, column]
    by_cases hrow : row i = a j
    · have hz := pool_entry_zero_of_shared_mismatch G left right χ row b i j hij
        (by rw [hrow]; exact hab) σ
      change poolSignGraphMatrix G left right χ σ row a *
        poolSignGraphMatrix G left right χ σ row b = 0
      rw [hz, mul_zero]
    · have hz := pool_entry_zero_of_shared_mismatch G left right χ row a i j hij hrow σ
      change poolSignGraphMatrix G left right χ σ row a *
        poolSignGraphMatrix G left right χ σ row b = 0
      rw [hz, zero_mul]
  rw [columnPairing, normalizedColumn, inner_smul_right, hinner, mul_zero]

/-- Every input role is either pinned in the output row or incident to a graph edge. -/
def InputVisible (G : SimpleGraph α) (left : Fin r ↪ α) (right : Fin s ↪ α) : Prop :=
  ∀ j, right j ∈ Set.range left ∨ ∃ x, G.Adj (right j) x

/-- Exact normalized-column gauge for actual colored graph matrices.
The stated combinatorial hypothesis is checked for minimum-separator sides below. -/
theorem expected_pool_column_gauge (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (hv : InputVisible G left right)
    (χ : Fin n → Option α) (a b : Fin s → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (poolSignGraphMatrix G left right χ σ) a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (poolSignGraphMatrix G left right χ σ) a‖) else 0 := by
  by_cases hba : b = a
  · subst b
    simp [columnPairing_self]
  · rw [if_neg hba]
    by_cases hb : ∀ j, χ (b j) = some (right j)
    · have hab : a ≠ b := Ne.symm hba
      have hdiff : ¬ ∀ j, a j = b j := fun h => hab (funext h)
      obtain ⟨j, hj⟩ := not_forall.mp hdiff
      rcases hv j with ⟨i, hij⟩ | ⟨x, hjx⟩
      · have hz (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :=
          pool_column_pairing_zero_of_shared G left right χ a b i j hij hj σ
        simp_rw [hz, FiniteLaw.expect_zero]
      · exact expected_pool_column_pairing_zero_of_neighbor G left right χ a b j x hjx (hb j) hj
    · have hz (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
          columnPairing (poolSignGraphMatrix G left right χ σ) a b = 0 := by
        rw [columnPairing, pool_column_zero_of_bad_pool G left right χ b hb σ, inner_zero_left]
      simp_rw [hz, FiniteLaw.expect_zero]

/-- A fixed enumeration of a finite boundary, with no imposed ambient order. -/
def finiteBoundary (A : Finset α) : Fin A.card ↪ α :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ A))

theorem mem_range_finiteBoundary (A : Finset α) (x : α) :
    x ∈ Set.range (finiteBoundary A) ↔ x ∈ A := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (A.equivFin.symm j).property
  · intro hx
    exact ⟨A.equivFin ⟨x, hx⟩, by simp [finiteBoundary]⟩

theorem side_input_visible {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    InputVisible (sideGraph G U S) (finiteBoundary (sideBoundary G U S U))
      (finiteBoundary (sideBoundary G U S S)) := by
  intro j
  by_cases hx : finiteBoundary (sideBoundary G U S S) j ∈ sideBoundary G U S U
  · exact Or.inl ((mem_range_finiteBoundary _ _).mpr hx)
  · exact Or.inr (sideGraph_nonisolated hS hx)

/-- Report 98's gauge identity instantiated at the actual graph on a minimum-separator side. -/
theorem expected_side_column_gauge {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S)
    (χ : Fin n → Option {x : α // x ∈ sideVertices G U S})
    (a b : Fin (sideBoundary G U S S).card → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      columnPairing (poolSignGraphMatrix (sideGraph G U S)
        (finiteBoundary (sideBoundary G U S U)) (finiteBoundary (sideBoundary G U S S)) χ σ) a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (poolSignGraphMatrix (sideGraph G U S)
          (finiteBoundary (sideBoundary G U S U)) (finiteBoundary (sideBoundary G U S S)) χ σ) a‖) else 0 :=
  expected_pool_column_gauge (sideGraph G U S) _ _ (side_input_visible hS) χ a b

end

end GraphMatrices.SeparatorGauge
