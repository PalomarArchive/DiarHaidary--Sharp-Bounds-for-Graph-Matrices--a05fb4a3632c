import GraphMatrices.SeparatorGauge
import GraphMatrices.WalshLocalDegree
import GraphMatrices.FinitePaleyZygmund

/-! Exact orthogonality and norm moments of pool-colored graph columns. -/

open scoped Classical BigOperators RealInnerProductSpace

namespace GraphMatrices.ColoredSecondMoment

noncomputable section

open ColorProjectionNorm SeparatorGauge FourierColorProjection FiniteLocalMoments

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def primitiveEdges (G : SimpleGraph α) (φ : α → Fin n) (hφ : Function.Injective φ) :
    Finset (OffDiagonalModel.EdgeCoordinate n) :=
  Finset.univ.map (embeddingEdge G φ hφ)

theorem primitiveEdges_card (G : SimpleGraph α) (φ : α → Fin n) (hφ : Function.Injective φ) :
    (primitiveEdges G φ hφ).card = shapeEdgeCount G := by
  simp [primitiveEdges, shapeEdgeCount, SimpleGraph.edgeFinset_card]

theorem shapeMonomial_eq_character (G : SimpleGraph α) (φ : α → Fin n)
    (hφ : Function.Injective φ) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
      (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ =
      Walsh.character (primitiveEdges G φ hφ) σ := by
  rw [shapeMonomial_offDiagonal_eq G φ hφ]
  unfold Walsh.character
  rw [Finset.prod_ite_mem_eq]
  simp [primitiveEdges]

theorem primitiveEdges_recovers_role (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ ψ : α → Fin n) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hcφ : PoolColored χ φ) (hcψ : PoolColored χ ψ)
    (he : primitiveEdges G φ hφ = primitiveEdges G ψ hψ)
    (x y : α) (hxy : G.Adj x y) : φ x = ψ x := by
  have hmem : embeddingEdge G φ hφ ⟨s(x, y), hxy⟩ ∈ primitiveEdges G ψ hψ := by
    rw [← he]
    exact Finset.mem_map.mpr ⟨⟨s(x, y), hxy⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨e, _, hedge⟩ := Finset.mem_map.mp hmem
  have hvals := congrArg Subtype.val hedge
  have hroles : e.val = s(x, y) := by
    have hmψ := poolPair_map_of_roleMap χ ψ id hcψ e.val
    have hmφ := poolPair_map_of_roleMap χ φ id hcφ s(x, y)
    apply Option.some.inj
    simpa using hmψ.symm.trans ((congrArg (poolPair χ) hvals).trans hmφ)
  have hpair : s(ψ x, ψ y) = s(φ x, φ y) := by
    simpa [embeddingEdge_val, hroles] using hvals
  rcases Sym2.eq_iff.mp hpair with hstraight | hswap
  · exact hstraight.1.symm
  · have hc := hcψ x
    rw [hswap.1, hcφ y] at hc
    exact False.elim (hxy.ne (Option.some.inj hc).symm)

theorem primitiveEdges_injective_on_compatible (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (row : Fin r → Fin n) (col : Fin s → Fin n)
    (φ ψ : α → Fin n) (hφ : Compatible left right row col φ) (hψ : Compatible left right row col ψ)
    (hcφ : PoolColored χ φ) (hcψ : PoolColored χ ψ)
    (he : primitiveEdges G φ hφ.1 = primitiveEdges G ψ hψ.1) : φ = ψ := by
  funext x
  rcases hcovered x with hx | ⟨y, hxy⟩
  · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hφ.2.1 i, hψ.2.1 i]
    · rw [hφ.2.2 j, hψ.2.2 j]
  · exact primitiveEdges_recovers_role G χ φ ψ hφ.1 hψ.1 hcφ hcψ he x y hxy

theorem shapeMonomial_pairing (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (row : Fin r → Fin n) (col : Fin s → Fin n)
    (φ ψ : α → Fin n) (hφ : Compatible left right row col φ) (hψ : Compatible left right row col ψ)
    (hcφ : PoolColored χ φ) (hcψ : PoolColored χ ψ) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ *
      shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric ψ) = if φ = ψ then 1 else 0 := by
  simp_rw [shapeMonomial_eq_character G φ hφ.1, shapeMonomial_eq_character G ψ hψ.1]
  rw [independentSignLaw_expect_eq_walsh, Walsh.character_orthogonality]
  have he : primitiveEdges G φ hφ.1 = primitiveEdges G ψ hψ.1 ↔ φ = ψ :=
    ⟨primitiveEdges_injective_on_compatible G left right hcovered χ row col φ ψ hφ hψ hcφ hcψ,
      fun h => by subst ψ; rfl⟩
  simp only [he]

theorem pool_entry_localDegree (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (row : Fin r → Fin n) (col : Fin s → Fin n) :
    HasLocalDegree (shapeEdgeCount G) (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      poolSignGraphMatrix G left right χ σ row col) := by
  unfold poolSignGraphMatrix poolGraphMatrix
  apply HasLocalDegree.sum_fintype
  intro φ
  by_cases h : Compatible left right row col φ ∧ PoolColored χ φ
  · simp only [if_pos h]
    apply HasLocalDegree.atom (primitiveEdges G φ h.1.1)
    · exact (primitiveEdges_card G φ h.1.1).le
    · intro σ τ hστ
      dsimp only
      rw [shapeMonomial_eq_character G φ h.1.1, shapeMonomial_eq_character G φ h.1.1]
      unfold Walsh.character
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ primitiveEdges G φ h.1.1
      · simp [he, hστ e he]
      · simp [he]
  · simpa only [if_neg h] using (HasLocalDegree.zero (k := shapeEdgeCount G)
      (ι := OffDiagonalModel.EdgeCoordinate n) (α := Bool))

/-- The entry variance is exactly its number of admissible colored embeddings. -/
theorem pool_entry_second_moment (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (row : Fin r → Fin n) (col : Fin s → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      poolSignGraphMatrix G left right χ σ row col ^ 2) =
      ∑ φ : α → Fin n, if Compatible left right row col φ ∧ PoolColored χ φ then (1 : ℝ) else 0 := by
  let t (φ : α → Fin n) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : ℝ :=
    if Compatible left right row col φ ∧ PoolColored χ φ then
      shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ else 0
  have hexpand (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      poolSignGraphMatrix G left right χ σ row col ^ 2 =
        ∑ φ : α → Fin n, ∑ ψ : α → Fin n, t φ σ * t ψ σ := by
    change (∑ φ, t φ σ) ^ 2 = _
    rw [pow_two, Finset.sum_mul_sum]
  have hpair (φ ψ : α → Fin n) :
      independentSignLaw.expect (fun σ => t φ σ * t ψ σ) =
        if φ = ψ then (if Compatible left right row col φ ∧ PoolColored χ φ then (1 : ℝ) else 0)
          else 0 := by
    by_cases heq : φ = ψ
    · subst ψ
      by_cases hp : Compatible left right row col φ ∧ PoolColored χ φ
      · simp only [t, if_pos hp, if_true]
        simpa using shapeMonomial_pairing G left right hcovered χ row col φ φ hp.1 hp.1 hp.2 hp.2
      · simp [t, hp]
    · by_cases hp : Compatible left right row col φ ∧ PoolColored χ φ
      · by_cases hq : Compatible left right row col ψ ∧ PoolColored χ ψ
        · simp only [t, if_pos hp, if_pos hq, if_neg heq]
          simpa [heq] using shapeMonomial_pairing G left right hcovered χ row col φ ψ hp.1 hq.1 hp.2 hq.2
        · simp [t, hq, heq]
      · simp [t, hp, heq]
  simp_rw [hexpand, expect_fintype_sum, hpair]
  apply Finset.sum_congr rfl
  intro φ _
  simp

theorem poolColored_injective (χ : Fin n → Option α) (φ : α → Fin n)
    (hc : PoolColored χ φ) : Function.Injective φ := by
  intro x y hxy
  apply Option.some.inj
  rw [← hc x, hxy, hc y]

def ColumnColored (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (φ : α → Fin n) : Prop :=
  (∀ j, φ (right j) = a j) ∧ PoolColored χ φ

/-- Summing over all output rows counts each input-fixed colored embedding once. -/
theorem sum_rows_compatible (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (a : Fin s → Fin n) (φ : α → Fin n) :
    (∑ row : Fin r → Fin n, if Compatible left right row a φ ∧ PoolColored χ φ then (1 : ℝ) else 0) =
      if ColumnColored right χ a φ then 1 else 0 := by
  by_cases hc : ColumnColored right χ a φ
  · have hrow (row : Fin r → Fin n) :
        Compatible left right row a φ ∧ PoolColored χ φ ↔ row = φ ∘ left := by
      constructor
      · intro h
        funext i
        exact (h.1.2.1 i).symm
      · intro h
        subst row
        exact ⟨⟨poolColored_injective χ φ hc.2, fun _ => rfl, hc.1⟩, hc.2⟩
    simp only [hrow, if_pos hc]
    simp
  · have hn (row : Fin r → Fin n) : ¬ (Compatible left right row a φ ∧ PoolColored χ φ) :=
      fun h => hc ⟨h.1.2.2, h.2⟩
    simp [hn, hc]

/-- The exact column variance, before specializing to equal role pools. -/
theorem pool_column_second_moment (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (a : Fin s → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 2) =
      ∑ φ : α → Fin n, if ColumnColored right χ a φ then (1 : ℝ) else 0 := by
  have hnorm (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 2 =
        ∑ row : Fin r → Fin n, poolSignGraphMatrix G left right χ σ row a ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, column, Real.norm_eq_abs]
  simp_rw [hnorm, expect_fintype_sum, pool_entry_second_moment G left right hcovered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  exact sum_rows_compatible left right χ a φ

def poolSize (χ : Fin n → Option α) (x : α) : ℕ :=
  (Finset.univ.filter (fun i => χ i = some x)).card

theorem sum_pool_indicator (χ : Fin n → Option α) (x : α) :
    (∑ i : Fin n, if χ i = some x then (1 : ℝ) else 0) = (poolSize χ x : ℝ) := by
  unfold poolSize
  rw [Finset.card_filter]
  push_cast
  rfl

def roleChoices (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (x : α) : Set (Fin n) :=
  {i | χ i = some x ∧ ∀ j, right j = x → i = a j}

theorem columnColored_iff_roleChoices (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (φ : α → Fin n) :
    ColumnColored right χ a φ ↔ ∀ x, φ x ∈ roleChoices right χ a x := by
  constructor
  · rintro ⟨ha, hc⟩ x
    exact ⟨hc x, fun j hj => by rw [← hj]; exact ha j⟩
  · intro h
    exact ⟨fun j => (h (right j)).2 j rfl, fun x => (h x).1⟩

theorem columnColored_count_product (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) :
    (∑ φ : α → Fin n, if ColumnColored right χ a φ then (1 : ℝ) else 0) =
      ∏ x : α, ∑ i : Fin n, if i ∈ roleChoices right χ a x then (1 : ℝ) else 0 := by
  have hc (φ : α → Fin n) :
      (if ColumnColored right χ a φ then (1 : ℝ) else 0) =
        ∏ x : α, if φ x ∈ roleChoices right χ a x then (1 : ℝ) else 0 := by
    have h := FiniteLaw.indicator_cylinder (roleChoices right χ a) φ
    simpa only [FiniteLaw.indicator, FiniteLaw.cylinder, Set.mem_setOf_eq,
      ← columnColored_iff_roleChoices] using h
  simp_rw [hc]
  exact (Fintype.prod_sum (fun x i => if i ∈ roleChoices right χ a x then (1 : ℝ) else 0)).symm

theorem roleChoices_count (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (ha : ∀ j, χ (a j) = some (right j)) (x : α) :
    (∑ i : Fin n, if i ∈ roleChoices right χ a x then (1 : ℝ) else 0) =
      if x ∈ Set.range right then 1 else (poolSize χ x : ℝ) := by
  by_cases hx : x ∈ Set.range right
  · obtain ⟨j, rfl⟩ := hx
    have hp (i : Fin n) : i ∈ roleChoices right χ a (right j) ↔ i = a j := by
      constructor
      · intro h
        exact h.2 j rfl
      · intro hi
        subst i
        exact ⟨ha j, fun k hk => by rw [right.injective hk]⟩
    simp only [hp]
    simp
  · have hp (i : Fin n) : i ∈ roleChoices right χ a x ↔ χ i = some x := by
      constructor
      · exact And.left
      · intro hi
        exact ⟨hi, fun j hj => False.elim (hx ⟨j, hj⟩)⟩
    simp only [hp, if_neg hx]
    exact sum_pool_indicator χ x

/-- Equal disjoint role pools give the exact number of free vertex labels. -/
theorem columnColored_count_equal_pools (right : Fin s ↪ α) (χ : Fin n → Option α)
    (a : Fin s → Fin n) (ha : ∀ j, χ (a j) = some (right j))
    (m : ℕ) (hm : ∀ x, poolSize χ x = m) :
    (∑ φ : α → Fin n, if ColumnColored right χ a φ then (1 : ℝ) else 0) =
      (m : ℝ) ^ (Fintype.card α - s) := by
  rw [columnColored_count_product]
  simp_rw [roleChoices_count right χ a ha, hm]
  let S : Finset α := Finset.univ.image right
  have hS (x : α) : x ∈ S ↔ x ∈ Set.range right := by simp [S, Set.mem_range]
  have hcard : S.card = s := by
    simp [S, Finset.card_image_of_injective _ right.injective]
  have hpoint (x : α) : (if x ∈ Set.range right then (1 : ℝ) else m) =
      if x ∈ Sᶜ then (m : ℝ) else 1 := by
    by_cases hx : x ∈ S <;> simp [← hS, hx]
  simp_rw [hpoint]
  rw [Finset.prod_ite_mem_eq]
  simp [Finset.card_compl, hcard]

/-- The exact second moment of a colored column in equal pools. -/
theorem pool_column_second_moment_equal_pools (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (a : Fin s → Fin n)
    (ha : ∀ j, χ (a j) = some (right j)) (m : ℕ) (hm : ∀ x, poolSize χ x = m) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 2) =
      (m : ℝ) ^ (Fintype.card α - s) := by
  rw [pool_column_second_moment G left right hcovered]
  exact columnColored_count_equal_pools right χ a ha m hm

section VectorMoments

variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

/-- The Hilbert-valued fourth-moment bound follows from scalar Bonami and Cauchy--Schwarz.
The coordinates need not be independent. -/
theorem sum_squares_fourth_moment_le {d : ℕ} (f : I → (E → Bool) → ℝ)
    (hf : ∀ i, HasLocalDegree d (f i)) :
    independentSignLaw.expect (fun σ => (∑ i, (f i σ) ^ 2) ^ 2) ≤
      (9 : ℝ) ^ d * (∑ i, independentSignLaw.expect (fun σ => (f i σ) ^ 2)) ^ 2 := by
  let v (i : I) := independentSignLaw.expect (fun σ => (f i σ) ^ 2)
  let C : ℝ := 9 ^ d
  have hC : 0 ≤ C := by positivity
  have hv (i : I) : 0 ≤ v i := FiniteLaw.expect_nonneg _ (fun σ => sq_nonneg _)
  have h4 (i : I) : independentSignLaw.expect (fun σ => ((f i σ) ^ 2) ^ 2) ≤ C * (v i) ^ 2 := by
    simpa [v, C, ← pow_mul] using (hf i).fourth_moment_le
  have hcross (i j : I) : independentSignLaw.expect (fun σ => (f i σ) ^ 2 * (f j σ) ^ 2) ≤
      C * v i * v j := by
    have hleft := FiniteLaw.expect_nonneg independentSignLaw
      (fun σ => mul_nonneg (sq_nonneg (f i σ)) (sq_nonneg (f j σ)))
    have hright : 0 ≤ C * v i * v j := mul_nonneg (mul_nonneg hC (hv i)) (hv j)
    apply (sq_le_sq₀ hleft hright).mp
    calc
      _ ≤ independentSignLaw.expect (fun σ => ((f i σ) ^ 2) ^ 2) *
          independentSignLaw.expect (fun σ => ((f j σ) ^ 2) ^ 2) :=
        FiniteLaw.expect_mul_sq_le independentSignLaw _ _
      _ ≤ (C * v i ^ 2) * (C * v j ^ 2) := mul_le_mul (h4 i) (h4 j)
        (FiniteLaw.expect_nonneg _ (fun σ => sq_nonneg _)) (mul_nonneg hC (sq_nonneg _))
      _ = _ := by ring
  have hexpand (σ : E → Bool) : (∑ i, (f i σ) ^ 2) ^ 2 =
      ∑ i, ∑ j, (f i σ) ^ 2 * (f j σ) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hexpand, expect_fintype_sum]
  calc
    _ ≤ ∑ i, ∑ j, C * v i * v j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcross i j))
    _ = C * (∑ i, v i) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end VectorMoments

/-- Actual colored graph columns satisfy the dimension-independent fourth/second moment bound. -/
theorem pool_column_fourth_moment_le (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α) (a : Fin s → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 4) ≤
      (9 : ℝ) ^ shapeEdgeCount G *
        (independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
          ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 2)) ^ 2 := by
  have hn (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 2 =
        ∑ row : Fin r → Fin n, poolSignGraphMatrix G left right χ σ row a ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, column, Real.norm_eq_abs]
  have h4 (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      ‖column (poolSignGraphMatrix G left right χ σ) a‖ ^ 4 =
        (∑ row : Fin r → Fin n, poolSignGraphMatrix G left right χ σ row a ^ 2) ^ 2 := by
    rw [← hn]
    ring
  simp_rw [h4, hn, expect_fintype_sum]
  exact sum_squares_fourth_moment_le _ (fun row => pool_entry_localDegree G left right χ row a)

/-- A completely explicit positive lower bound for the mean norm of each valid colored column. -/
theorem pool_column_mean_lower (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (a : Fin s → Fin n)
    (ha : ∀ j, χ (a j) = some (right j)) (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    Real.sqrt ((m : ℝ) ^ (Fintype.card α - s) / 2) / (4 * (9 : ℝ) ^ shapeEdgeCount G) ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (poolSignGraphMatrix G left right χ σ) a‖) := by
  let A : ℝ := (m : ℝ) ^ (Fintype.card α - s)
  let C : ℝ := 9 ^ shapeEdgeCount G
  let f (σ : OffDiagonalModel.EdgeCoordinate n → Bool) : ℝ :=
    ‖column (poolSignGraphMatrix G left right χ σ) a‖
  have hA : 0 < A := pow_pos (Nat.cast_pos.mpr hm0) _
  have hC : 0 < C := by positivity
  have hsecond : independentSignLaw.expect (fun σ => f σ ^ 2) = A :=
    pool_column_second_moment_equal_pools G left right hcovered χ a ha m hm
  have hfourth : independentSignLaw.expect (fun σ => (f σ ^ 2) ^ 2) ≤ C * A ^ 2 := by
    have h := pool_column_fourth_moment_le G left right χ a
    change independentSignLaw.expect (fun σ => f σ ^ 4) ≤ C *
      (independentSignLaw.expect (fun σ => f σ ^ 2)) ^ 2 at h
    rw [hsecond] at h
    simpa only [← pow_mul] using h
  have h := FiniteLaw.rpow_moment_lower_of_first_second independentSignLaw
    (fun σ => f σ ^ 2) (fun σ => sq_nonneg _) hA
    (show 0 < C * A ^ 2 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
    hsecond.ge hfourth
  have hr (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      (f σ ^ 2) ^ (1 / 2 : ℝ) = f σ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hfrac : A ^ 2 / (4 * (C * A ^ 2)) = (4 * C)⁻¹ := by
    field_simp
  simp_rw [hr] at h
  rw [hfrac, ← Real.sqrt_eq_rpow] at h
  simpa only [div_eq_mul_inv] using h

theorem side_no_isolated_interior {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S) :
    FourierColorProjection.NoIsolatedInterior (sideGraph G U S)
      (boundarySet (finiteBoundary (sideBoundary G U S U)) (finiteBoundary (sideBoundary G U S S))) := by
  intro x
  by_cases hx : x ∈ sideBoundary G U S U
  · exact Or.inl (Or.inl ((mem_range_finiteBoundary _ _).mpr hx))
  · exact Or.inr (sideGraph_nonisolated hS hx)

/-- The actual side column mean has the required polynomial size, with no moment estimate assumed. -/
theorem side_column_mean_lower {G : SimpleGraph α} {U V S : Finset α}
    (hS : IsMinimumSeparator G U V S)
    (χ : Fin n → Option {x : α // x ∈ sideVertices G U S})
    (a : Fin (sideBoundary G U S S).card → Fin n)
    (ha : ∀ j, χ (a j) = some (finiteBoundary (sideBoundary G U S S) j))
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x, poolSize χ x = m) :
    Real.sqrt ((m : ℝ) ^ (sideInterior G U S).card / 2) /
      (4 * (9 : ℝ) ^ shapeEdgeCount (sideGraph G U S)) ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖column (poolSignGraphMatrix (sideGraph G U S)
          (finiteBoundary (sideBoundary G U S U)) (finiteBoundary (sideBoundary G U S S)) χ σ) a‖) := by
  have h := pool_column_mean_lower (sideGraph G U S)
    (finiteBoundary (sideBoundary G U S U)) (finiteBoundary (sideBoundary G U S S))
    (side_no_isolated_interior hS) χ a ha m hm0 hm
  have hdim : Fintype.card ↥({x : α | x ∈ sideVertices G U S} : Set α) -
      (sideBoundary G U S S).card = (sideInterior G U S).card := by
    convert! sideGraph_interior_card G U S using 1
  rwa [hdim] at h

end

end GraphMatrices.ColoredSecondMoment
