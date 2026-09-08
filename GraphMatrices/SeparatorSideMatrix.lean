import GraphMatrices.SeparatorFactorization

/-! Identification of the literal separator factors with ordinary colored side matrices. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α]

def scopeAssignmentsEquiv (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0) :
    (Scope tag k → β) ≃ (Part tag 0 → β) × (Part tag k → β) where
  toFun ψ := (fun x => ψ ⟨x.val, Or.inl x.property⟩,
    fun x => ψ ⟨x.val, Or.inr x.property⟩)
  invFun a := joinScope tag k a.1 a.2
  left_inv ψ := by
    funext x
    dsimp [joinScope]
    split_ifs <;> rfl
  right_inv a := by
    rcases a with ⟨a, b⟩
    ext x
    · simp [joinScope, x.property]
    · simp [joinScope, x.property, hk]

def restrictPools {n : ℕ} (χ : Fin n → Option α) (p : α → Prop) :
    Fin n → Option {x // p x} := fun i =>
  (χ i).bind fun x => if hx : p x then some ⟨x, hx⟩ else none

@[simp] theorem restrictPools_eq_some_iff {n : ℕ}
    (χ : Fin n → Option α) (p : α → Prop) (i : Fin n) (x : {x // p x}) :
    restrictPools χ p i = some x ↔ χ i = some x.val := by
  cases hχ : χ i with
  | none => simp [restrictPools, hχ]
  | some y =>
    by_cases h : p y
    · simp only [restrictPools, hχ, Option.bind_some, dif_pos h, Option.some.injEq]
      exact Subtype.ext_iff
    · have hne : y ≠ x.val := fun he => h (he ▸ x.property)
      simp [restrictPools, hχ, h, hne]

def scopePools {n : ℕ} (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4) :
    Fin n → Option (Scope tag k) := restrictPools χ (fun x => tag x = 0 ∨ tag x = k)

@[simp] theorem poolColored_scopePools_iff {n : ℕ} (χ : Fin n → Option α)
    (tag : α → Fin 4) (k : Fin 4) (ψ : Scope tag k → Fin n) :
    ColorProjectionNorm.PoolColored (scopePools χ tag k) ψ ↔ ScopeColored χ ψ := by
  simp only [ColorProjectionNorm.PoolColored, ScopeColored, scopePools,
    restrictPools_eq_some_iff]

def separatorEmbedding (tag : α → Fin 4) (k : Fin 4) {t : ℕ}
    (order : Fin t ≃ Part tag 0) : Fin t ↪ Scope tag k where
  toFun i := ⟨(order i).val, Or.inl (order i).property⟩
  inj' i j h := order.injective (Subtype.ext (congrArg (fun x : Scope tag k => x.val) h))

theorem joinScope_separator (tag : α → Fin 4) (k : Fin 4) {t : ℕ}
    (order : Fin t ≃ Part tag 0) (a : Part tag 0 → β) (b : Part tag k → β) (i : Fin t) :
    joinScope tag k a b (separatorEmbedding tag k order i) = a (order i) := by
  change (if h : tag (order i).val = 0 then a ⟨(order i).val, h⟩
    else b ⟨(order i).val, _⟩) = a (order i)
  rw [dif_pos (order i).property]

theorem separator_values_iff (tag : α → Fin 4) (k : Fin 4) {t : ℕ}
    (order : Fin t ≃ Part tag 0) (a a' : Part tag 0 → β) (b : Part tag k → β) :
    (∀ i, joinScope tag k a' b (separatorEmbedding tag k order i) = a (order i)) ↔ a' = a := by
  simp only [joinScope_separator]
  constructor
  · intro h
    funext x
    simpa using h (order.symm x)
  · rintro rfl i
    rfl

open ColorProjectionNorm

theorem side_compatible_iff {n r t : ℕ}
    (tag : α → Fin 4) (k : Fin 4)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0) (χ : Fin n → Option α) (row : Fin r → Fin n)
    (a a' : Part tag 0 → Fin n) (b : Part tag k → Fin n) :
    (Compatible (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order)
        row (fun i => a (order i)) (joinScope tag k a' b) ∧
      PoolColored (scopePools χ tag k) (joinScope tag k a' b)) ↔
        a' = a ∧ ScopeColored χ (joinScope tag k a' b) ∧
          ∀ i, joinScope tag k a' b (scopeBoundary tag k boundary hb i) = row i := by
  constructor
  · rintro ⟨⟨_, hl, hr⟩, hc⟩
    exact ⟨(separator_values_iff tag k order a a' b).1 hr,
      (poolColored_scopePools_iff χ tag k _).1 hc, hl⟩
  · rintro ⟨ha, hc, hl⟩
    have hp := (poolColored_scopePools_iff χ tag k _).2 hc
    exact ⟨⟨ColoredSecondMoment.poolColored_injective _ _ hp, hl,
      (separator_values_iff tag k order a a' b).2 ha⟩, hp⟩

theorem side_integrand {n r t : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0) (χ : Fin n → Option α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (row : Fin r → Fin n) (a a' : Part tag 0 → Fin n) (b : Part tag k → Fin n) :
    (if Compatible (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order)
        row (fun i => a (order i)) (joinScope tag k a' b) ∧
      PoolColored (scopePools χ tag k) (joinScope tag k a' b)
    then shapeMonomial (partGraph G tag k) W hW (joinScope tag k a' b) else 0) =
      if a' = a then sideTerm G tag k boundary hb χ W hW row a b else 0 := by
  simp only [side_compatible_iff]
  by_cases he : a' = a
  · subst a'
    simp only [true_and, if_true, sideTerm]
  · simp only [he, false_and, if_false]

/-- A factor's sum over its interior labels is exactly an ordinary colored side
matrix entry, after enumerating the separator register. -/
theorem sum_sideTerm_eq_poolGraphMatrix {n r t : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0) (χ : Fin n → Option α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (row : Fin r → Fin n) (a : Part tag 0 → Fin n) :
    (∑ b, sideTerm G tag k boundary hb χ W hW row a b) =
      poolGraphMatrix (partGraph G tag k) (scopeBoundary tag k boundary hb)
        (separatorEmbedding tag k order) (scopePools χ tag k) W hW row (fun i => a (order i)) := by
  unfold poolGraphMatrix
  have he := (scopeAssignmentsEquiv (β := Fin n) tag k hk).symm.sum_comp
    (fun ψ => if Compatible (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order)
        row (fun i => a (order i)) ψ ∧ PoolColored (scopePools χ tag k) ψ
      then shapeMonomial (partGraph G tag k) W hW ψ else 0)
  change (∑ p : (Part tag 0 → Fin n) × (Part tag k → Fin n),
    if Compatible (scopeBoundary tag k boundary hb) (separatorEmbedding tag k order)
        row (fun i => a (order i)) (joinScope tag k p.1 p.2) ∧
      PoolColored (scopePools χ tag k) (joinScope tag k p.1 p.2)
      then shapeMonomial (partGraph G tag k) W hW (joinScope tag k p.1 p.2) else 0) = _ at he
  rw [← he, Fintype.sum_prod_type]
  simp_rw [side_integrand]
  simp

def sideSignMatrix {n r : ℕ} (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (χ : Fin n → Option α) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    Matrix (Fin r → Fin n) (Part tag 0 → Fin n) ℝ :=
  fun row a => ∑ b, sideTerm G tag k boundary hb χ
    (OffDiagonalModel.offDiagonalInput σ) (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric row a b

theorem sideSignMatrix_column {n r t : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0) (χ : Fin n → Option α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) (a : Part tag 0 → Fin n) :
    SeparatorGauge.column (sideSignMatrix G tag k boundary hb χ σ) a =
      SeparatorGauge.column (poolSignGraphMatrix (partGraph G tag k) (scopeBoundary tag k boundary hb)
        (separatorEmbedding tag k order) (scopePools χ tag k) σ) (fun i => a (order i)) := by
  ext row
  exact sum_sideTerm_eq_poolGraphMatrix G tag k hk boundary hb order χ _ _ row a

theorem sideSignMatrix_columnPairing {n r t : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0) (χ : Fin n → Option α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) (a b : Part tag 0 → Fin n) :
    SeparatorGauge.columnPairing (sideSignMatrix G tag k boundary hb χ σ) a b =
      SeparatorGauge.columnPairing (poolSignGraphMatrix (partGraph G tag k) (scopeBoundary tag k boundary hb)
        (separatorEmbedding tag k order) (scopePools χ tag k) σ)
        (fun i => a (order i)) (fun i => b (order i)) := by
  unfold SeparatorGauge.columnPairing SeparatorGauge.normalizedColumn
  rw [sideSignMatrix_column G tag k hk boundary hb order χ σ a,
    sideSignMatrix_column G tag k hk boundary hb order χ σ b]

theorem precompose_eq_iff {t : ℕ} {tag : α → Fin 4}
    (order : Fin t ≃ Part tag 0) (a b : Part tag 0 → β) :
    (fun i => b (order i)) = (fun i => a (order i)) ↔ b = a := by
  constructor
  · intro h
    funext x
    simpa using congrFun h (order.symm x)
  · rintro rfl
    rfl

theorem sideSignMatrix_gauge {n r t : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) (hk : k ≠ 0)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (order : Fin t ≃ Part tag 0)
    (hv : SeparatorGauge.InputVisible (partGraph G tag k) (scopeBoundary tag k boundary hb)
      (separatorEmbedding tag k order))
    (χ : Fin n → Option α) (a b : Part tag 0 → Fin n) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      SeparatorGauge.columnPairing (sideSignMatrix G tag k boundary hb χ σ) a b) =
      if b = a then independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        ‖SeparatorGauge.column (sideSignMatrix G tag k boundary hb χ σ) a‖) else 0 := by
  simp_rw [sideSignMatrix_columnPairing G tag k hk boundary hb order,
    sideSignMatrix_column G tag k hk boundary hb order]
  simpa only [precompose_eq_iff] using SeparatorGauge.expected_pool_column_gauge
    (partGraph G tag k) _ _ hv (scopePools χ tag k) (fun i => a (order i)) (fun i => b (order i))

end
end GraphMatrices.SeparatorFactorization
