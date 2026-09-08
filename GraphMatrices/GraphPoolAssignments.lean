import GraphMatrices.SeparatorSideIso

/-! Exact independent gluing of valid disjoint-pool assignments. -/

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open scoped Classical
open ColorProjectionNorm
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

abbrev PoolAssignment (χ : Fin n → Option α) :=
  {φ : α → Fin n // PoolColored χ φ}

abbrev PartAssignment (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4) :=
  {φ : Part tag k → Fin n // ∀ x, χ (φ x) = some x.val}

abbrev PoolParts (χ : Fin n → Option α) (tag : α → Fin 4) :=
  PartAssignment χ tag 0 × PartAssignment χ tag 1 ×
    PartAssignment χ tag 2 × PartAssignment χ tag 3

def joinPoolParts (χ : Fin n → Option α) (tag : α → Fin 4) (a : PoolParts χ tag) :
    α → Fin n :=
  (assignmentPartsEquiv tag).symm (a.1.val, a.2.1.val, a.2.2.1.val, a.2.2.2.val)

theorem joinPoolParts_zero (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) (x : Part tag 0) : joinPoolParts χ tag a x.val = a.1.val x := by
  simp [joinPoolParts, assignmentPartsEquiv, x.property]

theorem joinPoolParts_one (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) (x : Part tag 1) : joinPoolParts χ tag a x.val = a.2.1.val x := by
  simp [joinPoolParts, assignmentPartsEquiv, x.property]

theorem joinPoolParts_two (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) (x : Part tag 2) : joinPoolParts χ tag a x.val = a.2.2.1.val x := by
  simp [joinPoolParts, assignmentPartsEquiv, x.property]

theorem joinPoolParts_three (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) (x : Part tag 3) : joinPoolParts χ tag a x.val = a.2.2.2.val x := by
  simp [joinPoolParts, assignmentPartsEquiv, x.property]

theorem joinPoolParts_colored (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) : PoolColored χ (joinPoolParts χ tag a) := by
  intro x
  by_cases hx0 : tag x = 0
  · rw [joinPoolParts_zero χ tag a ⟨x, hx0⟩]
    exact a.1.property ⟨x, hx0⟩
  by_cases hx1 : tag x = 1
  · rw [joinPoolParts_one χ tag a ⟨x, hx1⟩]
    exact a.2.1.property ⟨x, hx1⟩
  by_cases hx2 : tag x = 2
  · rw [joinPoolParts_two χ tag a ⟨x, hx2⟩]
    exact a.2.2.1.property ⟨x, hx2⟩
  have hx3 : tag x = 3 := by have h := (tag x).isLt; omega
  rw [joinPoolParts_three χ tag a ⟨x, hx3⟩]
  exact a.2.2.2.property ⟨x, hx3⟩

/-- Valid global colored embeddings are in one-to-one correspondence with
independent valid assignments on all four disjoint role classes. -/
def poolAssignmentPartsEquiv (χ : Fin n → Option α) (tag : α → Fin 4) :
    PoolAssignment χ ≃ PoolParts χ tag where
  toFun φ := (⟨fun x => φ.val x.val, fun x => φ.property x.val⟩,
    ⟨fun x => φ.val x.val, fun x => φ.property x.val⟩,
    ⟨fun x => φ.val x.val, fun x => φ.property x.val⟩,
    ⟨fun x => φ.val x.val, fun x => φ.property x.val⟩)
  invFun a := ⟨joinPoolParts χ tag a, joinPoolParts_colored χ tag a⟩
  left_inv φ := by
    apply Subtype.ext
    exact (assignmentPartsEquiv tag).symm_apply_apply φ.val
  right_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      exact joinPoolParts_zero χ tag a x
    · apply Prod.ext
      · apply Subtype.ext
        funext x
        exact joinPoolParts_one χ tag a x
      · apply Prod.ext
        · apply Subtype.ext
          funext x
          exact joinPoolParts_two χ tag a x
        · apply Subtype.ext
          funext x
          exact joinPoolParts_three χ tag a x

theorem sum_poolAssignmentParts {T : Type*} [AddCommMonoid T]
    (χ : Fin n → Option α) (tag : α → Fin 4) (f : PoolAssignment χ → T) :
    (∑ φ, f φ) = ∑ a : PartAssignment χ tag 0, ∑ b : PartAssignment χ tag 1,
      ∑ c : PartAssignment χ tag 2, ∑ d : PartAssignment χ tag 3,
        f ⟨joinPoolParts χ tag (a, b, c, d), joinPoolParts_colored χ tag (a, b, c, d)⟩ := by
  have he := (poolAssignmentPartsEquiv χ tag).symm.sum_comp f
  simpa only [Fintype.sum_prod_type, poolAssignmentPartsEquiv, Equiv.coe_fn_symm_mk]
    using he.symm

def joinPoolScope (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4)
    (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) : Scope tag k → Fin n :=
  joinScope tag k a.val b.val

theorem joinPoolScope_colored (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4)
    (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    ScopeColored χ (joinPoolScope χ tag k a b) := by
  intro x
  unfold joinPoolScope joinScope
  split_ifs with hx
  · exact a.property ⟨x.val, hx⟩
  · exact b.property ⟨x.val, x.property.resolve_left hx⟩

theorem scopeColored_injective (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4)
    (ψ : Scope tag k → Fin n) (hψ : ScopeColored χ ψ) : Function.Injective ψ := by
  intro x y h
  apply Subtype.ext
  apply Option.some_injective α
  rw [← hψ x, ← hψ y, h]

/-- Independent pointwise constraints restrict the fiber-assignment bijection
without imposing nonemptiness or selecting fallback labels. -/
def validFiberAssignmentsEquiv {I J B : Type*} (part : I → J) (valid : I → B → Prop) :
    {φ : I → B // ∀ x, valid x (φ x)} ≃
      ∀ j : J, {ψ : {x : I // part x = j} → B // ∀ x, valid x.val (ψ x)} where
  toFun φ j := ⟨fun x => φ.val x.val, fun x => φ.property x.val⟩
  invFun ψ := ⟨fun x => (ψ (part x)).val ⟨x, rfl⟩,
    fun x => (ψ (part x)).property ⟨x, rfl⟩⟩
  left_inv _ := rfl
  right_inv ψ := by
    funext j
    apply Subtype.ext
    funext x
    rcases x with ⟨x, hx⟩
    subst j
    rfl

end
end GraphMatrices.SeparatorFactorization
