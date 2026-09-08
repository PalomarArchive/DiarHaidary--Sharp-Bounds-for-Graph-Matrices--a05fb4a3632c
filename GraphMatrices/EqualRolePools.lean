import GraphMatrices.FloatingDiagonalFactorization

/-! Equal disjoint role pools and a linear-size packing of separator label tuples. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColoredSecondMoment

variable {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}

def poolEnumeration (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m) (x : α) :
    Fin m ≃ {i : Fin n // χ i = some x} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {i : Fin n // χ i = some x} = m by
    simpa only [Fintype.card_subtype, poolSize] using hm x)).symm

def poolLabel (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m) (x : α) (i : Fin m) : Fin n :=
  (poolEnumeration χ hm x i).val

@[simp] theorem poolLabel_color (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (x : α) (i : Fin m) : χ (poolLabel χ hm x i) = some x :=
  (poolEnumeration χ hm x i).property

theorem poolLabel_injective (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m) (x : α) :
    Function.Injective (poolLabel χ hm x) := by
  intro i j h
  exact (poolEnumeration χ hm x).injective (Subtype.ext h)

theorem poolLabel_role_eq (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    {x y : α} {i j : Fin m} (h : poolLabel χ hm x i = poolLabel χ hm y j) : x = y := by
  have hc := congrArg χ h
  simpa only [poolLabel_color, Option.some.injEq] using hc

theorem poolLabel_eq_iff (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (x y : α) (i j : Fin m) : poolLabel χ hm x i = poolLabel χ hm y j ↔ x = y ∧ i = j := by
  constructor
  · intro h
    have hx := poolLabel_role_eq χ hm h
    subst y
    exact ⟨rfl, poolLabel_injective χ hm x h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def packedSeparator (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (tag : α → Fin 4) (j : Fin m) : Part tag 0 → Fin n := fun z => poolLabel χ hm z.val j

theorem packedSeparator_valid (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (tag : α → Fin 4) (j : Fin m) : ValidSeparator χ tag (packedSeparator χ hm tag j) :=
  fun z => poolLabel_color χ hm z.val j

theorem packedSeparator_coordinate_disjoint (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (tag : α → Fin 4) (z : Part tag 0) (i j : Fin m) (hij : i ≠ j) :
    packedSeparator χ hm tag i z ≠ packedSeparator χ hm tag j z :=
  fun h => hij (poolLabel_injective χ hm z.val h)

theorem packedSeparator_injective (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m)
    (tag : α → Fin 4) [Nonempty (Part tag 0)] : Function.Injective (packedSeparator χ hm tag) := by
  intro i j h
  let z : Part tag 0 := Classical.choice inferInstance
  exact poolLabel_injective χ hm z.val (congrFun h z)

/-- Every valid role assignment is exactly an independent choice of one pool index per role. -/
def roleAssignmentEquiv {I : Type*} (role : I → α)
    (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x = m) :
    (I → Fin m) ≃ {f : I → Fin n // ∀ x, χ (f x) = some (role x)} where
  toFun a := ⟨fun x => poolLabel χ hm (role x) (a x), fun x => poolLabel_color χ hm _ _⟩
  invFun f x := (poolEnumeration χ hm (role x)).symm ⟨f.val x, f.property x⟩
  left_inv a := by
    funext x
    exact (poolEnumeration χ hm (role x)).symm_apply_apply (a x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg Subtype.val ((poolEnumeration χ hm (role x)).apply_symm_apply ⟨f.val x, f.property x⟩)

end
end GraphMatrices.SeparatorFactorization
