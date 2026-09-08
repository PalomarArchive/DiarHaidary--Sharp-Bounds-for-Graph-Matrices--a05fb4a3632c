import GraphMatrices.SeparatorFactorization

/-! The graph parts used by the exact separator factorization are precisely
the actual side graphs whose minimum separators and creator bounds are proved. -/

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def scopeSideEquiv (G : SimpleGraph α) (U S : Finset α) (tag : α → Fin 4) (k : Fin 4)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S) :
    Scope tag k ≃ {x // x ∈ sideVertices G U S} where
  toFun x := ⟨x.val, Finset.mem_union.2
    (x.property.imp ((h0 x.val).1) ((hk x.val).1))⟩
  invFun x := ⟨x.val, (Finset.mem_union.1 x.property).imp ((h0 x.val).2) ((hk x.val).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem scopeSideEquiv_val (G : SimpleGraph α) (U S : Finset α)
    (tag : α → Fin 4) (k : Fin 4) (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S) (x : Scope tag k) :
    (scopeSideEquiv G U S tag k h0 hk x).val = x.val := rfl

def scopeSideIso (G : SimpleGraph α) (U S : Finset α) (tag : α → Fin 4) (k : Fin 4)
    (h0 : ∀ x, tag x = 0 ↔ x ∈ S)
    (hk : ∀ x, tag x = k ↔ x ∈ sideInterior G U S) (hne : k ≠ 0) :
    partGraph G tag k ≃g sideGraph G U S where
  toEquiv := scopeSideEquiv G U S tag k h0 hk
  map_rel_iff' := by
    intro x y
    have he : edgeClass tag s(x.val, y.val) = k ↔ ¬ (x.val ∈ S ∧ y.val ∈ S) := by
      rw [edgeClass_mk, ← h0 x.val, ← h0 y.val]
      rcases x.property with hx | hx <;> rcases y.property with hy | hy <;>
        simp [hx, hy, hne, Ne.symm hne]
    change (G.Adj x.val y.val ∧
      x.val ∈ sideVertices G U S ∧ y.val ∈ sideVertices G U S ∧
      ¬ (x.val ∈ S ∧ y.val ∈ S)) ↔
      (G.Adj x.val y.val ∧ edgeClass tag s(x.val, y.val) = k)
    rw [he]
    have hx := (scopeSideEquiv G U S tag k h0 hk x).property
    have hy := (scopeSideEquiv G U S tag k h0 hk y).property
    exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, hx, hy, h.2⟩⟩

/-- Exact role-preserving isomorphism from the left edge part to the left side. -/
def leftSideIso (G : SimpleGraph α) (U V S : Finset α) :
    partGraph G (separatorTag G U V S) 1 ≃g sideGraph G U S :=
  scopeSideIso G U S _ 1 (separatorTag_zero G U V S)
    separatorTag_one (by decide)

/-- Exact role-preserving isomorphism from the right edge part to the right side. -/
def rightSideIso (G : SimpleGraph α) (U V S : Finset α) (hS : Separates G U V S) :
    partGraph G (separatorTag G U V S) 2 ≃g sideGraph G V S :=
  scopeSideIso G V S _ 2 (separatorTag_zero G U V S)
    (separatorTag_two hS) (by decide)

@[simp] theorem leftSideIso_val (G : SimpleGraph α) (U V S : Finset α)
    (x : Scope (separatorTag G U V S) 1) : (leftSideIso G U V S x).val = x.val := rfl

@[simp] theorem rightSideIso_val (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) (x : Scope (separatorTag G U V S) 2) :
    (rightSideIso G U V S hS x).val = x.val := rfl

end
end GraphMatrices.SeparatorFactorization
