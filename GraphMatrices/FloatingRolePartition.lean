import GraphMatrices.SeparatorNormLower

/-! The floating role class is partitioned by the actual components of the deleted graph. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem separatorTag_three_iff (G : SimpleGraph α) (U V S : Finset α) (x : α) :
    separatorTag G U V S x = 3 ↔ x ∉ S ∧ x ∉ sideInterior G U S ∧ x ∉ sideInterior G V S := by
  unfold separatorTag
  split_ifs <;> simp_all only [Fin.reduceEq] <;> tauto

theorem componentMk_floating_iff (G : SimpleGraph α) (U V S : Finset α)
    (x : {x : α // x ∉ S}) :
    IsFloating G U V S ((outsideGraph G S).connectedComponentMk x) ↔
      x.val ∉ sideInterior G U S ∧ x.val ∉ sideInterior G V S := by
  constructor
  · intro hf
    constructor
    · intro hx
      obtain ⟨_, u, hu, hxu⟩ := (mem_sideInterior G U S x.val).1 hx
      exact (hf u (SimpleGraph.ConnectedComponent.sound hxu).symm).1 hu
    · intro hx
      obtain ⟨_, v, hv, hxv⟩ := (mem_sideInterior G V S x.val).1 hx
      exact (hf v (SimpleGraph.ConnectedComponent.sound hxv).symm).2 hv
  · rintro ⟨hU, hV⟩ y hy
    have hxy := ((outsideGraph G S).connectedComponentMk x).reachable_of_mem_supp rfl hy
    exact ⟨fun hyU => hU ((mem_sideInterior G U S x.val).2 ⟨x.property, y, hyU, hxy⟩),
      fun hyV => hV ((mem_sideInterior G V S x.val).2 ⟨x.property, y, hyV, hxy⟩)⟩

abbrev FloatingComponent (G : SimpleGraph α) (U V S : Finset α) :=
  {C : (outsideGraph G S).ConnectedComponent // IsFloating G U V S C}

def floatingComponentOf (G : SimpleGraph α) (U V S : Finset α)
    (x : Part (separatorTag G U V S) 3) : FloatingComponent G U V S := by
  have hx := (separatorTag_three_iff G U V S x.val).1 x.property
  exact ⟨(outsideGraph G S).connectedComponentMk ⟨x.val, hx.1⟩,
    (componentMk_floating_iff G U V S ⟨x.val, hx.1⟩).2 hx.2⟩

theorem floatingComponentOf_surjective (G : SimpleGraph α) (U V S : Finset α) :
    Function.Surjective (floatingComponentOf G U V S) := by
  intro C
  obtain ⟨x, hx⟩ := C.val.nonempty_supp
  have hf : IsFloating G U V S ((outsideGraph G S).connectedComponentMk x) :=
    hx ▸ C.property
  have hi := (componentMk_floating_iff G U V S x).1 hf
  refine ⟨⟨x.val, (separatorTag_three_iff G U V S x.val).2 ⟨x.property, hi⟩⟩, ?_⟩
  exact Subtype.ext hx

theorem floatingComponentOf_eq_of_adj (G : SimpleGraph α) (U V S : Finset α)
    (x y : Part (separatorTag G U V S) 3) (hxy : G.Adj x.val y.val) :
    floatingComponentOf G U V S x = floatingComponentOf G U V S y := by
  apply Subtype.ext
  exact SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable (G := outsideGraph G S) hxy)

def floatingFiberEquiv (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) :
    {x : Part (separatorTag G U V S) 3 // floatingComponentOf G U V S x = C} ≃ C.val.supp where
  toFun x := ⟨⟨x.val.val, (separatorTag_three_iff G U V S x.val.val).1 x.val.property |>.1⟩,
    congrArg Subtype.val x.property⟩
  invFun x := by
    have hf : IsFloating G U V S ((outsideGraph G S).connectedComponentMk x.val) := by
      rw [show (outsideGraph G S).connectedComponentMk x.val = C.val from x.property]
      exact C.property
    have hi := (componentMk_floating_iff G U V S x.val).1 hf
    exact ⟨⟨x.val.val, (separatorTag_three_iff G U V S x.val.val).2 ⟨x.val.property, hi⟩⟩,
      Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

section FiniteAssignmentFibers

variable {I J B : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Independent assignments on every fiber glue uniquely to a global assignment. -/
def fiberAssignmentsEquiv (part : I → J) : (I → B) ≃ ∀ j : J, {x : I // part x = j} → B where
  toFun f j x := f x.val
  invFun f x := f (part x) ⟨x, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext j x
    rcases x with ⟨x, hx⟩
    subst j
    rfl

theorem sum_prod_fibers [Fintype B] (part : I → J)
    (F : ∀ j : J, ({x : I // part x = j} → B) → ℝ) :
    (∑ φ : I → B, ∏ j : J, F j (fun x => φ x.val)) =
      ∏ j : J, ∑ ψ, F j ψ := by
  have he := (fiberAssignmentsEquiv (B := B) part).sum_comp (fun f => ∏ j : J, F j (f j))
  change (∑ φ : I → B, ∏ j : J, F j (fun x => φ x.val)) = _ at he
  rw [he]
  exact (Fintype.prod_sum F).symm

end FiniteAssignmentFibers

end
end GraphMatrices.SeparatorFactorization
