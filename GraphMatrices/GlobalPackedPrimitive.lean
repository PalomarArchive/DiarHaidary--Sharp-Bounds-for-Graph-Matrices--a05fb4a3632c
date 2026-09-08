import GraphMatrices.PackedComponentLaw

/-! Distinct floating components and root samples use distinct attaching sign blocks. -/

namespace GraphMatrices.RootedComponentPrimitive

noncomputable section
open FloatingComponentScalar OccupationCreation.Colored BoundaryCreation SeparatorFactorization
open scoped Classical
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α)
variable {m n : ℕ}

theorem edgeRole_collision_component_eq (C D : FloatingComponent G U V S)
    (d : EdgeRole G U V S C) (e : EdgeRole G U V S D) (hde : d.val = e.val) : C = D := by
  obtain ⟨x, hx⟩ := d.property
  obtain ⟨y, hy⟩ := e.property
  rw [← hde] at hy
  have hre : (outsideGraph G S).Reachable x.val y.val := by
    by_cases hxy : role G U V S C x = role G U V S D y
    · have hv : x.val = y.val := Subtype.ext hxy
      rw [hv]
    · have hbase : G.Adj (role G U V S C x) (role G U V S D y) := by
        have ha := d.val.property
        have heq : d.val.val = s(role G U V S C x, role G U V S D y) := by
          have gen (z : Sym2 α) : role G U V S C x ∈ z → role G U V S D y ∈ z →
              z = s(role G U V S C x, role G U V S D y) := by
            induction z using Sym2.inductionOn with
            | _ u v =>
              intro hx hy
              simp only [Sym2.mem_iff] at hx hy
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · exact False.elim (hxy (hx.trans hy.symm))
              · simp [hx, hy]
              · simp [hx, hy, Sym2.eq_swap]
              · exact False.elim (hxy (hx.trans hy.symm))
          exact gen _ hx hy
        rw [heq] at ha
        exact ha
      exact SimpleGraph.Adj.reachable (G := outsideGraph G S) hbase
  apply Subtype.ext
  exact x.property.symm.trans ((SimpleGraph.ConnectedComponent.sound hre).trans y.property)

theorem uniformEmbedding_collision_edge_eq (C D : FloatingComponent G U V S)
    (χ : Fin n → Option α)
    (lC : Interior G U V S C → (Fin m ↪ Fin n))
    (lD : Interior G U V S D → (Fin m ↪ Fin n))
    (hC : ∀ x i, χ (lC x i) = some (role G U V S C x))
    (hD : ∀ x i, χ (lD x i) = some (role G U V S D x))
    (ρ τ : RootLabels (n := n) S) (hρ : ∀ z, χ (ρ z) = some z.val) (hτ : ∀ z, χ (τ z) = some z.val)
    (p : Primitive (incident G U V S C) m) (q : Primitive (incident G U V S D) m)
    (h : uniformEmbedding G U V S C χ lC hC ρ hρ p = uniformEmbedding G U V S D χ lD hD τ hτ q) :
    p.1.val = q.1.val := by
  have he := congrArg Subtype.val ((PoolPrimitive.embedding G χ).injective h)
  exact congrArg Sigma.fst he

def packedEdgeRole (C : FloatingComponent G U V S) : PackedPrimitive G U V S C (m := m) → EdgeRole G U V S C
  | Sum.inl p => p.val.1
  | Sum.inr (_, p) => p.val.1

theorem packedEmbedding_collision_component_eq (C D : FloatingComponent G U V S)
    (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m)
    (lC : Interior G U V S C → (Fin m ↪ Fin n))
    (lD : Interior G U V S D → (Fin m ↪ Fin n))
    (hC : ∀ x i, χ (lC x i) = some (role G U V S C x))
    (hD : ∀ x i, χ (lD x i) = some (role G U V S D x))
    (p : PackedPrimitive G U V S C (m := m)) (q : PackedPrimitive G U V S D (m := m))
    (h : packedEmbedding G U V S C χ hm hm0 lC hC p = packedEmbedding G U V S D χ hm hm0 lD hD q) :
    C = D := by
  apply edgeRole_collision_component_eq G U V S C D (packedEdgeRole G U V S C p) (packedEdgeRole G U V S D q)
  rcases p with p | ⟨i, p⟩ <;> rcases q with q | ⟨j, q⟩ <;>
    exact uniformEmbedding_collision_edge_eq G U V S C D χ lC lD hC hD _ _
      (packedRoot_valid S χ hm _) (packedRoot_valid S χ hm _) p.val q.val h

def interiorPoolLabels (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (C : FloatingComponent G U V S) (x : Interior G U V S C) : Fin m ↪ Fin n :=
  ⟨poolLabel χ hm (role G U V S C x), poolLabel_injective χ hm _⟩

theorem interiorPoolLabels_valid (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (C : FloatingComponent G U V S) :
    ∀ x i, χ (interiorPoolLabels G U V S χ hm C x i) = some (role G U V S C x) :=
  fun x i => poolLabel_color χ hm _ _

abbrev GlobalPackedPrimitive := Σ C : FloatingComponent G U V S, PackedPrimitive G U V S C (m := m)

def globalPackedEmbedding (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (hm0 : 0 < m) : GlobalPackedPrimitive G U V S (m := m) ↪ OffDiagonalModel.EdgeCoordinate n where
  toFun p := packedEmbedding G U V S p.1 χ hm hm0
    (interiorPoolLabels G U V S χ hm p.1) (interiorPoolLabels_valid G U V S χ hm p.1) p.2
  inj' := by
    rintro ⟨C, p⟩ ⟨D, q⟩ h
    have hCD := packedEmbedding_collision_component_eq G U V S C D χ hm hm0 _ _ _ _ p q h
    subst D
    have hpq := (packedEmbedding G U V S C χ hm hm0
      (interiorPoolLabels G U V S χ hm C) (interiorPoolLabels_valid G U V S χ hm C)).injective h
    change p = q at hpq
    subst q
    rfl

end
end GraphMatrices.RootedComponentPrimitive
