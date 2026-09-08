import GraphMatrices.PackedComponentPrimitive

/-! Exact law of the shared-internal and independently sampled attaching signs in
the actual packed separator tuples. -/

namespace GraphMatrices.RootedComponentPrimitive

noncomputable section
open FloatingComponentScalar OccupationCreation.Colored SeparatorFactorization
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (C : FloatingComponent G U V S)
variable {m n : ℕ}

def packedToFull : PackedPrimitive G U V S C (m := m) ↪
    (Primitive (incident G U V S C) m ⊕ (Fin m × Primitive (incident G U V S C) m)) where
  toFun
    | Sum.inl p => Sum.inl p.val
    | Sum.inr (i, p) => Sum.inr (i, p.val)
  inj' := by
    intro p q h
    rcases p with p | ⟨i, p⟩ <;> rcases q with q | ⟨j, q⟩
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · have he := Sum.inr.inj h
      have hij := congrArg Prod.fst he
      have hpq := Subtype.ext (congrArg Prod.snd he)
      change i = j at hij
      subst j
      subst q
      rfl

theorem packedToFull_samplePrimitive (i : Fin m) (p : Primitive (incident G U V S C) m) :
    packedToFull G U V S C (samplePrimitive G U V S C i p) =
      if AttachedRole G U V S C p.1 then Sum.inr (i, p) else Sum.inl p := by
  unfold samplePrimitive
  split_ifs <;> rfl

theorem actual_packed_family_law (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x))
    (f : (Fin m → Primitive (incident G U V S C) m → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      f (fun i p => σ (uniformEmbedding G U V S C χ l hl (packedRoot S χ hm i)
        (packedRoot_valid S χ hm i) p))) =
      independentSignLaw.expect (fun σ : (Primitive (incident G U V S C) m ⊕
          (Fin m × Primitive (incident G U V S C) m)) → Bool =>
        f (fun i p => if AttachedRole G U V S C p.1 then σ (Sum.inr (i, p)) else σ (Sum.inl p))) := by
  let F := fun σ : PackedPrimitive G U V S C (m := m) → Bool =>
    f (fun i p => σ (samplePrimitive G U V S C i p))
  have h₁ := independentSignLaw_expect_pullback (packedEmbedding G U V S C χ hm hm0 l hl) F
  have h₂ := independentSignLaw_expect_pullback (packedToFull G U V S C (m := m)) F
  dsimp only [F] at h₁ h₂
  simp only [packedEmbedding_samplePrimitive] at h₁
  simp only [packedToFull_samplePrimitive, apply_ite] at h₂
  exact h₁.trans h₂.symm

end
end GraphMatrices.RootedComponentPrimitive
