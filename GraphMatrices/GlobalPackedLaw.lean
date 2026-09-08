import GraphMatrices.GlobalPackedPrimitive
import GraphMatrices.SignProductLaw
import GraphMatrices.FloatingProductMax

/-! Exact joint law for every floating component at every packed separator tuple. -/

namespace GraphMatrices.RootedComponentPrimitive

noncomputable section
open FloatingComponentScalar OccupationCreation.Colored SeparatorFactorization
open scoped Classical
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α)
variable {m n : ℕ}

abbrev GlobalPrimitive := Σ C : FloatingComponent G U V S, Primitive (incident G U V S C) m

def globalPackedToFull : GlobalPackedPrimitive G U V S (m := m) ↪
    (GlobalPrimitive G U V S (m := m) ⊕ (Fin m × GlobalPrimitive G U V S (m := m))) where
  toFun p := match p.2 with
    | Sum.inl q => Sum.inl ⟨p.1, q.val⟩
    | Sum.inr (i, q) => Sum.inr (i, ⟨p.1, q.val⟩)
  inj' := by
    rintro ⟨C, p⟩ ⟨D, q⟩ h
    rcases p with p | ⟨i, p⟩ <;> rcases q with q | ⟨j, q⟩
    · have he := Sum.inl.inj h
      have hCD := congrArg Sigma.fst he
      change C = D at hCD
      subst D
      have hpq : p = q := Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)
      subst q
      rfl
    · cases h
    · cases h
    · have he := Sum.inr.inj h
      have hij := congrArg Prod.fst he
      change i = j at hij
      subst j
      have he' := congrArg Prod.snd he
      have hCD := congrArg Sigma.fst he'
      change C = D at hCD
      subst D
      have hpq : p = q := Subtype.ext (eq_of_heq (Sigma.mk.inj he').2)
      subst q
      rfl

def globalSamplePrimitive (i : Fin m) (p : GlobalPrimitive G U V S (m := m)) :
    GlobalPackedPrimitive G U V S (m := m) := ⟨p.1, samplePrimitive G U V S p.1 i p.2⟩

def globalAttached (p : GlobalPrimitive G U V S (m := m)) : Prop := AttachedRole G U V S p.1 p.2.1

theorem globalPackedToFull_sample (i : Fin m) (p : GlobalPrimitive G U V S (m := m)) :
    globalPackedToFull G U V S (globalSamplePrimitive G U V S i p) =
      if globalAttached G U V S p then Sum.inr (i, p) else Sum.inl p := by
  rcases p with ⟨C, p⟩
  unfold globalSamplePrimitive samplePrimitive globalAttached
  split_ifs <;> rfl

theorem globalPackedEmbedding_sample (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m)
    (i : Fin m) (p : GlobalPrimitive G U V S (m := m)) :
    globalPackedEmbedding G U V S χ hm hm0 (globalSamplePrimitive G U V S i p) =
      uniformEmbedding G U V S p.1 χ (interiorPoolLabels G U V S χ hm p.1)
        (interiorPoolLabels_valid G U V S χ hm p.1) (packedRoot S χ hm i) (packedRoot_valid S χ hm i) p.2 :=
  packedEmbedding_samplePrimitive G U V S p.1 χ hm hm0 _ _ i p.2

/-- Arbitrary simultaneous observables of all components and samples have precisely
the shared-internal / independently resampled-attaching law used by the moment proof. -/
theorem actual_global_packed_family_law (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m)
    (f : (Fin m → GlobalPrimitive G U V S (m := m) → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      f (fun i p => σ (uniformEmbedding G U V S p.1 χ (interiorPoolLabels G U V S χ hm p.1)
        (interiorPoolLabels_valid G U V S χ hm p.1) (packedRoot S χ hm i) (packedRoot_valid S χ hm i) p.2))) =
      independentSignLaw.expect (fun η : GlobalPrimitive G U V S (m := m) → Bool =>
        (FiniteLaw.independentProduct (fun _ : Fin m =>
          (independentSignLaw : FiniteLaw (GlobalPrimitive G U V S (m := m) → Bool)))).expect
          (fun ε => f (fun i p => if globalAttached G U V S p then ε i p else η p))) := by
  let F := fun σ : GlobalPackedPrimitive G U V S (m := m) → Bool =>
    f (fun i p => σ (globalSamplePrimitive G U V S i p))
  have h₁ := independentSignLaw_expect_pullback (globalPackedEmbedding G U V S χ hm hm0) F
  have h₂ := independentSignLaw_expect_pullback (globalPackedToFull G U V S (m := m)) F
  dsimp only [F] at h₁ h₂
  simp only [globalPackedEmbedding_sample] at h₁
  simp only [globalPackedToFull_sample, apply_ite] at h₂
  have he := h₁.trans h₂.symm
  calc
    _ = independentSignLaw.expect (fun σ : GlobalPrimitive G U V S (m := m) ⊕
        (Fin m × GlobalPrimitive G U V S (m := m)) → Bool =>
        f (fun i p => if globalAttached G U V S p then σ (Sum.inr (i, p)) else σ (Sum.inl p))) := he
    _ = _ := independentSignLaw_expect_sum_samples
      (fun η ε => f (fun i p => if globalAttached G U V S p then ε i p else η p))

end
end GraphMatrices.RootedComponentPrimitive
