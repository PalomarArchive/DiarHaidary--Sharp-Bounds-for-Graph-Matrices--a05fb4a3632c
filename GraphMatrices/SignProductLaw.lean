import GraphMatrices.IndependentSignPullback

/-! Exact conversion between a tagged independent sign array and iterated product expectations. -/

namespace GraphMatrices

noncomputable section
open scoped BigOperators

variable {E F I : Type*} [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

theorem independentSignLaw_expect_sum (f : (E → Bool) → (F → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : E ⊕ F → Bool =>
      f (fun e => σ (Sum.inl e)) (fun e => σ (Sum.inr e))) =
      independentSignLaw.expect (fun η : E → Bool => independentSignLaw.expect (f η)) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow E F Bool
  have he := e.sum_comp (fun p =>
    (independentSignLaw : FiniteLaw (E → Bool)).weight p.1 *
    (independentSignLaw : FiniteLaw (F → Bool)).weight p.2 * f p.1 p.2)
  have hw (σ : E ⊕ F → Bool) : independentSignLaw.weight σ =
      (independentSignLaw : FiniteLaw (E → Bool)).weight (fun i => σ (Sum.inl i)) *
      (independentSignLaw : FiniteLaw (F → Bool)).weight (fun i => σ (Sum.inr i)) := by
    simp only [independentSignLaw, FiniteLaw.independentProduct_weight, Fintype.prod_sum_type]
  unfold FiniteLaw.expect
  simp only [hw]
  change (∑ σ : E ⊕ F → Bool,
      independentSignLaw.weight (fun i => σ (Sum.inl i)) * independentSignLaw.weight (fun i => σ (Sum.inr i)) *
        f (fun i => σ (Sum.inl i)) (fun i => σ (Sum.inr i))) = _ at he
  rw [he, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, mul_assoc]

theorem independentSignLaw_expect_sum_samples (f : (E → Bool) → (I → E → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : E ⊕ (I × E) → Bool =>
      f (fun e => σ (Sum.inl e)) (fun i e => σ (Sum.inr (i, e)))) =
      independentSignLaw.expect (fun η : E → Bool =>
        (FiniteLaw.independentProduct (fun _ : I => (independentSignLaw : FiniteLaw (E → Bool)))).expect (f η)) := by
  calc
    _ = independentSignLaw.expect (fun η : E → Bool =>
        independentSignLaw.expect (fun ε : I × E → Bool => f η (fun i e => ε (i, e)))) :=
      independentSignLaw_expect_sum (fun η ε => f η (fun i e => ε (i, e)))
    _ = _ := by
      apply FiniteLaw.expect_congr
      intro η
      exact (independentProduct_sign_expect (f η)).symm

end
end GraphMatrices
