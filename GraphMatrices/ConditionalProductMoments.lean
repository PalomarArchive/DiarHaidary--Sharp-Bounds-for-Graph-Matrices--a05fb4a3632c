import GraphMatrices.IndependentBlocks
import GraphMatrices.IndependentSignPullback
import GraphMatrices.ConditionalMaxProbability

/-! Conditional moments of a product over disjoint component sign blocks factor exactly. -/

namespace GraphMatrices.ConditionalProductMoments

noncomputable section
open ConditionalMaxProbability FiniteLocalMoments
open scoped Classical BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (E : J → Type*) [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]

def componentEmbedding (j : J) : E j ↪ Σ j, E j where
  toFun e := ⟨j, e⟩
  inj' := by intro e f h; cases h; rfl

def componentBlock (j : J) : Finset (Σ j, E j) := Finset.univ.filter (fun e => e.1 = j)

theorem componentBlock_disjoint (i j : J) (hij : i ≠ j) :
    Disjoint (componentBlock E i) (componentBlock E j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

theorem component_observable_depends (j : J) (f : (E j → Bool) → ℝ) :
    DependsOn (componentBlock E j) (fun σ : (Σ j, E j) → Bool => f (fun e => σ ⟨j, e⟩)) := by
  intro σ τ h
  apply congrArg f
  funext e
  exact h ⟨j, e⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Arbitrary observables, with different primitive types for different components. -/
theorem expect_product_sigma (f : ∀ j, (E j → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : (Σ j, E j) → Bool => ∏ j, f j (fun e => σ ⟨j, e⟩)) =
      ∏ j, independentSignLaw.expect (f j) := by
  rw [expect_prod_of_pairwise_disjoint Finset.univ (componentBlock E)
    (fun j σ => f j (fun e => σ ⟨j, e⟩))
    (fun j _ => component_observable_depends E j (f j))
    (fun i _ j _ hij => componentBlock_disjoint E i j hij)]
  apply Finset.prod_congr rfl
  intro j _
  exact independentSignLaw_expect_pullback (componentEmbedding E j) (f j)

def productField (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ)
    (η ε : (Σ j, E j) → Bool) : ℝ := ∏ j, f j (fun e => η ⟨j, e⟩) (fun e => ε ⟨j, e⟩)

theorem conditionalFirst_product (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ)
    (η : (Σ j, E j) → Bool) :
    conditionalFirst independentSignLaw (productField E f) η =
      ∏ j, conditionalFirst independentSignLaw (f j) (fun e => η ⟨j, e⟩) :=
  expect_product_sigma E (fun j => f j (fun e => η ⟨j, e⟩))

theorem conditionalSecond_product (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ)
    (η : (Σ j, E j) → Bool) :
    conditionalSecond independentSignLaw (productField E f) η =
      ∏ j, conditionalSecond independentSignLaw (f j) (fun e => η ⟨j, e⟩) := by
  unfold conditionalSecond productField
  simp only [← Finset.prod_pow]
  exact expect_product_sigma E (fun j ε => f j (fun e => η ⟨j, e⟩) ε ^ 2)

theorem expect_conditionalFirst_product (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ) :
    independentSignLaw.expect (conditionalFirst independentSignLaw (productField E f)) =
      ∏ j, independentSignLaw.expect (conditionalFirst independentSignLaw (f j)) := by
  change independentSignLaw.expect (fun η => conditionalFirst independentSignLaw (productField E f) η) = _
  simp_rw [conditionalFirst_product]
  exact expect_product_sigma E _

theorem expect_conditionalFirst_product_sq (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ) :
    independentSignLaw.expect (fun η => (conditionalFirst independentSignLaw (productField E f) η) ^ 2) =
      ∏ j, independentSignLaw.expect (fun η => (conditionalFirst independentSignLaw (f j) η) ^ 2) := by
  simp_rw [conditionalFirst_product, ← Finset.prod_pow]
  exact expect_product_sigma E (fun j η => conditionalFirst independentSignLaw (f j) η ^ 2)

theorem expect_conditionalSecond_product (f : ∀ j, (E j → Bool) → (E j → Bool) → ℝ) :
    independentSignLaw.expect (conditionalSecond independentSignLaw (productField E f)) =
      ∏ j, independentSignLaw.expect (conditionalSecond independentSignLaw (f j)) := by
  change independentSignLaw.expect (fun η => conditionalSecond independentSignLaw (productField E f) η) = _
  simp_rw [conditionalSecond_product]
  exact expect_product_sigma E _

end
end GraphMatrices.ConditionalProductMoments
