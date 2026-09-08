import GraphMatrices.WalshLocalDegree

namespace GraphMatrices

noncomputable section
open scoped BigOperators
variable {E F I : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I]

theorem character_pullback (e : E ↪ F) (S : Finset E) (σ : F → Bool) :
    Walsh.character S (fun i => σ (e i)) = Walsh.character (S.map e) σ := by
  simp [Walsh.character_eq_prod]

/-- Unused independent sign coordinates integrate out for every finite observable. -/
theorem independentSignLaw_expect_pullback (e : E ↪ F) (f : (E → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : F → Bool => f (fun i => σ (e i))) =
      independentSignLaw.expect f := by
  have hex (σ : F → Bool) : f (fun i => σ (e i)) =
      ∑ S : Finset E, Walsh.expectation (fun τ => Walsh.character S τ*f τ)*
        Walsh.character (S.map e) σ := by
    rw [Walsh.character_reconstruction f (fun i => σ (e i))]
    simp only [character_pullback]
  rw [independentSignLaw.expect_congr hex,independentSignLaw_expect_eq_walsh,
    Walsh.expectation_finset_sum]
  simp_rw [Walsh.expectation_const_mul,Walsh.expectation_character]
  simp [independentSignLaw_expect_eq_walsh]

theorem independentSignLaw_expect_equiv (e : E ≃ F) (f : (E → Bool) → ℝ) :
    independentSignLaw.expect (fun σ : F → Bool => f (fun i => σ (e i))) =
      independentSignLaw.expect f := independentSignLaw_expect_pullback e.toEmbedding f

/-- A family of independent sign arrays is exactly one sign array on the product coordinate set. -/
theorem independentProduct_sign_expect (f : (I → E → Bool) → ℝ) :
    (FiniteLaw.independentProduct (fun _ : I => (independentSignLaw : FiniteLaw (E → Bool)))).expect f =
      independentSignLaw.expect (fun σ : I × E → Bool => f (fun i e => σ (i,e))) := by
  classical
  let e : (I × E → Bool) ≃ (I → E → Bool) := Equiv.curry I E Bool
  symm
  unfold FiniteLaw.expect
  apply Fintype.sum_equiv e
  intro σ
  dsimp [e]
  congr 1
  simp only [independentSignLaw,FiniteLaw.independentProduct_weight,Fintype.prod_prod_type]
  rfl

end
end GraphMatrices
