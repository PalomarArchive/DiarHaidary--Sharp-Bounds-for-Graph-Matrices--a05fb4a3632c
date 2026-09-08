import GraphMatrices.WalshLocalDegree

namespace GraphMatrices.FiniteLocalMoments

noncomputable section
open scoped BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem DependsOn.mul {S T : Finset E} {f g : (E → Bool) → ℝ}
    (hf : DependsOn S f) (hg : DependsOn T g) :
    DependsOn (S ∪ T) (fun σ => f σ * g σ) := by
  intro σ τ h
  change f σ*g σ = f τ*g τ
  rw [hf σ τ (fun i hi => h i (Finset.mem_union_left _ hi)),
    hg σ τ (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem independent_expect_pairing (f g : (E → Bool) → ℝ) :
    independentSignLaw.expect (fun σ => f σ * g σ) =
      ∑ S : Finset E, Walsh.fourierCoefficient S f * Walsh.fourierCoefficient S g := by
  have hf (σ : E → Bool) : Walsh.polynomial Finset.univ (fun S => Walsh.fourierCoefficient S f) σ = f σ := by
    simpa only [Walsh.series, Finset.powerset_univ] using Walsh.series_fourierCoefficient f σ
  have hg (σ : E → Bool) : Walsh.polynomial Finset.univ (fun S => Walsh.fourierCoefficient S g) σ = g σ := by
    simpa only [Walsh.series, Finset.powerset_univ] using Walsh.series_fourierCoefficient g σ
  rw [independentSignLaw_expect_eq_walsh]
  simpa only [hf,hg] using Walsh.polynomial_pairing Finset.univ
    (fun S => Walsh.fourierCoefficient S f) (fun S => Walsh.fourierCoefficient S g)

/-- Arbitrary observables on disjoint coordinate sets are independent under the actual sign law. -/
theorem expect_mul_of_disjoint {S T : Finset E} {f g : (E → Bool) → ℝ}
    (hf : DependsOn S f) (hg : DependsOn T g) (hST : Disjoint S T) :
    independentSignLaw.expect (fun σ => f σ*g σ) =
      independentSignLaw.expect f * independentSignLaw.expect g := by
  rw [independent_expect_pairing]
  rw [Finset.sum_eq_single ∅]
  · simp [Walsh.fourierCoefficient]
  · intro Q _ hQ
    by_cases hQS : Q ⊆ S
    · have hQT : ¬ Q ⊆ T := by
        intro hQT
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
        exact Finset.disjoint_left.mp hST (hQS hx) (hQT hx)
      rw [Walsh.fourierCoefficient_eq_zero_of_not_subset Q T g hg hQT, mul_zero]
    · rw [Walsh.fourierCoefficient_eq_zero_of_not_subset Q S f hf hQS, zero_mul]
  · simp

theorem expect_mul_three_of_disjoint {S T U : Finset E}
    {f g h : (E → Bool) → ℝ}
    (hf : DependsOn S f) (hg : DependsOn T g) (hh : DependsOn U h)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U) :
    independentSignLaw.expect (fun σ => f σ*g σ*h σ) =
      independentSignLaw.expect f * independentSignLaw.expect g * independentSignLaw.expect h := by
  rw [expect_mul_of_disjoint (hf.mul hg) hh (Finset.disjoint_union_left.mpr ⟨hSU,hTU⟩),
    expect_mul_of_disjoint hf hg hST]

theorem DependsOn.prod {J : Type*} (I : Finset J) (blocks : J → Finset E)
    (f : J → (E → Bool) → ℝ) (hf : ∀ j ∈ I, DependsOn (blocks j) (f j)) :
    DependsOn (I.biUnion blocks) (fun σ => ∏ j ∈ I, f j σ) := by
  classical
  intro σ τ h
  apply Finset.prod_congr rfl
  intro j hj
  exact hf j hj σ τ (fun x hx => h x (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩))

/-- Mutual independence of an arbitrary finite collection of disjoint edge blocks. -/
theorem expect_prod_of_pairwise_disjoint {J : Type*} (I : Finset J) (blocks : J → Finset E)
    (f : J → (E → Bool) → ℝ) (hf : ∀ j ∈ I, DependsOn (blocks j) (f j))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (blocks i) (blocks j)) :
    independentSignLaw.expect (fun σ => ∏ j ∈ I, f j σ) =
      ∏ j ∈ I, independentSignLaw.expect (f j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hfI : ∀ j ∈ I, DependsOn (blocks j) (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hdI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (blocks i) (blocks j) :=
      fun i hi j hj hne => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hdis : Disjoint (blocks a) (I.biUnion blocks) := by
      rw [Finset.disjoint_left]
      intro x hxa hxI
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hxI
      have haj : a ≠ j := by intro heq; subst j; exact ha hj
      exact Finset.disjoint_left.mp (hd a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) haj) hxa hxj
    simp_rw [Finset.prod_insert ha]
    rw [expect_mul_of_disjoint (hf a (Finset.mem_insert_self _ _))
      (DependsOn.prod I blocks f hfI) hdis, ih hfI hdI]

end
end GraphMatrices.FiniteLocalMoments
