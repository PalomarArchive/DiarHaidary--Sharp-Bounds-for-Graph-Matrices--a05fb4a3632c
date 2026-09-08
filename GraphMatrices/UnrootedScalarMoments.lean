import GraphMatrices.ScalarMomentBounds

/-! Fixed-order scalar moments require coverage, but no connectivity or roots. -/
namespace GraphMatrices.UnrootedScalarMoments
noncomputable section
open OccupationCreation.Colored ConnectedMomentCounting ConnectedScalarMoments
open ScalarMomentBounds ColoredScalarExpectation
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {C D K : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype K] [LinearOrder K] {n : ℕ}

theorem edges_injective (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d) :
    Function.Injective (edges incident (n := n)) := by
  intro φ ψ h
  funext x
  obtain ⟨d,hd⟩ := hcover x
  have hm : primitive incident φ d∈edges incident ψ := by
    rw [←h]
    exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩
  exact (primitive_mem_edges_iff incident ψ φ d).mp hm x hd

theorem scalar_second_exact (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d) :
    Walsh.expectation (fun σ => connectedScalar n incident σ ^ 2) = (n : ℝ)^Fintype.card C := by
  simp only [connectedScalar,scalar,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [expectation_sum]
  simp_rw [expectation_sum,Walsh.character_orthogonality,
    (edges_injective incident hcover).eq_iff]
  simp

theorem card_defectPatterns_coarse (incident : D → Finset C) (q d : ℕ) :
    Fintype.card (DefectPatterns (K := K) incident q d n) ≤
      (Fintype.card K)^(Fintype.card K*Fintype.card C) := by
  calc
    _ ≤ Fintype.card (Pattern C K) := Fintype.card_subtype_le _
    _ ≤ Fintype.card (C → K → K) := Fintype.card_subtype_le _
    _ = _ := by simp only [Fintype.card_fun,←pow_mul]

theorem surviving_count_coarse (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d)
    (hn : 0<n) (q : ℕ) (hK : Fintype.card K=2*q) :
    Fintype.card (Surviving (K := K) incident n) ≤
      (Fintype.card C*q+1)*(2*q)^(2*q*Fintype.card C)*n^(Fintype.card C*q) := by
  rw [card_surviving_eq_sum incident q]
  calc
    _ ≤ ∑ _d : Fin (Fintype.card C*q+1), (2*q)^(2*q*Fintype.card C)*n^(Fintype.card C*q) := by
      apply Finset.sum_le_sum
      intro d _
      exact (card_defectAssignments_le_patterns incident hcover q d.val hK).trans
        (Nat.mul_le_mul (by simpa only [hK] using card_defectPatterns_coarse (K := K) (n := n) incident q d.val)
          (Nat.pow_le_pow_right hn (Nat.sub_le _ _)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring

/-- Every fixed even moment has the correct rootless polynomial power. -/
theorem scalar_moment_coarse (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d)
    (hn : 0<n) (q : ℕ) :
    Walsh.expectation (fun σ => connectedScalar n incident σ ^ (2*q)) ≤
      (((Fintype.card C*q+1)*(2*q)^(2*q*Fintype.card C)*n^(Fintype.card C*q)) : ℕ) := by
  rw [connectedScalar_moment_eq_card]
  apply Nat.cast_le.mpr
  have h := surviving_count_coarse (K := Fin (2*q)) incident hcover hn q (by simp)
  convert h using 1
  exact congrArg (@Fintype.card {φ : Fin (2*q) → C → Fin n // EvenEdges incident φ})
    (Subsingleton.elim _ _)

end
end GraphMatrices.UnrootedScalarMoments


